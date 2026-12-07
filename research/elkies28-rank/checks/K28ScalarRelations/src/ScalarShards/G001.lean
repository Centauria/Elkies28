import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28R002
import roots.K28R003
import roots.K28R004
import roots.K28R005

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G001
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem003 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C003.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N000.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))))))

private lemma mem004 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C004.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N000.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))))

private lemma mem005 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C005.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N000.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))))

namespace Row133745
local instance : Fact (Nat.Prime 4567) := ⟨Elkies28.K28R002.datum197.prime⟩
noncomputable def split : SplitData 4567 where
  t0 := Elkies28.K28R002.datum197.translatedRoot
  t1 := Elkies28.K28R002.datum198.translatedRoot
  t2 := Elkies28.K28R002.datum199.translatedRoot
  exponent := Elkies28.K28R002.datum197.exponent
  root0 := Elkies28.K28R002.datum197.root
  root1 := Elkies28.K28R002.datum198.root
  root2 := Elkies28.K28R002.datum199.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133745)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨612, by decide⟩ ⟨613, by decide⟩ ⟨614, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133745) = [(612, 2), (613, 2), (614, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum197 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum198 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum199 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R002.datum197 (mem003 Elkies28.K28R002.datum197 hm0) ⟨612, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R002.datum198 (mem003 Elkies28.K28R002.datum198 hm1) ⟨613, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R002.datum199 (mem003 Elkies28.K28R002.datum199 hm2) ⟨614, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133745

namespace Row133746
local instance : Fact (Nat.Prime 4621) := ⟨Elkies28.K28R003.datum000.prime⟩
noncomputable def split : SplitData 4621 where
  t0 := Elkies28.K28R003.datum000.translatedRoot
  t1 := Elkies28.K28R003.datum001.translatedRoot
  t2 := Elkies28.K28R003.datum002.translatedRoot
  exponent := Elkies28.K28R003.datum000.exponent
  root0 := Elkies28.K28R003.datum000.root
  root1 := Elkies28.K28R003.datum001.root
  root2 := Elkies28.K28R003.datum002.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133746)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨615, by decide⟩ ⟨616, by decide⟩ ⟨617, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133746) = [(615, 2), (616, 2), (617, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum000 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum001 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum002 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R003.datum000 (mem003 Elkies28.K28R003.datum000 hm0) ⟨615, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R003.datum001 (mem003 Elkies28.K28R003.datum001 hm1) ⟨616, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R003.datum002 (mem003 Elkies28.K28R003.datum002 hm2) ⟨617, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133746

namespace Row133747
local instance : Fact (Nat.Prime 4649) := ⟨Elkies28.K28R003.datum005.prime⟩
noncomputable def split : SplitData 4649 where
  t0 := Elkies28.K28R003.datum005.translatedRoot
  t1 := Elkies28.K28R003.datum006.translatedRoot
  t2 := Elkies28.K28R003.datum007.translatedRoot
  exponent := Elkies28.K28R003.datum005.exponent
  root0 := Elkies28.K28R003.datum005.root
  root1 := Elkies28.K28R003.datum006.root
  root2 := Elkies28.K28R003.datum007.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133747)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨620, by decide⟩ ⟨621, by decide⟩ ⟨622, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133747) = [(620, 2), (621, 2), (622, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum005 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum006 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum007 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R003.datum005 (mem003 Elkies28.K28R003.datum005 hm0) ⟨620, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R003.datum006 (mem003 Elkies28.K28R003.datum006 hm1) ⟨621, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R003.datum007 (mem003 Elkies28.K28R003.datum007 hm2) ⟨622, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133747

namespace Row133748
local instance : Fact (Nat.Prime 4723) := ⟨Elkies28.K28R003.datum012.prime⟩
noncomputable def split : SplitData 4723 where
  t0 := Elkies28.K28R003.datum012.translatedRoot
  t1 := Elkies28.K28R003.datum013.translatedRoot
  t2 := Elkies28.K28R003.datum014.translatedRoot
  exponent := Elkies28.K28R003.datum012.exponent
  root0 := Elkies28.K28R003.datum012.root
  root1 := Elkies28.K28R003.datum013.root
  root2 := Elkies28.K28R003.datum014.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133748)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨627, by decide⟩ ⟨628, by decide⟩ ⟨629, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133748) = [(627, 2), (628, 2), (629, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum012 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum013 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum014 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R003.datum012 (mem003 Elkies28.K28R003.datum012 hm0) ⟨627, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R003.datum013 (mem003 Elkies28.K28R003.datum013 hm1) ⟨628, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R003.datum014 (mem003 Elkies28.K28R003.datum014 hm2) ⟨629, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133748

namespace Row133749
local instance : Fact (Nat.Prime 4801) := ⟨Elkies28.K28R003.datum021.prime⟩
noncomputable def split : SplitData 4801 where
  t0 := Elkies28.K28R003.datum021.translatedRoot
  t1 := Elkies28.K28R003.datum022.translatedRoot
  t2 := Elkies28.K28R003.datum023.translatedRoot
  exponent := Elkies28.K28R003.datum021.exponent
  root0 := Elkies28.K28R003.datum021.root
  root1 := Elkies28.K28R003.datum022.root
  root2 := Elkies28.K28R003.datum023.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133749)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨636, by decide⟩ ⟨637, by decide⟩ ⟨638, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133749) = [(636, 2), (637, 2), (638, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum021 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum022 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum023 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R003.datum021 (mem003 Elkies28.K28R003.datum021 hm0) ⟨636, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R003.datum022 (mem003 Elkies28.K28R003.datum022 hm1) ⟨637, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R003.datum023 (mem003 Elkies28.K28R003.datum023 hm2) ⟨638, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133749

namespace Row133750
local instance : Fact (Nat.Prime 4903) := ⟨Elkies28.K28R003.datum030.prime⟩
noncomputable def split : SplitData 4903 where
  t0 := Elkies28.K28R003.datum030.translatedRoot
  t1 := Elkies28.K28R003.datum031.translatedRoot
  t2 := Elkies28.K28R003.datum032.translatedRoot
  exponent := Elkies28.K28R003.datum030.exponent
  root0 := Elkies28.K28R003.datum030.root
  root1 := Elkies28.K28R003.datum031.root
  root2 := Elkies28.K28R003.datum032.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133750)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨645, by decide⟩ ⟨646, by decide⟩ ⟨647, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133750) = [(645, 2), (646, 2), (647, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum030 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum031 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum032 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R003.datum030 (mem003 Elkies28.K28R003.datum030 hm0) ⟨645, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R003.datum031 (mem003 Elkies28.K28R003.datum031 hm1) ⟨646, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R003.datum032 (mem003 Elkies28.K28R003.datum032 hm2) ⟨647, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133750

namespace Row133751
local instance : Fact (Nat.Prime 4969) := ⟨Elkies28.K28R003.datum038.prime⟩
noncomputable def split : SplitData 4969 where
  t0 := Elkies28.K28R003.datum038.translatedRoot
  t1 := Elkies28.K28R003.datum039.translatedRoot
  t2 := Elkies28.K28R003.datum040.translatedRoot
  exponent := Elkies28.K28R003.datum038.exponent
  root0 := Elkies28.K28R003.datum038.root
  root1 := Elkies28.K28R003.datum039.root
  root2 := Elkies28.K28R003.datum040.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133751)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨653, by decide⟩ ⟨654, by decide⟩ ⟨655, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133751) = [(653, 2), (654, 2), (655, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum038 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum039 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum040 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R003.datum038 (mem003 Elkies28.K28R003.datum038 hm0) ⟨653, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R003.datum039 (mem003 Elkies28.K28R003.datum039 hm1) ⟨654, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R003.datum040 (mem003 Elkies28.K28R003.datum040 hm2) ⟨655, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133751

namespace Row133752
local instance : Fact (Nat.Prime 5039) := ⟨Elkies28.K28R003.datum045.prime⟩
noncomputable def split : SplitData 5039 where
  t0 := Elkies28.K28R003.datum045.translatedRoot
  t1 := Elkies28.K28R003.datum046.translatedRoot
  t2 := Elkies28.K28R003.datum047.translatedRoot
  exponent := Elkies28.K28R003.datum045.exponent
  root0 := Elkies28.K28R003.datum045.root
  root1 := Elkies28.K28R003.datum046.root
  root2 := Elkies28.K28R003.datum047.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133752)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨660, by decide⟩ ⟨661, by decide⟩ ⟨662, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133752) = [(660, 2), (661, 2), (662, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum045 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum046 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum047 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R003.datum045 (mem003 Elkies28.K28R003.datum045 hm0) ⟨660, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R003.datum046 (mem003 Elkies28.K28R003.datum046 hm1) ⟨661, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R003.datum047 (mem003 Elkies28.K28R003.datum047 hm2) ⟨662, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133752

namespace Row133753
local instance : Fact (Nat.Prime 5113) := ⟨Elkies28.K28R003.datum055.prime⟩
noncomputable def split : SplitData 5113 where
  t0 := Elkies28.K28R003.datum055.translatedRoot
  t1 := Elkies28.K28R003.datum056.translatedRoot
  t2 := Elkies28.K28R003.datum057.translatedRoot
  exponent := Elkies28.K28R003.datum055.exponent
  root0 := Elkies28.K28R003.datum055.root
  root1 := Elkies28.K28R003.datum056.root
  root2 := Elkies28.K28R003.datum057.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133753)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨670, by decide⟩ ⟨671, by decide⟩ ⟨672, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133753) = [(670, 2), (671, 2), (672, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum055 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum056 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum057 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R003.datum055 (mem003 Elkies28.K28R003.datum055 hm0) ⟨670, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R003.datum056 (mem003 Elkies28.K28R003.datum056 hm1) ⟨671, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R003.datum057 (mem003 Elkies28.K28R003.datum057 hm2) ⟨672, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133753

namespace Row133754
local instance : Fact (Nat.Prime 5227) := ⟨Elkies28.K28R003.datum063.prime⟩
noncomputable def split : SplitData 5227 where
  t0 := Elkies28.K28R003.datum063.translatedRoot
  t1 := Elkies28.K28R003.datum064.translatedRoot
  t2 := Elkies28.K28R003.datum065.translatedRoot
  exponent := Elkies28.K28R003.datum063.exponent
  root0 := Elkies28.K28R003.datum063.root
  root1 := Elkies28.K28R003.datum064.root
  root2 := Elkies28.K28R003.datum065.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133754)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨678, by decide⟩ ⟨679, by decide⟩ ⟨680, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133754) = [(678, 2), (679, 2), (680, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum063 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum064 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum065 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R003.datum063 (mem003 Elkies28.K28R003.datum063 hm0) ⟨678, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R003.datum064 (mem003 Elkies28.K28R003.datum064 hm1) ⟨679, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R003.datum065 (mem003 Elkies28.K28R003.datum065 hm2) ⟨680, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133754

namespace Row133755
local instance : Fact (Nat.Prime 5309) := ⟨Elkies28.K28R003.datum073.prime⟩
noncomputable def split : SplitData 5309 where
  t0 := Elkies28.K28R003.datum073.translatedRoot
  t1 := Elkies28.K28R003.datum074.translatedRoot
  t2 := Elkies28.K28R003.datum075.translatedRoot
  exponent := Elkies28.K28R003.datum073.exponent
  root0 := Elkies28.K28R003.datum073.root
  root1 := Elkies28.K28R003.datum074.root
  root2 := Elkies28.K28R003.datum075.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133755)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨688, by decide⟩ ⟨689, by decide⟩ ⟨690, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133755) = [(688, 2), (689, 2), (690, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum073 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum074 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum075 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R003.datum073 (mem003 Elkies28.K28R003.datum073 hm0) ⟨688, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R003.datum074 (mem003 Elkies28.K28R003.datum074 hm1) ⟨689, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R003.datum075 (mem003 Elkies28.K28R003.datum075 hm2) ⟨690, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133755

namespace Row133756
local instance : Fact (Nat.Prime 5323) := ⟨Elkies28.K28R003.datum076.prime⟩
noncomputable def split : SplitData 5323 where
  t0 := Elkies28.K28R003.datum076.translatedRoot
  t1 := Elkies28.K28R003.datum077.translatedRoot
  t2 := Elkies28.K28R003.datum078.translatedRoot
  exponent := Elkies28.K28R003.datum076.exponent
  root0 := Elkies28.K28R003.datum076.root
  root1 := Elkies28.K28R003.datum077.root
  root2 := Elkies28.K28R003.datum078.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133756)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨691, by decide⟩ ⟨692, by decide⟩ ⟨693, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133756) = [(691, 2), (692, 2), (693, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum076 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum077 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum078 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R003.datum076 (mem003 Elkies28.K28R003.datum076 hm0) ⟨691, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R003.datum077 (mem003 Elkies28.K28R003.datum077 hm1) ⟨692, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R003.datum078 (mem003 Elkies28.K28R003.datum078 hm2) ⟨693, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133756

namespace Row133757
local instance : Fact (Nat.Prime 5413) := ⟨Elkies28.K28R003.datum084.prime⟩
noncomputable def split : SplitData 5413 where
  t0 := Elkies28.K28R003.datum084.translatedRoot
  t1 := Elkies28.K28R003.datum085.translatedRoot
  t2 := Elkies28.K28R003.datum086.translatedRoot
  exponent := Elkies28.K28R003.datum084.exponent
  root0 := Elkies28.K28R003.datum084.root
  root1 := Elkies28.K28R003.datum085.root
  root2 := Elkies28.K28R003.datum086.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133757)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨699, by decide⟩ ⟨700, by decide⟩ ⟨701, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133757) = [(699, 2), (700, 2), (701, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum084 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum085 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum086 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R003.datum084 (mem003 Elkies28.K28R003.datum084 hm0) ⟨699, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R003.datum085 (mem003 Elkies28.K28R003.datum085 hm1) ⟨700, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R003.datum086 (mem003 Elkies28.K28R003.datum086 hm2) ⟨701, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133757

namespace Row133758
local instance : Fact (Nat.Prime 5437) := ⟨Elkies28.K28R003.datum089.prime⟩
noncomputable def split : SplitData 5437 where
  t0 := Elkies28.K28R003.datum089.translatedRoot
  t1 := Elkies28.K28R003.datum090.translatedRoot
  t2 := Elkies28.K28R003.datum091.translatedRoot
  exponent := Elkies28.K28R003.datum089.exponent
  root0 := Elkies28.K28R003.datum089.root
  root1 := Elkies28.K28R003.datum090.root
  root2 := Elkies28.K28R003.datum091.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133758)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨704, by decide⟩ ⟨705, by decide⟩ ⟨706, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133758) = [(704, 2), (705, 2), (706, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum089 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum090 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum091 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R003.datum089 (mem003 Elkies28.K28R003.datum089 hm0) ⟨704, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R003.datum090 (mem003 Elkies28.K28R003.datum090 hm1) ⟨705, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R003.datum091 (mem003 Elkies28.K28R003.datum091 hm2) ⟨706, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133758

namespace Row133759
local instance : Fact (Nat.Prime 5479) := ⟨Elkies28.K28R003.datum096.prime⟩
noncomputable def split : SplitData 5479 where
  t0 := Elkies28.K28R003.datum096.translatedRoot
  t1 := Elkies28.K28R003.datum097.translatedRoot
  t2 := Elkies28.K28R003.datum098.translatedRoot
  exponent := Elkies28.K28R003.datum096.exponent
  root0 := Elkies28.K28R003.datum096.root
  root1 := Elkies28.K28R003.datum097.root
  root2 := Elkies28.K28R003.datum098.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133759)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨711, by decide⟩ ⟨712, by decide⟩ ⟨713, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133759) = [(711, 2), (712, 2), (713, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum096 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum097 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum098 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R003.datum096 (mem003 Elkies28.K28R003.datum096 hm0) ⟨711, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R003.datum097 (mem003 Elkies28.K28R003.datum097 hm1) ⟨712, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R003.datum098 (mem003 Elkies28.K28R003.datum098 hm2) ⟨713, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133759

namespace Row133760
local instance : Fact (Nat.Prime 5527) := ⟨Elkies28.K28R003.datum103.prime⟩
noncomputable def split : SplitData 5527 where
  t0 := Elkies28.K28R003.datum103.translatedRoot
  t1 := Elkies28.K28R003.datum104.translatedRoot
  t2 := Elkies28.K28R003.datum105.translatedRoot
  exponent := Elkies28.K28R003.datum103.exponent
  root0 := Elkies28.K28R003.datum103.root
  root1 := Elkies28.K28R003.datum104.root
  root2 := Elkies28.K28R003.datum105.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133760)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨718, by decide⟩ ⟨719, by decide⟩ ⟨720, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133760) = [(718, 2), (719, 2), (720, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum103 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum104 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum105 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R003.datum103 (mem003 Elkies28.K28R003.datum103 hm0) ⟨718, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R003.datum104 (mem003 Elkies28.K28R003.datum104 hm1) ⟨719, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R003.datum105 (mem003 Elkies28.K28R003.datum105 hm2) ⟨720, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133760

namespace Row133761
local instance : Fact (Nat.Prime 5591) := ⟨Elkies28.K28R003.datum109.prime⟩
noncomputable def split : SplitData 5591 where
  t0 := Elkies28.K28R003.datum109.translatedRoot
  t1 := Elkies28.K28R003.datum110.translatedRoot
  t2 := Elkies28.K28R003.datum111.translatedRoot
  exponent := Elkies28.K28R003.datum109.exponent
  root0 := Elkies28.K28R003.datum109.root
  root1 := Elkies28.K28R003.datum110.root
  root2 := Elkies28.K28R003.datum111.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133761)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨724, by decide⟩ ⟨725, by decide⟩ ⟨726, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133761) = [(724, 2), (725, 2), (726, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum109 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum110 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum111 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R003.datum109 (mem003 Elkies28.K28R003.datum109 hm0) ⟨724, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R003.datum110 (mem003 Elkies28.K28R003.datum110 hm1) ⟨725, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R003.datum111 (mem003 Elkies28.K28R003.datum111 hm2) ⟨726, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133761

namespace Row133762
local instance : Fact (Nat.Prime 5639) := ⟨Elkies28.K28R003.datum112.prime⟩
noncomputable def split : SplitData 5639 where
  t0 := Elkies28.K28R003.datum112.translatedRoot
  t1 := Elkies28.K28R003.datum113.translatedRoot
  t2 := Elkies28.K28R003.datum114.translatedRoot
  exponent := Elkies28.K28R003.datum112.exponent
  root0 := Elkies28.K28R003.datum112.root
  root1 := Elkies28.K28R003.datum113.root
  root2 := Elkies28.K28R003.datum114.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133762)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨727, by decide⟩ ⟨728, by decide⟩ ⟨729, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133762) = [(727, 2), (728, 2), (729, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum112 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum113 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum114 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R003.datum112 (mem003 Elkies28.K28R003.datum112 hm0) ⟨727, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R003.datum113 (mem003 Elkies28.K28R003.datum113 hm1) ⟨728, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R003.datum114 (mem003 Elkies28.K28R003.datum114 hm2) ⟨729, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133762

namespace Row133763
local instance : Fact (Nat.Prime 5657) := ⟨Elkies28.K28R003.datum115.prime⟩
noncomputable def split : SplitData 5657 where
  t0 := Elkies28.K28R003.datum115.translatedRoot
  t1 := Elkies28.K28R003.datum116.translatedRoot
  t2 := Elkies28.K28R003.datum117.translatedRoot
  exponent := Elkies28.K28R003.datum115.exponent
  root0 := Elkies28.K28R003.datum115.root
  root1 := Elkies28.K28R003.datum116.root
  root2 := Elkies28.K28R003.datum117.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133763)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨730, by decide⟩ ⟨731, by decide⟩ ⟨732, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133763) = [(730, 2), (731, 2), (732, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum115 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum116 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum117 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R003.datum115 (mem003 Elkies28.K28R003.datum115 hm0) ⟨730, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R003.datum116 (mem003 Elkies28.K28R003.datum116 hm1) ⟨731, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R003.datum117 (mem003 Elkies28.K28R003.datum117 hm2) ⟨732, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133763

namespace Row133764
local instance : Fact (Nat.Prime 5821) := ⟨Elkies28.K28R003.datum125.prime⟩
noncomputable def split : SplitData 5821 where
  t0 := Elkies28.K28R003.datum125.translatedRoot
  t1 := Elkies28.K28R003.datum126.translatedRoot
  t2 := Elkies28.K28R003.datum127.translatedRoot
  exponent := Elkies28.K28R003.datum125.exponent
  root0 := Elkies28.K28R003.datum125.root
  root1 := Elkies28.K28R003.datum126.root
  root2 := Elkies28.K28R003.datum127.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133764)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨740, by decide⟩ ⟨741, by decide⟩ ⟨742, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133764) = [(740, 2), (741, 2), (742, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum125 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum126 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum127 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R003.datum125 (mem003 Elkies28.K28R003.datum125 hm0) ⟨740, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R003.datum126 (mem003 Elkies28.K28R003.datum126 hm1) ⟨741, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R003.datum127 (mem003 Elkies28.K28R003.datum127 hm2) ⟨742, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133764

namespace Row133765
local instance : Fact (Nat.Prime 5827) := ⟨Elkies28.K28R003.datum128.prime⟩
noncomputable def split : SplitData 5827 where
  t0 := Elkies28.K28R003.datum128.translatedRoot
  t1 := Elkies28.K28R003.datum129.translatedRoot
  t2 := Elkies28.K28R003.datum130.translatedRoot
  exponent := Elkies28.K28R003.datum128.exponent
  root0 := Elkies28.K28R003.datum128.root
  root1 := Elkies28.K28R003.datum129.root
  root2 := Elkies28.K28R003.datum130.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133765)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨743, by decide⟩ ⟨744, by decide⟩ ⟨745, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133765) = [(743, 2), (744, 2), (745, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum128 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum129 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum130 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R003.datum128 (mem003 Elkies28.K28R003.datum128 hm0) ⟨743, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R003.datum129 (mem003 Elkies28.K28R003.datum129 hm1) ⟨744, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R003.datum130 (mem003 Elkies28.K28R003.datum130 hm2) ⟨745, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133765

namespace Row133766
local instance : Fact (Nat.Prime 5851) := ⟨Elkies28.K28R003.datum133.prime⟩
noncomputable def split : SplitData 5851 where
  t0 := Elkies28.K28R003.datum133.translatedRoot
  t1 := Elkies28.K28R003.datum134.translatedRoot
  t2 := Elkies28.K28R003.datum135.translatedRoot
  exponent := Elkies28.K28R003.datum133.exponent
  root0 := Elkies28.K28R003.datum133.root
  root1 := Elkies28.K28R003.datum134.root
  root2 := Elkies28.K28R003.datum135.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133766)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨748, by decide⟩ ⟨749, by decide⟩ ⟨750, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133766) = [(748, 2), (749, 2), (750, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum133 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum134 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum135 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R003.datum133 (mem003 Elkies28.K28R003.datum133 hm0) ⟨748, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R003.datum134 (mem003 Elkies28.K28R003.datum134 hm1) ⟨749, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R003.datum135 (mem003 Elkies28.K28R003.datum135 hm2) ⟨750, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133766

namespace Row133767
local instance : Fact (Nat.Prime 5857) := ⟨Elkies28.K28R003.datum136.prime⟩
noncomputable def split : SplitData 5857 where
  t0 := Elkies28.K28R003.datum136.translatedRoot
  t1 := Elkies28.K28R003.datum137.translatedRoot
  t2 := Elkies28.K28R003.datum138.translatedRoot
  exponent := Elkies28.K28R003.datum136.exponent
  root0 := Elkies28.K28R003.datum136.root
  root1 := Elkies28.K28R003.datum137.root
  root2 := Elkies28.K28R003.datum138.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133767)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨751, by decide⟩ ⟨752, by decide⟩ ⟨753, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133767) = [(751, 2), (752, 2), (753, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum136 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum137 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum138 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R003.datum136 (mem003 Elkies28.K28R003.datum136 hm0) ⟨751, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R003.datum137 (mem003 Elkies28.K28R003.datum137 hm1) ⟨752, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R003.datum138 (mem003 Elkies28.K28R003.datum138 hm2) ⟨753, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133767

namespace Row133768
local instance : Fact (Nat.Prime 5867) := ⟨Elkies28.K28R003.datum139.prime⟩
noncomputable def split : SplitData 5867 where
  t0 := Elkies28.K28R003.datum139.translatedRoot
  t1 := Elkies28.K28R003.datum140.translatedRoot
  t2 := Elkies28.K28R003.datum141.translatedRoot
  exponent := Elkies28.K28R003.datum139.exponent
  root0 := Elkies28.K28R003.datum139.root
  root1 := Elkies28.K28R003.datum140.root
  root2 := Elkies28.K28R003.datum141.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133768)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨754, by decide⟩ ⟨755, by decide⟩ ⟨756, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133768) = [(754, 2), (755, 2), (756, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum139 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum140 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum141 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R003.datum139 (mem003 Elkies28.K28R003.datum139 hm0) ⟨754, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R003.datum140 (mem003 Elkies28.K28R003.datum140 hm1) ⟨755, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R003.datum141 (mem003 Elkies28.K28R003.datum141 hm2) ⟨756, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133768

namespace Row133769
local instance : Fact (Nat.Prime 5923) := ⟨Elkies28.K28R003.datum146.prime⟩
noncomputable def split : SplitData 5923 where
  t0 := Elkies28.K28R003.datum146.translatedRoot
  t1 := Elkies28.K28R003.datum147.translatedRoot
  t2 := Elkies28.K28R003.datum148.translatedRoot
  exponent := Elkies28.K28R003.datum146.exponent
  root0 := Elkies28.K28R003.datum146.root
  root1 := Elkies28.K28R003.datum147.root
  root2 := Elkies28.K28R003.datum148.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133769)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨761, by decide⟩ ⟨762, by decide⟩ ⟨763, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133769) = [(761, 2), (762, 2), (763, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum146 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum147 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum148 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R003.datum146 (mem003 Elkies28.K28R003.datum146 hm0) ⟨761, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R003.datum147 (mem003 Elkies28.K28R003.datum147 hm1) ⟨762, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R003.datum148 (mem003 Elkies28.K28R003.datum148 hm2) ⟨763, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133769

namespace Row133770
local instance : Fact (Nat.Prime 5927) := ⟨Elkies28.K28R003.datum149.prime⟩
noncomputable def split : SplitData 5927 where
  t0 := Elkies28.K28R003.datum149.translatedRoot
  t1 := Elkies28.K28R003.datum150.translatedRoot
  t2 := Elkies28.K28R003.datum151.translatedRoot
  exponent := Elkies28.K28R003.datum149.exponent
  root0 := Elkies28.K28R003.datum149.root
  root1 := Elkies28.K28R003.datum150.root
  root2 := Elkies28.K28R003.datum151.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133770)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨764, by decide⟩ ⟨765, by decide⟩ ⟨766, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133770) = [(764, 2), (765, 2), (766, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum149 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum150 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum151 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R003.datum149 (mem003 Elkies28.K28R003.datum149 hm0) ⟨764, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R003.datum150 (mem003 Elkies28.K28R003.datum150 hm1) ⟨765, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R003.datum151 (mem003 Elkies28.K28R003.datum151 hm2) ⟨766, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133770

namespace Row133771
local instance : Fact (Nat.Prime 5953) := ⟨Elkies28.K28R003.datum153.prime⟩
noncomputable def split : SplitData 5953 where
  t0 := Elkies28.K28R003.datum153.translatedRoot
  t1 := Elkies28.K28R003.datum154.translatedRoot
  t2 := Elkies28.K28R003.datum155.translatedRoot
  exponent := Elkies28.K28R003.datum153.exponent
  root0 := Elkies28.K28R003.datum153.root
  root1 := Elkies28.K28R003.datum154.root
  root2 := Elkies28.K28R003.datum155.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133771)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨768, by decide⟩ ⟨769, by decide⟩ ⟨770, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133771) = [(768, 2), (769, 2), (770, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum153 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum154 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum155 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R003.datum153 (mem003 Elkies28.K28R003.datum153 hm0) ⟨768, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R003.datum154 (mem003 Elkies28.K28R003.datum154 hm1) ⟨769, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R003.datum155 (mem003 Elkies28.K28R003.datum155 hm2) ⟨770, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133771

namespace Row133772
local instance : Fact (Nat.Prime 6007) := ⟨Elkies28.K28R003.datum157.prime⟩
noncomputable def split : SplitData 6007 where
  t0 := Elkies28.K28R003.datum157.translatedRoot
  t1 := Elkies28.K28R003.datum158.translatedRoot
  t2 := Elkies28.K28R003.datum159.translatedRoot
  exponent := Elkies28.K28R003.datum157.exponent
  root0 := Elkies28.K28R003.datum157.root
  root1 := Elkies28.K28R003.datum158.root
  root2 := Elkies28.K28R003.datum159.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133772)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨772, by decide⟩ ⟨773, by decide⟩ ⟨774, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133772) = [(772, 2), (773, 2), (774, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum157 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum158 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum159 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R003.datum157 (mem003 Elkies28.K28R003.datum157 hm0) ⟨772, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R003.datum158 (mem003 Elkies28.K28R003.datum158 hm1) ⟨773, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R003.datum159 (mem003 Elkies28.K28R003.datum159 hm2) ⟨774, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133772

namespace Row133773
local instance : Fact (Nat.Prime 6053) := ⟨Elkies28.K28R003.datum164.prime⟩
noncomputable def split : SplitData 6053 where
  t0 := Elkies28.K28R003.datum164.translatedRoot
  t1 := Elkies28.K28R003.datum165.translatedRoot
  t2 := Elkies28.K28R003.datum166.translatedRoot
  exponent := Elkies28.K28R003.datum164.exponent
  root0 := Elkies28.K28R003.datum164.root
  root1 := Elkies28.K28R003.datum165.root
  root2 := Elkies28.K28R003.datum166.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133773)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨779, by decide⟩ ⟨780, by decide⟩ ⟨781, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133773) = [(779, 2), (780, 2), (781, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum164 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum165 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum166 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R003.datum164 (mem003 Elkies28.K28R003.datum164 hm0) ⟨779, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R003.datum165 (mem003 Elkies28.K28R003.datum165 hm1) ⟨780, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R003.datum166 (mem003 Elkies28.K28R003.datum166 hm2) ⟨781, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133773

namespace Row133774
local instance : Fact (Nat.Prime 6113) := ⟨Elkies28.K28R003.datum172.prime⟩
noncomputable def split : SplitData 6113 where
  t0 := Elkies28.K28R003.datum172.translatedRoot
  t1 := Elkies28.K28R003.datum173.translatedRoot
  t2 := Elkies28.K28R003.datum174.translatedRoot
  exponent := Elkies28.K28R003.datum172.exponent
  root0 := Elkies28.K28R003.datum172.root
  root1 := Elkies28.K28R003.datum173.root
  root2 := Elkies28.K28R003.datum174.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133774)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨787, by decide⟩ ⟨788, by decide⟩ ⟨789, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133774) = [(787, 2), (788, 2), (789, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum172 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum173 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum174 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R003.datum172 (mem003 Elkies28.K28R003.datum172 hm0) ⟨787, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R003.datum173 (mem003 Elkies28.K28R003.datum173 hm1) ⟨788, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R003.datum174 (mem003 Elkies28.K28R003.datum174 hm2) ⟨789, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133774

namespace Row133775
local instance : Fact (Nat.Prime 6163) := ⟨Elkies28.K28R003.datum178.prime⟩
noncomputable def split : SplitData 6163 where
  t0 := Elkies28.K28R003.datum178.translatedRoot
  t1 := Elkies28.K28R003.datum179.translatedRoot
  t2 := Elkies28.K28R003.datum180.translatedRoot
  exponent := Elkies28.K28R003.datum178.exponent
  root0 := Elkies28.K28R003.datum178.root
  root1 := Elkies28.K28R003.datum179.root
  root2 := Elkies28.K28R003.datum180.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133775)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨793, by decide⟩ ⟨794, by decide⟩ ⟨795, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133775) = [(793, 2), (794, 2), (795, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum178 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum179 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum180 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R003.datum178 (mem003 Elkies28.K28R003.datum178 hm0) ⟨793, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R003.datum179 (mem003 Elkies28.K28R003.datum179 hm1) ⟨794, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R003.datum180 (mem003 Elkies28.K28R003.datum180 hm2) ⟨795, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133775

namespace Row133776
local instance : Fact (Nat.Prime 6211) := ⟨Elkies28.K28R003.datum182.prime⟩
noncomputable def split : SplitData 6211 where
  t0 := Elkies28.K28R003.datum182.translatedRoot
  t1 := Elkies28.K28R003.datum183.translatedRoot
  t2 := Elkies28.K28R003.datum184.translatedRoot
  exponent := Elkies28.K28R003.datum182.exponent
  root0 := Elkies28.K28R003.datum182.root
  root1 := Elkies28.K28R003.datum183.root
  root2 := Elkies28.K28R003.datum184.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133776)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨797, by decide⟩ ⟨798, by decide⟩ ⟨799, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133776) = [(797, 2), (798, 2), (799, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum182 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum183 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum184 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R003.datum182 (mem003 Elkies28.K28R003.datum182 hm0) ⟨797, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R003.datum183 (mem003 Elkies28.K28R003.datum183 hm1) ⟨798, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R003.datum184 (mem003 Elkies28.K28R003.datum184 hm2) ⟨799, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133776

namespace Row133777
local instance : Fact (Nat.Prime 6229) := ⟨Elkies28.K28R003.datum186.prime⟩
noncomputable def split : SplitData 6229 where
  t0 := Elkies28.K28R003.datum186.translatedRoot
  t1 := Elkies28.K28R003.datum187.translatedRoot
  t2 := Elkies28.K28R003.datum188.translatedRoot
  exponent := Elkies28.K28R003.datum186.exponent
  root0 := Elkies28.K28R003.datum186.root
  root1 := Elkies28.K28R003.datum187.root
  root2 := Elkies28.K28R003.datum188.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133777)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨801, by decide⟩ ⟨802, by decide⟩ ⟨803, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133777) = [(801, 2), (802, 2), (803, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum186 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum187 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum188 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R003.datum186 (mem004 Elkies28.K28R003.datum186 hm0) ⟨801, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R003.datum187 (mem004 Elkies28.K28R003.datum187 hm1) ⟨802, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R003.datum188 (mem004 Elkies28.K28R003.datum188 hm2) ⟨803, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133777

namespace Row133778
local instance : Fact (Nat.Prime 6299) := ⟨Elkies28.K28R003.datum195.prime⟩
noncomputable def split : SplitData 6299 where
  t0 := Elkies28.K28R003.datum195.translatedRoot
  t1 := Elkies28.K28R003.datum196.translatedRoot
  t2 := Elkies28.K28R003.datum197.translatedRoot
  exponent := Elkies28.K28R003.datum195.exponent
  root0 := Elkies28.K28R003.datum195.root
  root1 := Elkies28.K28R003.datum196.root
  root2 := Elkies28.K28R003.datum197.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133778)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨810, by decide⟩ ⟨811, by decide⟩ ⟨812, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133778) = [(810, 2), (811, 2), (812, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum195 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum196 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum197 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R003.datum195 (mem004 Elkies28.K28R003.datum195 hm0) ⟨810, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R003.datum196 (mem004 Elkies28.K28R003.datum196 hm1) ⟨811, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R003.datum197 (mem004 Elkies28.K28R003.datum197 hm2) ⟨812, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133778

namespace Row133779
local instance : Fact (Nat.Prime 6301) := ⟨Elkies28.K28R003.datum198.prime⟩
noncomputable def split : SplitData 6301 where
  t0 := Elkies28.K28R003.datum198.translatedRoot
  t1 := Elkies28.K28R003.datum199.translatedRoot
  t2 := Elkies28.K28R004.datum000.translatedRoot
  exponent := Elkies28.K28R003.datum198.exponent
  root0 := Elkies28.K28R003.datum198.root
  root1 := Elkies28.K28R003.datum199.root
  root2 := Elkies28.K28R004.datum000.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133779)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨813, by decide⟩ ⟨814, by decide⟩ ⟨815, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133779) = [(813, 2), (814, 2), (815, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum198 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum199 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum000 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R003.datum198 (mem004 Elkies28.K28R003.datum198 hm0) ⟨813, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R003.datum199 (mem004 Elkies28.K28R003.datum199 hm1) ⟨814, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R004.datum000 (mem004 Elkies28.K28R004.datum000 hm2) ⟨815, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133779

namespace Row133780
local instance : Fact (Nat.Prime 6317) := ⟨Elkies28.K28R004.datum001.prime⟩
noncomputable def split : SplitData 6317 where
  t0 := Elkies28.K28R004.datum001.translatedRoot
  t1 := Elkies28.K28R004.datum002.translatedRoot
  t2 := Elkies28.K28R004.datum003.translatedRoot
  exponent := Elkies28.K28R004.datum001.exponent
  root0 := Elkies28.K28R004.datum001.root
  root1 := Elkies28.K28R004.datum002.root
  root2 := Elkies28.K28R004.datum003.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133780)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨816, by decide⟩ ⟨817, by decide⟩ ⟨818, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133780) = [(816, 2), (817, 2), (818, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum001 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum002 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum003 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R004.datum001 (mem004 Elkies28.K28R004.datum001 hm0) ⟨816, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R004.datum002 (mem004 Elkies28.K28R004.datum002 hm1) ⟨817, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R004.datum003 (mem004 Elkies28.K28R004.datum003 hm2) ⟨818, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133780

namespace Row133781
local instance : Fact (Nat.Prime 6329) := ⟨Elkies28.K28R004.datum004.prime⟩
noncomputable def split : SplitData 6329 where
  t0 := Elkies28.K28R004.datum004.translatedRoot
  t1 := Elkies28.K28R004.datum005.translatedRoot
  t2 := Elkies28.K28R004.datum006.translatedRoot
  exponent := Elkies28.K28R004.datum004.exponent
  root0 := Elkies28.K28R004.datum004.root
  root1 := Elkies28.K28R004.datum005.root
  root2 := Elkies28.K28R004.datum006.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133781)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨819, by decide⟩ ⟨820, by decide⟩ ⟨821, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133781) = [(819, 2), (820, 2), (821, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum004 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum005 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum006 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R004.datum004 (mem004 Elkies28.K28R004.datum004 hm0) ⟨819, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R004.datum005 (mem004 Elkies28.K28R004.datum005 hm1) ⟨820, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R004.datum006 (mem004 Elkies28.K28R004.datum006 hm2) ⟨821, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133781

namespace Row133782
local instance : Fact (Nat.Prime 6361) := ⟨Elkies28.K28R004.datum009.prime⟩
noncomputable def split : SplitData 6361 where
  t0 := Elkies28.K28R004.datum009.translatedRoot
  t1 := Elkies28.K28R004.datum010.translatedRoot
  t2 := Elkies28.K28R004.datum011.translatedRoot
  exponent := Elkies28.K28R004.datum009.exponent
  root0 := Elkies28.K28R004.datum009.root
  root1 := Elkies28.K28R004.datum010.root
  root2 := Elkies28.K28R004.datum011.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133782)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨824, by decide⟩ ⟨825, by decide⟩ ⟨826, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133782) = [(824, 2), (825, 2), (826, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum009 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum010 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum011 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R004.datum009 (mem004 Elkies28.K28R004.datum009 hm0) ⟨824, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R004.datum010 (mem004 Elkies28.K28R004.datum010 hm1) ⟨825, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R004.datum011 (mem004 Elkies28.K28R004.datum011 hm2) ⟨826, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133782

namespace Row133783
local instance : Fact (Nat.Prime 6421) := ⟨Elkies28.K28R004.datum015.prime⟩
noncomputable def split : SplitData 6421 where
  t0 := Elkies28.K28R004.datum015.translatedRoot
  t1 := Elkies28.K28R004.datum016.translatedRoot
  t2 := Elkies28.K28R004.datum017.translatedRoot
  exponent := Elkies28.K28R004.datum015.exponent
  root0 := Elkies28.K28R004.datum015.root
  root1 := Elkies28.K28R004.datum016.root
  root2 := Elkies28.K28R004.datum017.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133783)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨830, by decide⟩ ⟨831, by decide⟩ ⟨832, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133783) = [(830, 2), (831, 2), (832, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum015 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum016 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum017 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R004.datum015 (mem004 Elkies28.K28R004.datum015 hm0) ⟨830, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R004.datum016 (mem004 Elkies28.K28R004.datum016 hm1) ⟨831, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R004.datum017 (mem004 Elkies28.K28R004.datum017 hm2) ⟨832, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133783

namespace Row133784
local instance : Fact (Nat.Prime 6473) := ⟨Elkies28.K28R004.datum019.prime⟩
noncomputable def split : SplitData 6473 where
  t0 := Elkies28.K28R004.datum019.translatedRoot
  t1 := Elkies28.K28R004.datum020.translatedRoot
  t2 := Elkies28.K28R004.datum021.translatedRoot
  exponent := Elkies28.K28R004.datum019.exponent
  root0 := Elkies28.K28R004.datum019.root
  root1 := Elkies28.K28R004.datum020.root
  root2 := Elkies28.K28R004.datum021.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133784)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨834, by decide⟩ ⟨835, by decide⟩ ⟨836, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133784) = [(834, 2), (835, 2), (836, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum019 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum020 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum021 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R004.datum019 (mem004 Elkies28.K28R004.datum019 hm0) ⟨834, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R004.datum020 (mem004 Elkies28.K28R004.datum020 hm1) ⟨835, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R004.datum021 (mem004 Elkies28.K28R004.datum021 hm2) ⟨836, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133784

namespace Row133785
local instance : Fact (Nat.Prime 6481) := ⟨Elkies28.K28R004.datum022.prime⟩
noncomputable def split : SplitData 6481 where
  t0 := Elkies28.K28R004.datum022.translatedRoot
  t1 := Elkies28.K28R004.datum023.translatedRoot
  t2 := Elkies28.K28R004.datum024.translatedRoot
  exponent := Elkies28.K28R004.datum022.exponent
  root0 := Elkies28.K28R004.datum022.root
  root1 := Elkies28.K28R004.datum023.root
  root2 := Elkies28.K28R004.datum024.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133785)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨837, by decide⟩ ⟨838, by decide⟩ ⟨839, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133785) = [(837, 2), (838, 2), (839, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum022 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum023 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum024 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R004.datum022 (mem004 Elkies28.K28R004.datum022 hm0) ⟨837, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R004.datum023 (mem004 Elkies28.K28R004.datum023 hm1) ⟨838, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R004.datum024 (mem004 Elkies28.K28R004.datum024 hm2) ⟨839, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133785

namespace Row133786
local instance : Fact (Nat.Prime 6553) := ⟨Elkies28.K28R004.datum028.prime⟩
noncomputable def split : SplitData 6553 where
  t0 := Elkies28.K28R004.datum028.translatedRoot
  t1 := Elkies28.K28R004.datum029.translatedRoot
  t2 := Elkies28.K28R004.datum030.translatedRoot
  exponent := Elkies28.K28R004.datum028.exponent
  root0 := Elkies28.K28R004.datum028.root
  root1 := Elkies28.K28R004.datum029.root
  root2 := Elkies28.K28R004.datum030.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133786)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨843, by decide⟩ ⟨844, by decide⟩ ⟨845, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133786) = [(843, 2), (844, 2), (845, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum028 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum029 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum030 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R004.datum028 (mem004 Elkies28.K28R004.datum028 hm0) ⟨843, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R004.datum029 (mem004 Elkies28.K28R004.datum029 hm1) ⟨844, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R004.datum030 (mem004 Elkies28.K28R004.datum030 hm2) ⟨845, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133786

namespace Row133787
local instance : Fact (Nat.Prime 6619) := ⟨Elkies28.K28R004.datum036.prime⟩
noncomputable def split : SplitData 6619 where
  t0 := Elkies28.K28R004.datum036.translatedRoot
  t1 := Elkies28.K28R004.datum037.translatedRoot
  t2 := Elkies28.K28R004.datum038.translatedRoot
  exponent := Elkies28.K28R004.datum036.exponent
  root0 := Elkies28.K28R004.datum036.root
  root1 := Elkies28.K28R004.datum037.root
  root2 := Elkies28.K28R004.datum038.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133787)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨851, by decide⟩ ⟨852, by decide⟩ ⟨853, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133787) = [(851, 2), (852, 2), (853, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum036 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum037 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum038 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R004.datum036 (mem004 Elkies28.K28R004.datum036 hm0) ⟨851, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R004.datum037 (mem004 Elkies28.K28R004.datum037 hm1) ⟨852, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R004.datum038 (mem004 Elkies28.K28R004.datum038 hm2) ⟨853, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133787

namespace Row133788
local instance : Fact (Nat.Prime 6653) := ⟨Elkies28.K28R004.datum040.prime⟩
noncomputable def split : SplitData 6653 where
  t0 := Elkies28.K28R004.datum040.translatedRoot
  t1 := Elkies28.K28R004.datum041.translatedRoot
  t2 := Elkies28.K28R004.datum042.translatedRoot
  exponent := Elkies28.K28R004.datum040.exponent
  root0 := Elkies28.K28R004.datum040.root
  root1 := Elkies28.K28R004.datum041.root
  root2 := Elkies28.K28R004.datum042.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133788)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨855, by decide⟩ ⟨856, by decide⟩ ⟨857, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133788) = [(855, 2), (856, 2), (857, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum040 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum041 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum042 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R004.datum040 (mem004 Elkies28.K28R004.datum040 hm0) ⟨855, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R004.datum041 (mem004 Elkies28.K28R004.datum041 hm1) ⟨856, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R004.datum042 (mem004 Elkies28.K28R004.datum042 hm2) ⟨857, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133788

namespace Row133789
local instance : Fact (Nat.Prime 6659) := ⟨Elkies28.K28R004.datum043.prime⟩
noncomputable def split : SplitData 6659 where
  t0 := Elkies28.K28R004.datum043.translatedRoot
  t1 := Elkies28.K28R004.datum044.translatedRoot
  t2 := Elkies28.K28R004.datum045.translatedRoot
  exponent := Elkies28.K28R004.datum043.exponent
  root0 := Elkies28.K28R004.datum043.root
  root1 := Elkies28.K28R004.datum044.root
  root2 := Elkies28.K28R004.datum045.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133789)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨858, by decide⟩ ⟨859, by decide⟩ ⟨860, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133789) = [(858, 2), (859, 2), (860, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum043 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum044 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum045 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R004.datum043 (mem004 Elkies28.K28R004.datum043 hm0) ⟨858, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R004.datum044 (mem004 Elkies28.K28R004.datum044 hm1) ⟨859, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R004.datum045 (mem004 Elkies28.K28R004.datum045 hm2) ⟨860, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133789

namespace Row133790
local instance : Fact (Nat.Prime 6679) := ⟨Elkies28.K28R004.datum047.prime⟩
noncomputable def split : SplitData 6679 where
  t0 := Elkies28.K28R004.datum047.translatedRoot
  t1 := Elkies28.K28R004.datum048.translatedRoot
  t2 := Elkies28.K28R004.datum049.translatedRoot
  exponent := Elkies28.K28R004.datum047.exponent
  root0 := Elkies28.K28R004.datum047.root
  root1 := Elkies28.K28R004.datum048.root
  root2 := Elkies28.K28R004.datum049.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133790)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨862, by decide⟩ ⟨863, by decide⟩ ⟨864, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133790) = [(862, 2), (863, 2), (864, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum047 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum048 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum049 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R004.datum047 (mem004 Elkies28.K28R004.datum047 hm0) ⟨862, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R004.datum048 (mem004 Elkies28.K28R004.datum048 hm1) ⟨863, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R004.datum049 (mem004 Elkies28.K28R004.datum049 hm2) ⟨864, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133790

namespace Row133791
local instance : Fact (Nat.Prime 6701) := ⟨Elkies28.K28R004.datum051.prime⟩
noncomputable def split : SplitData 6701 where
  t0 := Elkies28.K28R004.datum051.translatedRoot
  t1 := Elkies28.K28R004.datum052.translatedRoot
  t2 := Elkies28.K28R004.datum053.translatedRoot
  exponent := Elkies28.K28R004.datum051.exponent
  root0 := Elkies28.K28R004.datum051.root
  root1 := Elkies28.K28R004.datum052.root
  root2 := Elkies28.K28R004.datum053.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133791)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨866, by decide⟩ ⟨867, by decide⟩ ⟨868, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133791) = [(866, 2), (867, 2), (868, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum051 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum052 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum053 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R004.datum051 (mem004 Elkies28.K28R004.datum051 hm0) ⟨866, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R004.datum052 (mem004 Elkies28.K28R004.datum052 hm1) ⟨867, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R004.datum053 (mem004 Elkies28.K28R004.datum053 hm2) ⟨868, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133791

namespace Row133792
local instance : Fact (Nat.Prime 6703) := ⟨Elkies28.K28R004.datum054.prime⟩
noncomputable def split : SplitData 6703 where
  t0 := Elkies28.K28R004.datum054.translatedRoot
  t1 := Elkies28.K28R004.datum055.translatedRoot
  t2 := Elkies28.K28R004.datum056.translatedRoot
  exponent := Elkies28.K28R004.datum054.exponent
  root0 := Elkies28.K28R004.datum054.root
  root1 := Elkies28.K28R004.datum055.root
  root2 := Elkies28.K28R004.datum056.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133792)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨869, by decide⟩ ⟨870, by decide⟩ ⟨871, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133792) = [(869, 2), (870, 2), (871, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum054 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum055 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum056 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R004.datum054 (mem004 Elkies28.K28R004.datum054 hm0) ⟨869, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R004.datum055 (mem004 Elkies28.K28R004.datum055 hm1) ⟨870, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R004.datum056 (mem004 Elkies28.K28R004.datum056 hm2) ⟨871, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133792

namespace Row133793
local instance : Fact (Nat.Prime 6719) := ⟨Elkies28.K28R004.datum058.prime⟩
noncomputable def split : SplitData 6719 where
  t0 := Elkies28.K28R004.datum058.translatedRoot
  t1 := Elkies28.K28R004.datum059.translatedRoot
  t2 := Elkies28.K28R004.datum060.translatedRoot
  exponent := Elkies28.K28R004.datum058.exponent
  root0 := Elkies28.K28R004.datum058.root
  root1 := Elkies28.K28R004.datum059.root
  root2 := Elkies28.K28R004.datum060.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133793)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨873, by decide⟩ ⟨874, by decide⟩ ⟨875, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133793) = [(873, 2), (874, 2), (875, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum058 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum059 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum060 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R004.datum058 (mem004 Elkies28.K28R004.datum058 hm0) ⟨873, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R004.datum059 (mem004 Elkies28.K28R004.datum059 hm1) ⟨874, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R004.datum060 (mem004 Elkies28.K28R004.datum060 hm2) ⟨875, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133793

namespace Row133794
local instance : Fact (Nat.Prime 6791) := ⟨Elkies28.K28R004.datum065.prime⟩
noncomputable def split : SplitData 6791 where
  t0 := Elkies28.K28R004.datum065.translatedRoot
  t1 := Elkies28.K28R004.datum066.translatedRoot
  t2 := Elkies28.K28R004.datum067.translatedRoot
  exponent := Elkies28.K28R004.datum065.exponent
  root0 := Elkies28.K28R004.datum065.root
  root1 := Elkies28.K28R004.datum066.root
  root2 := Elkies28.K28R004.datum067.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133794)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨880, by decide⟩ ⟨881, by decide⟩ ⟨882, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133794) = [(880, 2), (881, 2), (882, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum065 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum066 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum067 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R004.datum065 (mem004 Elkies28.K28R004.datum065 hm0) ⟨880, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R004.datum066 (mem004 Elkies28.K28R004.datum066 hm1) ⟨881, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R004.datum067 (mem004 Elkies28.K28R004.datum067 hm2) ⟨882, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133794

namespace Row133795
local instance : Fact (Nat.Prime 6803) := ⟨Elkies28.K28R004.datum069.prime⟩
noncomputable def split : SplitData 6803 where
  t0 := Elkies28.K28R004.datum069.translatedRoot
  t1 := Elkies28.K28R004.datum070.translatedRoot
  t2 := Elkies28.K28R004.datum071.translatedRoot
  exponent := Elkies28.K28R004.datum069.exponent
  root0 := Elkies28.K28R004.datum069.root
  root1 := Elkies28.K28R004.datum070.root
  root2 := Elkies28.K28R004.datum071.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133795)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨884, by decide⟩ ⟨885, by decide⟩ ⟨886, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133795) = [(884, 2), (885, 2), (886, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum069 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum070 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum071 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R004.datum069 (mem004 Elkies28.K28R004.datum069 hm0) ⟨884, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R004.datum070 (mem004 Elkies28.K28R004.datum070 hm1) ⟨885, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R004.datum071 (mem004 Elkies28.K28R004.datum071 hm2) ⟨886, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133795

namespace Row133796
local instance : Fact (Nat.Prime 6857) := ⟨Elkies28.K28R004.datum075.prime⟩
noncomputable def split : SplitData 6857 where
  t0 := Elkies28.K28R004.datum075.translatedRoot
  t1 := Elkies28.K28R004.datum076.translatedRoot
  t2 := Elkies28.K28R004.datum077.translatedRoot
  exponent := Elkies28.K28R004.datum075.exponent
  root0 := Elkies28.K28R004.datum075.root
  root1 := Elkies28.K28R004.datum076.root
  root2 := Elkies28.K28R004.datum077.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133796)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨890, by decide⟩ ⟨891, by decide⟩ ⟨892, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133796) = [(890, 2), (891, 2), (892, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum075 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum076 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum077 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R004.datum075 (mem004 Elkies28.K28R004.datum075 hm0) ⟨890, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R004.datum076 (mem004 Elkies28.K28R004.datum076 hm1) ⟨891, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R004.datum077 (mem004 Elkies28.K28R004.datum077 hm2) ⟨892, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133796

namespace Row133797
local instance : Fact (Nat.Prime 6863) := ⟨Elkies28.K28R004.datum078.prime⟩
noncomputable def split : SplitData 6863 where
  t0 := Elkies28.K28R004.datum078.translatedRoot
  t1 := Elkies28.K28R004.datum079.translatedRoot
  t2 := Elkies28.K28R004.datum080.translatedRoot
  exponent := Elkies28.K28R004.datum078.exponent
  root0 := Elkies28.K28R004.datum078.root
  root1 := Elkies28.K28R004.datum079.root
  root2 := Elkies28.K28R004.datum080.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133797)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨893, by decide⟩ ⟨894, by decide⟩ ⟨895, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133797) = [(893, 2), (894, 2), (895, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum078 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum079 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum080 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R004.datum078 (mem004 Elkies28.K28R004.datum078 hm0) ⟨893, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R004.datum079 (mem004 Elkies28.K28R004.datum079 hm1) ⟨894, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R004.datum080 (mem004 Elkies28.K28R004.datum080 hm2) ⟨895, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133797

namespace Row133798
local instance : Fact (Nat.Prime 6871) := ⟨Elkies28.K28R004.datum081.prime⟩
noncomputable def split : SplitData 6871 where
  t0 := Elkies28.K28R004.datum081.translatedRoot
  t1 := Elkies28.K28R004.datum082.translatedRoot
  t2 := Elkies28.K28R004.datum083.translatedRoot
  exponent := Elkies28.K28R004.datum081.exponent
  root0 := Elkies28.K28R004.datum081.root
  root1 := Elkies28.K28R004.datum082.root
  root2 := Elkies28.K28R004.datum083.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133798)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨896, by decide⟩ ⟨897, by decide⟩ ⟨898, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133798) = [(896, 2), (897, 2), (898, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum081 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum082 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum083 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R004.datum081 (mem004 Elkies28.K28R004.datum081 hm0) ⟨896, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R004.datum082 (mem004 Elkies28.K28R004.datum082 hm1) ⟨897, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R004.datum083 (mem004 Elkies28.K28R004.datum083 hm2) ⟨898, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133798

namespace Row133799
local instance : Fact (Nat.Prime 6947) := ⟨Elkies28.K28R004.datum084.prime⟩
noncomputable def split : SplitData 6947 where
  t0 := Elkies28.K28R004.datum084.translatedRoot
  t1 := Elkies28.K28R004.datum085.translatedRoot
  t2 := Elkies28.K28R004.datum086.translatedRoot
  exponent := Elkies28.K28R004.datum084.exponent
  root0 := Elkies28.K28R004.datum084.root
  root1 := Elkies28.K28R004.datum085.root
  root2 := Elkies28.K28R004.datum086.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133799)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨899, by decide⟩ ⟨900, by decide⟩ ⟨901, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133799) = [(899, 2), (900, 2), (901, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum084 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum085 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum086 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R004.datum084 (mem004 Elkies28.K28R004.datum084 hm0) ⟨899, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R004.datum085 (mem004 Elkies28.K28R004.datum085 hm1) ⟨900, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R004.datum086 (mem004 Elkies28.K28R004.datum086 hm2) ⟨901, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133799

namespace Row133800
local instance : Fact (Nat.Prime 7057) := ⟨Elkies28.K28R004.datum096.prime⟩
noncomputable def split : SplitData 7057 where
  t0 := Elkies28.K28R004.datum096.translatedRoot
  t1 := Elkies28.K28R004.datum097.translatedRoot
  t2 := Elkies28.K28R004.datum098.translatedRoot
  exponent := Elkies28.K28R004.datum096.exponent
  root0 := Elkies28.K28R004.datum096.root
  root1 := Elkies28.K28R004.datum097.root
  root2 := Elkies28.K28R004.datum098.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133800)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨911, by decide⟩ ⟨912, by decide⟩ ⟨913, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133800) = [(911, 2), (912, 2), (913, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum096 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum097 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum098 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R004.datum096 (mem004 Elkies28.K28R004.datum096 hm0) ⟨911, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R004.datum097 (mem004 Elkies28.K28R004.datum097 hm1) ⟨912, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R004.datum098 (mem004 Elkies28.K28R004.datum098 hm2) ⟨913, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133800

namespace Row133801
local instance : Fact (Nat.Prime 7177) := ⟨Elkies28.K28R004.datum107.prime⟩
noncomputable def split : SplitData 7177 where
  t0 := Elkies28.K28R004.datum107.translatedRoot
  t1 := Elkies28.K28R004.datum108.translatedRoot
  t2 := Elkies28.K28R004.datum109.translatedRoot
  exponent := Elkies28.K28R004.datum107.exponent
  root0 := Elkies28.K28R004.datum107.root
  root1 := Elkies28.K28R004.datum108.root
  root2 := Elkies28.K28R004.datum109.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133801)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨922, by decide⟩ ⟨923, by decide⟩ ⟨924, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133801) = [(922, 2), (923, 2), (924, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum107 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum108 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum109 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R004.datum107 (mem004 Elkies28.K28R004.datum107 hm0) ⟨922, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R004.datum108 (mem004 Elkies28.K28R004.datum108 hm1) ⟨923, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R004.datum109 (mem004 Elkies28.K28R004.datum109 hm2) ⟨924, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133801

namespace Row133802
local instance : Fact (Nat.Prime 7193) := ⟨Elkies28.K28R004.datum111.prime⟩
noncomputable def split : SplitData 7193 where
  t0 := Elkies28.K28R004.datum111.translatedRoot
  t1 := Elkies28.K28R004.datum112.translatedRoot
  t2 := Elkies28.K28R004.datum113.translatedRoot
  exponent := Elkies28.K28R004.datum111.exponent
  root0 := Elkies28.K28R004.datum111.root
  root1 := Elkies28.K28R004.datum112.root
  root2 := Elkies28.K28R004.datum113.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133802)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨926, by decide⟩ ⟨927, by decide⟩ ⟨928, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133802) = [(926, 2), (927, 2), (928, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum111 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum112 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum113 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R004.datum111 (mem004 Elkies28.K28R004.datum111 hm0) ⟨926, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R004.datum112 (mem004 Elkies28.K28R004.datum112 hm1) ⟨927, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R004.datum113 (mem004 Elkies28.K28R004.datum113 hm2) ⟨928, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133802

namespace Row133803
local instance : Fact (Nat.Prime 7283) := ⟨Elkies28.K28R004.datum118.prime⟩
noncomputable def split : SplitData 7283 where
  t0 := Elkies28.K28R004.datum118.translatedRoot
  t1 := Elkies28.K28R004.datum119.translatedRoot
  t2 := Elkies28.K28R004.datum120.translatedRoot
  exponent := Elkies28.K28R004.datum118.exponent
  root0 := Elkies28.K28R004.datum118.root
  root1 := Elkies28.K28R004.datum119.root
  root2 := Elkies28.K28R004.datum120.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133803)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨933, by decide⟩ ⟨934, by decide⟩ ⟨935, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133803) = [(933, 2), (934, 2), (935, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum118 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum119 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum120 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R004.datum118 (mem004 Elkies28.K28R004.datum118 hm0) ⟨933, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R004.datum119 (mem004 Elkies28.K28R004.datum119 hm1) ⟨934, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R004.datum120 (mem004 Elkies28.K28R004.datum120 hm2) ⟨935, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133803

namespace Row133804
local instance : Fact (Nat.Prime 7331) := ⟨Elkies28.K28R004.datum124.prime⟩
noncomputable def split : SplitData 7331 where
  t0 := Elkies28.K28R004.datum124.translatedRoot
  t1 := Elkies28.K28R004.datum125.translatedRoot
  t2 := Elkies28.K28R004.datum126.translatedRoot
  exponent := Elkies28.K28R004.datum124.exponent
  root0 := Elkies28.K28R004.datum124.root
  root1 := Elkies28.K28R004.datum125.root
  root2 := Elkies28.K28R004.datum126.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133804)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨939, by decide⟩ ⟨940, by decide⟩ ⟨941, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133804) = [(939, 2), (940, 2), (941, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum124 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum125 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum126 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R004.datum124 (mem004 Elkies28.K28R004.datum124 hm0) ⟨939, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R004.datum125 (mem004 Elkies28.K28R004.datum125 hm1) ⟨940, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R004.datum126 (mem004 Elkies28.K28R004.datum126 hm2) ⟨941, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133804

namespace Row133805
local instance : Fact (Nat.Prime 7369) := ⟨Elkies28.K28R004.datum129.prime⟩
noncomputable def split : SplitData 7369 where
  t0 := Elkies28.K28R004.datum129.translatedRoot
  t1 := Elkies28.K28R004.datum130.translatedRoot
  t2 := Elkies28.K28R004.datum131.translatedRoot
  exponent := Elkies28.K28R004.datum129.exponent
  root0 := Elkies28.K28R004.datum129.root
  root1 := Elkies28.K28R004.datum130.root
  root2 := Elkies28.K28R004.datum131.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133805)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨944, by decide⟩ ⟨945, by decide⟩ ⟨946, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133805) = [(944, 2), (945, 2), (946, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum129 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum130 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum131 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R004.datum129 (mem004 Elkies28.K28R004.datum129 hm0) ⟨944, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R004.datum130 (mem004 Elkies28.K28R004.datum130 hm1) ⟨945, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R004.datum131 (mem004 Elkies28.K28R004.datum131 hm2) ⟨946, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133805

namespace Row133806
local instance : Fact (Nat.Prime 7477) := ⟨Elkies28.K28R004.datum137.prime⟩
noncomputable def split : SplitData 7477 where
  t0 := Elkies28.K28R004.datum137.translatedRoot
  t1 := Elkies28.K28R004.datum138.translatedRoot
  t2 := Elkies28.K28R004.datum139.translatedRoot
  exponent := Elkies28.K28R004.datum137.exponent
  root0 := Elkies28.K28R004.datum137.root
  root1 := Elkies28.K28R004.datum138.root
  root2 := Elkies28.K28R004.datum139.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133806)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨952, by decide⟩ ⟨953, by decide⟩ ⟨954, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133806) = [(952, 2), (953, 2), (954, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum137 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum138 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum139 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R004.datum137 (mem004 Elkies28.K28R004.datum137 hm0) ⟨952, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R004.datum138 (mem004 Elkies28.K28R004.datum138 hm1) ⟨953, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R004.datum139 (mem004 Elkies28.K28R004.datum139 hm2) ⟨954, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133806

namespace Row133807
local instance : Fact (Nat.Prime 7487) := ⟨Elkies28.K28R004.datum141.prime⟩
noncomputable def split : SplitData 7487 where
  t0 := Elkies28.K28R004.datum141.translatedRoot
  t1 := Elkies28.K28R004.datum142.translatedRoot
  t2 := Elkies28.K28R004.datum143.translatedRoot
  exponent := Elkies28.K28R004.datum141.exponent
  root0 := Elkies28.K28R004.datum141.root
  root1 := Elkies28.K28R004.datum142.root
  root2 := Elkies28.K28R004.datum143.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133807)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨956, by decide⟩ ⟨957, by decide⟩ ⟨958, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133807) = [(956, 2), (957, 2), (958, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum141 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum142 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum143 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R004.datum141 (mem004 Elkies28.K28R004.datum141 hm0) ⟨956, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R004.datum142 (mem004 Elkies28.K28R004.datum142 hm1) ⟨957, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R004.datum143 (mem004 Elkies28.K28R004.datum143 hm2) ⟨958, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133807

namespace Row133808
local instance : Fact (Nat.Prime 7573) := ⟨Elkies28.K28R004.datum148.prime⟩
noncomputable def split : SplitData 7573 where
  t0 := Elkies28.K28R004.datum148.translatedRoot
  t1 := Elkies28.K28R004.datum149.translatedRoot
  t2 := Elkies28.K28R004.datum150.translatedRoot
  exponent := Elkies28.K28R004.datum148.exponent
  root0 := Elkies28.K28R004.datum148.root
  root1 := Elkies28.K28R004.datum149.root
  root2 := Elkies28.K28R004.datum150.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133808)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨963, by decide⟩ ⟨964, by decide⟩ ⟨965, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133808) = [(963, 2), (964, 2), (965, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum148 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum149 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum150 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R004.datum148 (mem004 Elkies28.K28R004.datum148 hm0) ⟨963, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R004.datum149 (mem004 Elkies28.K28R004.datum149 hm1) ⟨964, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R004.datum150 (mem004 Elkies28.K28R004.datum150 hm2) ⟨965, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133808

namespace Row133809
local instance : Fact (Nat.Prime 7589) := ⟨Elkies28.K28R004.datum152.prime⟩
noncomputable def split : SplitData 7589 where
  t0 := Elkies28.K28R004.datum152.translatedRoot
  t1 := Elkies28.K28R004.datum153.translatedRoot
  t2 := Elkies28.K28R004.datum154.translatedRoot
  exponent := Elkies28.K28R004.datum152.exponent
  root0 := Elkies28.K28R004.datum152.root
  root1 := Elkies28.K28R004.datum153.root
  root2 := Elkies28.K28R004.datum154.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133809)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨967, by decide⟩ ⟨968, by decide⟩ ⟨969, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133809) = [(967, 2), (968, 2), (969, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum152 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum153 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum154 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R004.datum152 (mem004 Elkies28.K28R004.datum152 hm0) ⟨967, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R004.datum153 (mem004 Elkies28.K28R004.datum153 hm1) ⟨968, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R004.datum154 (mem004 Elkies28.K28R004.datum154 hm2) ⟨969, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133809

namespace Row133810
local instance : Fact (Nat.Prime 7621) := ⟨Elkies28.K28R004.datum157.prime⟩
noncomputable def split : SplitData 7621 where
  t0 := Elkies28.K28R004.datum157.translatedRoot
  t1 := Elkies28.K28R004.datum158.translatedRoot
  t2 := Elkies28.K28R004.datum159.translatedRoot
  exponent := Elkies28.K28R004.datum157.exponent
  root0 := Elkies28.K28R004.datum157.root
  root1 := Elkies28.K28R004.datum158.root
  root2 := Elkies28.K28R004.datum159.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133810)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨972, by decide⟩ ⟨973, by decide⟩ ⟨974, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133810) = [(972, 2), (973, 2), (974, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum157 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum158 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum159 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R004.datum157 (mem004 Elkies28.K28R004.datum157 hm0) ⟨972, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R004.datum158 (mem004 Elkies28.K28R004.datum158 hm1) ⟨973, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R004.datum159 (mem004 Elkies28.K28R004.datum159 hm2) ⟨974, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133810

namespace Row133811
local instance : Fact (Nat.Prime 7643) := ⟨Elkies28.K28R004.datum161.prime⟩
noncomputable def split : SplitData 7643 where
  t0 := Elkies28.K28R004.datum161.translatedRoot
  t1 := Elkies28.K28R004.datum162.translatedRoot
  t2 := Elkies28.K28R004.datum163.translatedRoot
  exponent := Elkies28.K28R004.datum161.exponent
  root0 := Elkies28.K28R004.datum161.root
  root1 := Elkies28.K28R004.datum162.root
  root2 := Elkies28.K28R004.datum163.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133811)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨976, by decide⟩ ⟨977, by decide⟩ ⟨978, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133811) = [(976, 2), (977, 2), (978, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum161 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum162 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum163 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R004.datum161 (mem004 Elkies28.K28R004.datum161 hm0) ⟨976, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R004.datum162 (mem004 Elkies28.K28R004.datum162 hm1) ⟨977, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R004.datum163 (mem004 Elkies28.K28R004.datum163 hm2) ⟨978, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133811

namespace Row133812
local instance : Fact (Nat.Prime 7699) := ⟨Elkies28.K28R004.datum169.prime⟩
noncomputable def split : SplitData 7699 where
  t0 := Elkies28.K28R004.datum169.translatedRoot
  t1 := Elkies28.K28R004.datum170.translatedRoot
  t2 := Elkies28.K28R004.datum171.translatedRoot
  exponent := Elkies28.K28R004.datum169.exponent
  root0 := Elkies28.K28R004.datum169.root
  root1 := Elkies28.K28R004.datum170.root
  root2 := Elkies28.K28R004.datum171.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133812)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨984, by decide⟩ ⟨985, by decide⟩ ⟨986, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133812) = [(984, 2), (985, 2), (986, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum169 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum170 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum171 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R004.datum169 (mem004 Elkies28.K28R004.datum169 hm0) ⟨984, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R004.datum170 (mem004 Elkies28.K28R004.datum170 hm1) ⟨985, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R004.datum171 (mem004 Elkies28.K28R004.datum171 hm2) ⟨986, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133812

namespace Row133813
local instance : Fact (Nat.Prime 7727) := ⟨Elkies28.K28R004.datum172.prime⟩
noncomputable def split : SplitData 7727 where
  t0 := Elkies28.K28R004.datum172.translatedRoot
  t1 := Elkies28.K28R004.datum173.translatedRoot
  t2 := Elkies28.K28R004.datum174.translatedRoot
  exponent := Elkies28.K28R004.datum172.exponent
  root0 := Elkies28.K28R004.datum172.root
  root1 := Elkies28.K28R004.datum173.root
  root2 := Elkies28.K28R004.datum174.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133813)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨987, by decide⟩ ⟨988, by decide⟩ ⟨989, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133813) = [(987, 2), (988, 2), (989, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum172 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum173 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum174 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R004.datum172 (mem004 Elkies28.K28R004.datum172 hm0) ⟨987, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R004.datum173 (mem004 Elkies28.K28R004.datum173 hm1) ⟨988, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R004.datum174 (mem004 Elkies28.K28R004.datum174 hm2) ⟨989, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133813

namespace Row133814
local instance : Fact (Nat.Prime 7741) := ⟨Elkies28.K28R004.datum175.prime⟩
noncomputable def split : SplitData 7741 where
  t0 := Elkies28.K28R004.datum175.translatedRoot
  t1 := Elkies28.K28R004.datum176.translatedRoot
  t2 := Elkies28.K28R004.datum177.translatedRoot
  exponent := Elkies28.K28R004.datum175.exponent
  root0 := Elkies28.K28R004.datum175.root
  root1 := Elkies28.K28R004.datum176.root
  root2 := Elkies28.K28R004.datum177.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133814)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨990, by decide⟩ ⟨991, by decide⟩ ⟨992, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133814) = [(990, 2), (991, 2), (992, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum175 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum176 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum177 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R004.datum175 (mem004 Elkies28.K28R004.datum175 hm0) ⟨990, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R004.datum176 (mem004 Elkies28.K28R004.datum176 hm1) ⟨991, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R004.datum177 (mem004 Elkies28.K28R004.datum177 hm2) ⟨992, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133814

namespace Row133815
local instance : Fact (Nat.Prime 7793) := ⟨Elkies28.K28R004.datum182.prime⟩
noncomputable def split : SplitData 7793 where
  t0 := Elkies28.K28R004.datum182.translatedRoot
  t1 := Elkies28.K28R004.datum183.translatedRoot
  t2 := Elkies28.K28R004.datum184.translatedRoot
  exponent := Elkies28.K28R004.datum182.exponent
  root0 := Elkies28.K28R004.datum182.root
  root1 := Elkies28.K28R004.datum183.root
  root2 := Elkies28.K28R004.datum184.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133815)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨997, by decide⟩ ⟨998, by decide⟩ ⟨999, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133815) = [(997, 2), (998, 2), (999, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum182 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum183 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum184 ∈ Elkies28.K28C004.rawData := by simp [Elkies28.K28C004.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R004.datum182 (mem004 Elkies28.K28R004.datum182 hm0) ⟨997, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R004.datum183 (mem004 Elkies28.K28R004.datum183 hm1) ⟨998, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R004.datum184 (mem004 Elkies28.K28R004.datum184 hm2) ⟨999, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133815

namespace Row133816
local instance : Fact (Nat.Prime 7853) := ⟨Elkies28.K28R004.datum187.prime⟩
noncomputable def split : SplitData 7853 where
  t0 := Elkies28.K28R004.datum187.translatedRoot
  t1 := Elkies28.K28R004.datum188.translatedRoot
  t2 := Elkies28.K28R004.datum189.translatedRoot
  exponent := Elkies28.K28R004.datum187.exponent
  root0 := Elkies28.K28R004.datum187.root
  root1 := Elkies28.K28R004.datum188.root
  root2 := Elkies28.K28R004.datum189.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133816)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1002, by decide⟩ ⟨1003, by decide⟩ ⟨1004, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133816) = [(1002, 2), (1003, 2), (1004, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum187 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum188 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum189 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R004.datum187 (mem005 Elkies28.K28R004.datum187 hm0) ⟨1002, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R004.datum188 (mem005 Elkies28.K28R004.datum188 hm1) ⟨1003, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R004.datum189 (mem005 Elkies28.K28R004.datum189 hm2) ⟨1004, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133816

namespace Row133817
local instance : Fact (Nat.Prime 7879) := ⟨Elkies28.K28R004.datum192.prime⟩
noncomputable def split : SplitData 7879 where
  t0 := Elkies28.K28R004.datum192.translatedRoot
  t1 := Elkies28.K28R004.datum193.translatedRoot
  t2 := Elkies28.K28R004.datum194.translatedRoot
  exponent := Elkies28.K28R004.datum192.exponent
  root0 := Elkies28.K28R004.datum192.root
  root1 := Elkies28.K28R004.datum193.root
  root2 := Elkies28.K28R004.datum194.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133817)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1007, by decide⟩ ⟨1008, by decide⟩ ⟨1009, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133817) = [(1007, 2), (1008, 2), (1009, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum192 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum193 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum194 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R004.datum192 (mem005 Elkies28.K28R004.datum192 hm0) ⟨1007, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R004.datum193 (mem005 Elkies28.K28R004.datum193 hm1) ⟨1008, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R004.datum194 (mem005 Elkies28.K28R004.datum194 hm2) ⟨1009, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133817

namespace Row133818
local instance : Fact (Nat.Prime 8017) := ⟨Elkies28.K28R005.datum002.prime⟩
noncomputable def split : SplitData 8017 where
  t0 := Elkies28.K28R005.datum002.translatedRoot
  t1 := Elkies28.K28R005.datum003.translatedRoot
  t2 := Elkies28.K28R005.datum004.translatedRoot
  exponent := Elkies28.K28R005.datum002.exponent
  root0 := Elkies28.K28R005.datum002.root
  root1 := Elkies28.K28R005.datum003.root
  root2 := Elkies28.K28R005.datum004.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133818)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1017, by decide⟩ ⟨1018, by decide⟩ ⟨1019, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133818) = [(1017, 2), (1018, 2), (1019, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum002 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum003 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum004 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R005.datum002 (mem005 Elkies28.K28R005.datum002 hm0) ⟨1017, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R005.datum003 (mem005 Elkies28.K28R005.datum003 hm1) ⟨1018, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R005.datum004 (mem005 Elkies28.K28R005.datum004 hm2) ⟨1019, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133818

namespace Row133819
local instance : Fact (Nat.Prime 8237) := ⟨Elkies28.K28R005.datum017.prime⟩
noncomputable def split : SplitData 8237 where
  t0 := Elkies28.K28R005.datum017.translatedRoot
  t1 := Elkies28.K28R005.datum018.translatedRoot
  t2 := Elkies28.K28R005.datum019.translatedRoot
  exponent := Elkies28.K28R005.datum017.exponent
  root0 := Elkies28.K28R005.datum017.root
  root1 := Elkies28.K28R005.datum018.root
  root2 := Elkies28.K28R005.datum019.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133819)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1032, by decide⟩ ⟨1033, by decide⟩ ⟨1034, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133819) = [(1032, 2), (1033, 2), (1034, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum017 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum018 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum019 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R005.datum017 (mem005 Elkies28.K28R005.datum017 hm0) ⟨1032, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R005.datum018 (mem005 Elkies28.K28R005.datum018 hm1) ⟨1033, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R005.datum019 (mem005 Elkies28.K28R005.datum019 hm2) ⟨1034, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133819

namespace Row133820
local instance : Fact (Nat.Prime 8263) := ⟨Elkies28.K28R005.datum021.prime⟩
noncomputable def split : SplitData 8263 where
  t0 := Elkies28.K28R005.datum021.translatedRoot
  t1 := Elkies28.K28R005.datum022.translatedRoot
  t2 := Elkies28.K28R005.datum023.translatedRoot
  exponent := Elkies28.K28R005.datum021.exponent
  root0 := Elkies28.K28R005.datum021.root
  root1 := Elkies28.K28R005.datum022.root
  root2 := Elkies28.K28R005.datum023.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133820)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1036, by decide⟩ ⟨1037, by decide⟩ ⟨1038, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133820) = [(1036, 2), (1037, 2), (1038, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum021 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum022 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum023 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R005.datum021 (mem005 Elkies28.K28R005.datum021 hm0) ⟨1036, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R005.datum022 (mem005 Elkies28.K28R005.datum022 hm1) ⟨1037, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R005.datum023 (mem005 Elkies28.K28R005.datum023 hm2) ⟨1038, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133820

namespace Row133821
local instance : Fact (Nat.Prime 8273) := ⟨Elkies28.K28R005.datum025.prime⟩
noncomputable def split : SplitData 8273 where
  t0 := Elkies28.K28R005.datum025.translatedRoot
  t1 := Elkies28.K28R005.datum026.translatedRoot
  t2 := Elkies28.K28R005.datum027.translatedRoot
  exponent := Elkies28.K28R005.datum025.exponent
  root0 := Elkies28.K28R005.datum025.root
  root1 := Elkies28.K28R005.datum026.root
  root2 := Elkies28.K28R005.datum027.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133821)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1040, by decide⟩ ⟨1041, by decide⟩ ⟨1042, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133821) = [(1040, 2), (1041, 2), (1042, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum025 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum026 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum027 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R005.datum025 (mem005 Elkies28.K28R005.datum025 hm0) ⟨1040, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R005.datum026 (mem005 Elkies28.K28R005.datum026 hm1) ⟨1041, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R005.datum027 (mem005 Elkies28.K28R005.datum027 hm2) ⟨1042, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133821

namespace Row133822
local instance : Fact (Nat.Prime 8353) := ⟨Elkies28.K28R005.datum034.prime⟩
noncomputable def split : SplitData 8353 where
  t0 := Elkies28.K28R005.datum034.translatedRoot
  t1 := Elkies28.K28R005.datum035.translatedRoot
  t2 := Elkies28.K28R005.datum036.translatedRoot
  exponent := Elkies28.K28R005.datum034.exponent
  root0 := Elkies28.K28R005.datum034.root
  root1 := Elkies28.K28R005.datum035.root
  root2 := Elkies28.K28R005.datum036.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133822)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1049, by decide⟩ ⟨1050, by decide⟩ ⟨1051, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133822) = [(1049, 2), (1050, 2), (1051, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum034 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum035 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum036 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R005.datum034 (mem005 Elkies28.K28R005.datum034 hm0) ⟨1049, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R005.datum035 (mem005 Elkies28.K28R005.datum035 hm1) ⟨1050, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R005.datum036 (mem005 Elkies28.K28R005.datum036 hm2) ⟨1051, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133822

namespace Row133823
local instance : Fact (Nat.Prime 8377) := ⟨Elkies28.K28R005.datum038.prime⟩
noncomputable def split : SplitData 8377 where
  t0 := Elkies28.K28R005.datum038.translatedRoot
  t1 := Elkies28.K28R005.datum039.translatedRoot
  t2 := Elkies28.K28R005.datum040.translatedRoot
  exponent := Elkies28.K28R005.datum038.exponent
  root0 := Elkies28.K28R005.datum038.root
  root1 := Elkies28.K28R005.datum039.root
  root2 := Elkies28.K28R005.datum040.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133823)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1053, by decide⟩ ⟨1054, by decide⟩ ⟨1055, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133823) = [(1053, 2), (1054, 2), (1055, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum038 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum039 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum040 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R005.datum038 (mem005 Elkies28.K28R005.datum038 hm0) ⟨1053, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R005.datum039 (mem005 Elkies28.K28R005.datum039 hm1) ⟨1054, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R005.datum040 (mem005 Elkies28.K28R005.datum040 hm2) ⟨1055, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133823

namespace Row133824
local instance : Fact (Nat.Prime 8467) := ⟨Elkies28.K28R005.datum046.prime⟩
noncomputable def split : SplitData 8467 where
  t0 := Elkies28.K28R005.datum046.translatedRoot
  t1 := Elkies28.K28R005.datum047.translatedRoot
  t2 := Elkies28.K28R005.datum048.translatedRoot
  exponent := Elkies28.K28R005.datum046.exponent
  root0 := Elkies28.K28R005.datum046.root
  root1 := Elkies28.K28R005.datum047.root
  root2 := Elkies28.K28R005.datum048.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133824)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1061, by decide⟩ ⟨1062, by decide⟩ ⟨1063, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133824) = [(1061, 2), (1062, 2), (1063, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum046 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum047 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum048 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R005.datum046 (mem005 Elkies28.K28R005.datum046 hm0) ⟨1061, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R005.datum047 (mem005 Elkies28.K28R005.datum047 hm1) ⟨1062, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R005.datum048 (mem005 Elkies28.K28R005.datum048 hm2) ⟨1063, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133824

namespace Row133825
local instance : Fact (Nat.Prime 8543) := ⟨Elkies28.K28R005.datum054.prime⟩
noncomputable def split : SplitData 8543 where
  t0 := Elkies28.K28R005.datum054.translatedRoot
  t1 := Elkies28.K28R005.datum055.translatedRoot
  t2 := Elkies28.K28R005.datum056.translatedRoot
  exponent := Elkies28.K28R005.datum054.exponent
  root0 := Elkies28.K28R005.datum054.root
  root1 := Elkies28.K28R005.datum055.root
  root2 := Elkies28.K28R005.datum056.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133825)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1069, by decide⟩ ⟨1070, by decide⟩ ⟨1071, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133825) = [(1069, 2), (1070, 2), (1071, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum054 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum055 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum056 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R005.datum054 (mem005 Elkies28.K28R005.datum054 hm0) ⟨1069, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R005.datum055 (mem005 Elkies28.K28R005.datum055 hm1) ⟨1070, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R005.datum056 (mem005 Elkies28.K28R005.datum056 hm2) ⟨1071, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133825

namespace Row133826
local instance : Fact (Nat.Prime 8609) := ⟨Elkies28.K28R005.datum058.prime⟩
noncomputable def split : SplitData 8609 where
  t0 := Elkies28.K28R005.datum058.translatedRoot
  t1 := Elkies28.K28R005.datum059.translatedRoot
  t2 := Elkies28.K28R005.datum060.translatedRoot
  exponent := Elkies28.K28R005.datum058.exponent
  root0 := Elkies28.K28R005.datum058.root
  root1 := Elkies28.K28R005.datum059.root
  root2 := Elkies28.K28R005.datum060.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133826)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1073, by decide⟩ ⟨1074, by decide⟩ ⟨1075, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133826) = [(1073, 2), (1074, 2), (1075, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum058 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum059 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum060 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R005.datum058 (mem005 Elkies28.K28R005.datum058 hm0) ⟨1073, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R005.datum059 (mem005 Elkies28.K28R005.datum059 hm1) ⟨1074, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R005.datum060 (mem005 Elkies28.K28R005.datum060 hm2) ⟨1075, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133826

namespace Row133827
local instance : Fact (Nat.Prime 8627) := ⟨Elkies28.K28R005.datum061.prime⟩
noncomputable def split : SplitData 8627 where
  t0 := Elkies28.K28R005.datum061.translatedRoot
  t1 := Elkies28.K28R005.datum062.translatedRoot
  t2 := Elkies28.K28R005.datum063.translatedRoot
  exponent := Elkies28.K28R005.datum061.exponent
  root0 := Elkies28.K28R005.datum061.root
  root1 := Elkies28.K28R005.datum062.root
  root2 := Elkies28.K28R005.datum063.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133827)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1076, by decide⟩ ⟨1077, by decide⟩ ⟨1078, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133827) = [(1076, 2), (1077, 2), (1078, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum061 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum062 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum063 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R005.datum061 (mem005 Elkies28.K28R005.datum061 hm0) ⟨1076, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R005.datum062 (mem005 Elkies28.K28R005.datum062 hm1) ⟨1077, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R005.datum063 (mem005 Elkies28.K28R005.datum063 hm2) ⟨1078, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133827

namespace Row133828
local instance : Fact (Nat.Prime 8629) := ⟨Elkies28.K28R005.datum064.prime⟩
noncomputable def split : SplitData 8629 where
  t0 := Elkies28.K28R005.datum064.translatedRoot
  t1 := Elkies28.K28R005.datum065.translatedRoot
  t2 := Elkies28.K28R005.datum066.translatedRoot
  exponent := Elkies28.K28R005.datum064.exponent
  root0 := Elkies28.K28R005.datum064.root
  root1 := Elkies28.K28R005.datum065.root
  root2 := Elkies28.K28R005.datum066.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133828)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1079, by decide⟩ ⟨1080, by decide⟩ ⟨1081, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133828) = [(1079, 2), (1080, 2), (1081, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum064 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum065 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum066 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R005.datum064 (mem005 Elkies28.K28R005.datum064 hm0) ⟨1079, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R005.datum065 (mem005 Elkies28.K28R005.datum065 hm1) ⟨1080, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R005.datum066 (mem005 Elkies28.K28R005.datum066 hm2) ⟨1081, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133828

namespace Row133829
local instance : Fact (Nat.Prime 8753) := ⟨Elkies28.K28R005.datum076.prime⟩
noncomputable def split : SplitData 8753 where
  t0 := Elkies28.K28R005.datum076.translatedRoot
  t1 := Elkies28.K28R005.datum077.translatedRoot
  t2 := Elkies28.K28R005.datum078.translatedRoot
  exponent := Elkies28.K28R005.datum076.exponent
  root0 := Elkies28.K28R005.datum076.root
  root1 := Elkies28.K28R005.datum077.root
  root2 := Elkies28.K28R005.datum078.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133829)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1091, by decide⟩ ⟨1092, by decide⟩ ⟨1093, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133829) = [(1091, 2), (1092, 2), (1093, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum076 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum077 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum078 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R005.datum076 (mem005 Elkies28.K28R005.datum076 hm0) ⟨1091, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R005.datum077 (mem005 Elkies28.K28R005.datum077 hm1) ⟨1092, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R005.datum078 (mem005 Elkies28.K28R005.datum078 hm2) ⟨1093, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133829

namespace Row133830
local instance : Fact (Nat.Prime 8803) := ⟨Elkies28.K28R005.datum080.prime⟩
noncomputable def split : SplitData 8803 where
  t0 := Elkies28.K28R005.datum080.translatedRoot
  t1 := Elkies28.K28R005.datum081.translatedRoot
  t2 := Elkies28.K28R005.datum082.translatedRoot
  exponent := Elkies28.K28R005.datum080.exponent
  root0 := Elkies28.K28R005.datum080.root
  root1 := Elkies28.K28R005.datum081.root
  root2 := Elkies28.K28R005.datum082.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133830)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1095, by decide⟩ ⟨1096, by decide⟩ ⟨1097, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133830) = [(1095, 2), (1096, 2), (1097, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum080 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum081 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum082 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R005.datum080 (mem005 Elkies28.K28R005.datum080 hm0) ⟨1095, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R005.datum081 (mem005 Elkies28.K28R005.datum081 hm1) ⟨1096, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R005.datum082 (mem005 Elkies28.K28R005.datum082 hm2) ⟨1097, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133830

namespace Row133831
local instance : Fact (Nat.Prime 8821) := ⟨Elkies28.K28R005.datum085.prime⟩
noncomputable def split : SplitData 8821 where
  t0 := Elkies28.K28R005.datum085.translatedRoot
  t1 := Elkies28.K28R005.datum086.translatedRoot
  t2 := Elkies28.K28R005.datum087.translatedRoot
  exponent := Elkies28.K28R005.datum085.exponent
  root0 := Elkies28.K28R005.datum085.root
  root1 := Elkies28.K28R005.datum086.root
  root2 := Elkies28.K28R005.datum087.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133831)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1100, by decide⟩ ⟨1101, by decide⟩ ⟨1102, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133831) = [(1100, 2), (1101, 2), (1102, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum085 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum086 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum087 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R005.datum085 (mem005 Elkies28.K28R005.datum085 hm0) ⟨1100, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R005.datum086 (mem005 Elkies28.K28R005.datum086 hm1) ⟨1101, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R005.datum087 (mem005 Elkies28.K28R005.datum087 hm2) ⟨1102, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133831

namespace Row133832
local instance : Fact (Nat.Prime 8867) := ⟨Elkies28.K28R005.datum090.prime⟩
noncomputable def split : SplitData 8867 where
  t0 := Elkies28.K28R005.datum090.translatedRoot
  t1 := Elkies28.K28R005.datum091.translatedRoot
  t2 := Elkies28.K28R005.datum092.translatedRoot
  exponent := Elkies28.K28R005.datum090.exponent
  root0 := Elkies28.K28R005.datum090.root
  root1 := Elkies28.K28R005.datum091.root
  root2 := Elkies28.K28R005.datum092.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133832)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1105, by decide⟩ ⟨1106, by decide⟩ ⟨1107, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133832) = [(1105, 2), (1106, 2), (1107, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum090 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum091 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum092 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R005.datum090 (mem005 Elkies28.K28R005.datum090 hm0) ⟨1105, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R005.datum091 (mem005 Elkies28.K28R005.datum091 hm1) ⟨1106, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R005.datum092 (mem005 Elkies28.K28R005.datum092 hm2) ⟨1107, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133832

namespace Row133833
local instance : Fact (Nat.Prime 9013) := ⟨Elkies28.K28R005.datum100.prime⟩
noncomputable def split : SplitData 9013 where
  t0 := Elkies28.K28R005.datum100.translatedRoot
  t1 := Elkies28.K28R005.datum101.translatedRoot
  t2 := Elkies28.K28R005.datum102.translatedRoot
  exponent := Elkies28.K28R005.datum100.exponent
  root0 := Elkies28.K28R005.datum100.root
  root1 := Elkies28.K28R005.datum101.root
  root2 := Elkies28.K28R005.datum102.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133833)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1115, by decide⟩ ⟨1116, by decide⟩ ⟨1117, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133833) = [(1115, 2), (1116, 2), (1117, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum100 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum101 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum102 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R005.datum100 (mem005 Elkies28.K28R005.datum100 hm0) ⟨1115, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R005.datum101 (mem005 Elkies28.K28R005.datum101 hm1) ⟨1116, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R005.datum102 (mem005 Elkies28.K28R005.datum102 hm2) ⟨1117, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133833

namespace Row133834
local instance : Fact (Nat.Prime 9029) := ⟨Elkies28.K28R005.datum103.prime⟩
noncomputable def split : SplitData 9029 where
  t0 := Elkies28.K28R005.datum103.translatedRoot
  t1 := Elkies28.K28R005.datum104.translatedRoot
  t2 := Elkies28.K28R005.datum105.translatedRoot
  exponent := Elkies28.K28R005.datum103.exponent
  root0 := Elkies28.K28R005.datum103.root
  root1 := Elkies28.K28R005.datum104.root
  root2 := Elkies28.K28R005.datum105.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133834)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1118, by decide⟩ ⟨1119, by decide⟩ ⟨1120, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133834) = [(1118, 2), (1119, 2), (1120, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum103 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum104 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum105 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R005.datum103 (mem005 Elkies28.K28R005.datum103 hm0) ⟨1118, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R005.datum104 (mem005 Elkies28.K28R005.datum104 hm1) ⟨1119, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R005.datum105 (mem005 Elkies28.K28R005.datum105 hm2) ⟨1120, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133834

namespace Row133835
local instance : Fact (Nat.Prime 9239) := ⟨Elkies28.K28R005.datum119.prime⟩
noncomputable def split : SplitData 9239 where
  t0 := Elkies28.K28R005.datum119.translatedRoot
  t1 := Elkies28.K28R005.datum120.translatedRoot
  t2 := Elkies28.K28R005.datum121.translatedRoot
  exponent := Elkies28.K28R005.datum119.exponent
  root0 := Elkies28.K28R005.datum119.root
  root1 := Elkies28.K28R005.datum120.root
  root2 := Elkies28.K28R005.datum121.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133835)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1134, by decide⟩ ⟨1135, by decide⟩ ⟨1136, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133835) = [(1134, 2), (1135, 2), (1136, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum119 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum120 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum121 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R005.datum119 (mem005 Elkies28.K28R005.datum119 hm0) ⟨1134, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R005.datum120 (mem005 Elkies28.K28R005.datum120 hm1) ⟨1135, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R005.datum121 (mem005 Elkies28.K28R005.datum121 hm2) ⟨1136, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133835

namespace Row133836
local instance : Fact (Nat.Prime 9293) := ⟨Elkies28.K28R005.datum124.prime⟩
noncomputable def split : SplitData 9293 where
  t0 := Elkies28.K28R005.datum124.translatedRoot
  t1 := Elkies28.K28R005.datum125.translatedRoot
  t2 := Elkies28.K28R005.datum126.translatedRoot
  exponent := Elkies28.K28R005.datum124.exponent
  root0 := Elkies28.K28R005.datum124.root
  root1 := Elkies28.K28R005.datum125.root
  root2 := Elkies28.K28R005.datum126.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133836)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1139, by decide⟩ ⟨1140, by decide⟩ ⟨1141, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133836) = [(1139, 2), (1140, 2), (1141, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum124 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum125 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum126 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R005.datum124 (mem005 Elkies28.K28R005.datum124 hm0) ⟨1139, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R005.datum125 (mem005 Elkies28.K28R005.datum125 hm1) ⟨1140, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R005.datum126 (mem005 Elkies28.K28R005.datum126 hm2) ⟨1141, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133836

namespace Row133837
local instance : Fact (Nat.Prime 9349) := ⟨Elkies28.K28R005.datum131.prime⟩
noncomputable def split : SplitData 9349 where
  t0 := Elkies28.K28R005.datum131.translatedRoot
  t1 := Elkies28.K28R005.datum132.translatedRoot
  t2 := Elkies28.K28R005.datum133.translatedRoot
  exponent := Elkies28.K28R005.datum131.exponent
  root0 := Elkies28.K28R005.datum131.root
  root1 := Elkies28.K28R005.datum132.root
  root2 := Elkies28.K28R005.datum133.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133837)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1146, by decide⟩ ⟨1147, by decide⟩ ⟨1148, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133837) = [(1146, 2), (1147, 2), (1148, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum131 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum132 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum133 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R005.datum131 (mem005 Elkies28.K28R005.datum131 hm0) ⟨1146, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R005.datum132 (mem005 Elkies28.K28R005.datum132 hm1) ⟨1147, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R005.datum133 (mem005 Elkies28.K28R005.datum133 hm2) ⟨1148, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133837

namespace Row133838
local instance : Fact (Nat.Prime 9371) := ⟨Elkies28.K28R005.datum134.prime⟩
noncomputable def split : SplitData 9371 where
  t0 := Elkies28.K28R005.datum134.translatedRoot
  t1 := Elkies28.K28R005.datum135.translatedRoot
  t2 := Elkies28.K28R005.datum136.translatedRoot
  exponent := Elkies28.K28R005.datum134.exponent
  root0 := Elkies28.K28R005.datum134.root
  root1 := Elkies28.K28R005.datum135.root
  root2 := Elkies28.K28R005.datum136.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133838)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1149, by decide⟩ ⟨1150, by decide⟩ ⟨1151, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133838) = [(1149, 2), (1150, 2), (1151, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum134 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum135 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum136 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R005.datum134 (mem005 Elkies28.K28R005.datum134 hm0) ⟨1149, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R005.datum135 (mem005 Elkies28.K28R005.datum135 hm1) ⟨1150, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R005.datum136 (mem005 Elkies28.K28R005.datum136 hm2) ⟨1151, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133838

namespace Row133839
local instance : Fact (Nat.Prime 9413) := ⟨Elkies28.K28R005.datum140.prime⟩
noncomputable def split : SplitData 9413 where
  t0 := Elkies28.K28R005.datum140.translatedRoot
  t1 := Elkies28.K28R005.datum141.translatedRoot
  t2 := Elkies28.K28R005.datum142.translatedRoot
  exponent := Elkies28.K28R005.datum140.exponent
  root0 := Elkies28.K28R005.datum140.root
  root1 := Elkies28.K28R005.datum141.root
  root2 := Elkies28.K28R005.datum142.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133839)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1155, by decide⟩ ⟨1156, by decide⟩ ⟨1157, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133839) = [(1155, 2), (1156, 2), (1157, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum140 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum141 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum142 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R005.datum140 (mem005 Elkies28.K28R005.datum140 hm0) ⟨1155, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R005.datum141 (mem005 Elkies28.K28R005.datum141 hm1) ⟨1156, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R005.datum142 (mem005 Elkies28.K28R005.datum142 hm2) ⟨1157, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133839

namespace Row133840
local instance : Fact (Nat.Prime 9431) := ⟨Elkies28.K28R005.datum145.prime⟩
noncomputable def split : SplitData 9431 where
  t0 := Elkies28.K28R005.datum145.translatedRoot
  t1 := Elkies28.K28R005.datum146.translatedRoot
  t2 := Elkies28.K28R005.datum147.translatedRoot
  exponent := Elkies28.K28R005.datum145.exponent
  root0 := Elkies28.K28R005.datum145.root
  root1 := Elkies28.K28R005.datum146.root
  root2 := Elkies28.K28R005.datum147.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133840)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1160, by decide⟩ ⟨1161, by decide⟩ ⟨1162, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133840) = [(1160, 2), (1161, 2), (1162, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum145 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum146 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum147 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R005.datum145 (mem005 Elkies28.K28R005.datum145 hm0) ⟨1160, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R005.datum146 (mem005 Elkies28.K28R005.datum146 hm1) ⟨1161, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R005.datum147 (mem005 Elkies28.K28R005.datum147 hm2) ⟨1162, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133840

namespace Row133841
local instance : Fact (Nat.Prime 9461) := ⟨Elkies28.K28R005.datum150.prime⟩
noncomputable def split : SplitData 9461 where
  t0 := Elkies28.K28R005.datum150.translatedRoot
  t1 := Elkies28.K28R005.datum151.translatedRoot
  t2 := Elkies28.K28R005.datum152.translatedRoot
  exponent := Elkies28.K28R005.datum150.exponent
  root0 := Elkies28.K28R005.datum150.root
  root1 := Elkies28.K28R005.datum151.root
  root2 := Elkies28.K28R005.datum152.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133841)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1165, by decide⟩ ⟨1166, by decide⟩ ⟨1167, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133841) = [(1165, 2), (1166, 2), (1167, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum150 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum151 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum152 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R005.datum150 (mem005 Elkies28.K28R005.datum150 hm0) ⟨1165, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R005.datum151 (mem005 Elkies28.K28R005.datum151 hm1) ⟨1166, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R005.datum152 (mem005 Elkies28.K28R005.datum152 hm2) ⟨1167, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133841

namespace Row133842
local instance : Fact (Nat.Prime 9479) := ⟨Elkies28.K28R005.datum156.prime⟩
noncomputable def split : SplitData 9479 where
  t0 := Elkies28.K28R005.datum156.translatedRoot
  t1 := Elkies28.K28R005.datum157.translatedRoot
  t2 := Elkies28.K28R005.datum158.translatedRoot
  exponent := Elkies28.K28R005.datum156.exponent
  root0 := Elkies28.K28R005.datum156.root
  root1 := Elkies28.K28R005.datum157.root
  root2 := Elkies28.K28R005.datum158.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133842)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1171, by decide⟩ ⟨1172, by decide⟩ ⟨1173, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133842) = [(1171, 2), (1172, 2), (1173, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum156 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum157 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum158 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R005.datum156 (mem005 Elkies28.K28R005.datum156 hm0) ⟨1171, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R005.datum157 (mem005 Elkies28.K28R005.datum157 hm1) ⟨1172, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R005.datum158 (mem005 Elkies28.K28R005.datum158 hm2) ⟨1173, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133842

namespace Row133843
local instance : Fact (Nat.Prime 9623) := ⟨Elkies28.K28R005.datum164.prime⟩
noncomputable def split : SplitData 9623 where
  t0 := Elkies28.K28R005.datum164.translatedRoot
  t1 := Elkies28.K28R005.datum165.translatedRoot
  t2 := Elkies28.K28R005.datum166.translatedRoot
  exponent := Elkies28.K28R005.datum164.exponent
  root0 := Elkies28.K28R005.datum164.root
  root1 := Elkies28.K28R005.datum165.root
  root2 := Elkies28.K28R005.datum166.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133843)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1179, by decide⟩ ⟨1180, by decide⟩ ⟨1181, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133843) = [(1179, 2), (1180, 2), (1181, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum164 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum165 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum166 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R005.datum164 (mem005 Elkies28.K28R005.datum164 hm0) ⟨1179, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R005.datum165 (mem005 Elkies28.K28R005.datum165 hm1) ⟨1180, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R005.datum166 (mem005 Elkies28.K28R005.datum166 hm2) ⟨1181, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133843

namespace Row133844
local instance : Fact (Nat.Prime 9643) := ⟨Elkies28.K28R005.datum168.prime⟩
noncomputable def split : SplitData 9643 where
  t0 := Elkies28.K28R005.datum168.translatedRoot
  t1 := Elkies28.K28R005.datum169.translatedRoot
  t2 := Elkies28.K28R005.datum170.translatedRoot
  exponent := Elkies28.K28R005.datum168.exponent
  root0 := Elkies28.K28R005.datum168.root
  root1 := Elkies28.K28R005.datum169.root
  root2 := Elkies28.K28R005.datum170.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133844)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1183, by decide⟩ ⟨1184, by decide⟩ ⟨1185, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133844) = [(1183, 2), (1184, 2), (1185, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum168 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum169 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum170 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R005.datum168 (mem005 Elkies28.K28R005.datum168 hm0) ⟨1183, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R005.datum169 (mem005 Elkies28.K28R005.datum169 hm1) ⟨1184, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R005.datum170 (mem005 Elkies28.K28R005.datum170 hm2) ⟨1185, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133844

def part000 : List (Fin 149155) := [rowFin 133745, rowFin 133746, rowFin 133747, rowFin 133748, rowFin 133749, rowFin 133750, rowFin 133751, rowFin 133752, rowFin 133753, rowFin 133754]

def part001 : List (Fin 149155) := [rowFin 133755, rowFin 133756, rowFin 133757, rowFin 133758, rowFin 133759, rowFin 133760, rowFin 133761, rowFin 133762, rowFin 133763, rowFin 133764]

def part002 : List (Fin 149155) := [rowFin 133765, rowFin 133766, rowFin 133767, rowFin 133768, rowFin 133769, rowFin 133770, rowFin 133771, rowFin 133772, rowFin 133773, rowFin 133774]

def part003 : List (Fin 149155) := [rowFin 133775, rowFin 133776, rowFin 133777, rowFin 133778, rowFin 133779, rowFin 133780, rowFin 133781, rowFin 133782, rowFin 133783, rowFin 133784]

def part004 : List (Fin 149155) := [rowFin 133785, rowFin 133786, rowFin 133787, rowFin 133788, rowFin 133789, rowFin 133790, rowFin 133791, rowFin 133792, rowFin 133793, rowFin 133794]

def part005 : List (Fin 149155) := [rowFin 133795, rowFin 133796, rowFin 133797, rowFin 133798, rowFin 133799, rowFin 133800, rowFin 133801, rowFin 133802, rowFin 133803, rowFin 133804]

def part006 : List (Fin 149155) := [rowFin 133805, rowFin 133806, rowFin 133807, rowFin 133808, rowFin 133809, rowFin 133810, rowFin 133811, rowFin 133812, rowFin 133813, rowFin 133814]

def part007 : List (Fin 149155) := [rowFin 133815, rowFin 133816, rowFin 133817, rowFin 133818, rowFin 133819, rowFin 133820, rowFin 133821, rowFin 133822, rowFin 133823, rowFin 133824]

def part008 : List (Fin 149155) := [rowFin 133825, rowFin 133826, rowFin 133827, rowFin 133828, rowFin 133829, rowFin 133830, rowFin 133831, rowFin 133832, rowFin 133833, rowFin 133834]

def part009 : List (Fin 149155) := [rowFin 133835, rowFin 133836, rowFin 133837, rowFin 133838, rowFin 133839, rowFin 133840, rowFin 133841, rowFin 133842, rowFin 133843, rowFin 133844]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row133745.done (And.intro Row133746.done (And.intro Row133747.done (And.intro Row133748.done (And.intro Row133749.done (And.intro Row133750.done (And.intro Row133751.done (And.intro Row133752.done (And.intro Row133753.done (Row133754.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row133755.done (And.intro Row133756.done (And.intro Row133757.done (And.intro Row133758.done (And.intro Row133759.done (And.intro Row133760.done (And.intro Row133761.done (And.intro Row133762.done (And.intro Row133763.done (Row133764.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row133765.done (And.intro Row133766.done (And.intro Row133767.done (And.intro Row133768.done (And.intro Row133769.done (And.intro Row133770.done (And.intro Row133771.done (And.intro Row133772.done (And.intro Row133773.done (Row133774.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row133775.done (And.intro Row133776.done (And.intro Row133777.done (And.intro Row133778.done (And.intro Row133779.done (And.intro Row133780.done (And.intro Row133781.done (And.intro Row133782.done (And.intro Row133783.done (Row133784.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row133785.done (And.intro Row133786.done (And.intro Row133787.done (And.intro Row133788.done (And.intro Row133789.done (And.intro Row133790.done (And.intro Row133791.done (And.intro Row133792.done (And.intro Row133793.done (Row133794.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row133795.done (And.intro Row133796.done (And.intro Row133797.done (And.intro Row133798.done (And.intro Row133799.done (And.intro Row133800.done (And.intro Row133801.done (And.intro Row133802.done (And.intro Row133803.done (Row133804.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row133805.done (And.intro Row133806.done (And.intro Row133807.done (And.intro Row133808.done (And.intro Row133809.done (And.intro Row133810.done (And.intro Row133811.done (And.intro Row133812.done (And.intro Row133813.done (Row133814.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row133815.done (And.intro Row133816.done (And.intro Row133817.done (And.intro Row133818.done (And.intro Row133819.done (And.intro Row133820.done (And.intro Row133821.done (And.intro Row133822.done (And.intro Row133823.done (Row133824.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row133825.done (And.intro Row133826.done (And.intro Row133827.done (And.intro Row133828.done (And.intro Row133829.done (And.intro Row133830.done (And.intro Row133831.done (And.intro Row133832.done (And.intro Row133833.done (Row133834.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row133835.done (And.intro Row133836.done (And.intro Row133837.done (And.intro Row133838.done (And.intro Row133839.done (And.intro Row133840.done (And.intro Row133841.done (And.intro Row133842.done (And.intro Row133843.done (Row133844.done)))))))))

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
end Elkies28.ScalarShards.G001
