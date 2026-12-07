import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Q033
import roots.K28Q034

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G052
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem153 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C153.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N002.rawData,
    Elkies28.K28T00N019.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))))

private lemma mem154 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C154.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N002.rawData,
    Elkies28.K28T00N019.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))))

private lemma mem155 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C155.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N002.rawData,
    Elkies28.K28T00N019.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))

private lemma mem156 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C156.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N002.rawData,
    Elkies28.K28T00N019.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))

namespace Row138748
local instance : Fact (Nat.Prime 358931) := ⟨Elkies28.K28Q033.datum025.prime⟩
noncomputable def split : SplitData 358931 where
  t0 := Elkies28.K28Q033.datum025.translatedRoot
  t1 := Elkies28.K28Q033.datum026.translatedRoot
  t2 := Elkies28.K28Q033.datum027.translatedRoot
  exponent := Elkies28.K28Q033.datum025.exponent
  root0 := Elkies28.K28Q033.datum025.root
  root1 := Elkies28.K28Q033.datum026.root
  root2 := Elkies28.K28Q033.datum027.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138748)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30642, by decide⟩ ⟨30643, by decide⟩ ⟨30644, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138748) = [(30642, 2), (30643, 2), (30644, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum025 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum026 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum027 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q033.datum025 (mem153 Elkies28.K28Q033.datum025 hm0) ⟨30642, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum026 (mem153 Elkies28.K28Q033.datum026 hm1) ⟨30643, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum027 (mem153 Elkies28.K28Q033.datum027 hm2) ⟨30644, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138748

namespace Row138749
local instance : Fact (Nat.Prime 358973) := ⟨Elkies28.K28Q033.datum029.prime⟩
noncomputable def split : SplitData 358973 where
  t0 := Elkies28.K28Q033.datum029.translatedRoot
  t1 := Elkies28.K28Q033.datum030.translatedRoot
  t2 := Elkies28.K28Q033.datum031.translatedRoot
  exponent := Elkies28.K28Q033.datum029.exponent
  root0 := Elkies28.K28Q033.datum029.root
  root1 := Elkies28.K28Q033.datum030.root
  root2 := Elkies28.K28Q033.datum031.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138749)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30646, by decide⟩ ⟨30647, by decide⟩ ⟨30648, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138749) = [(30646, 2), (30647, 2), (30648, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum029 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum030 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum031 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q033.datum029 (mem153 Elkies28.K28Q033.datum029 hm0) ⟨30646, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum030 (mem153 Elkies28.K28Q033.datum030 hm1) ⟨30647, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum031 (mem153 Elkies28.K28Q033.datum031 hm2) ⟨30648, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138749

namespace Row138750
local instance : Fact (Nat.Prime 359209) := ⟨Elkies28.K28Q033.datum042.prime⟩
noncomputable def split : SplitData 359209 where
  t0 := Elkies28.K28Q033.datum042.translatedRoot
  t1 := Elkies28.K28Q033.datum043.translatedRoot
  t2 := Elkies28.K28Q033.datum044.translatedRoot
  exponent := Elkies28.K28Q033.datum042.exponent
  root0 := Elkies28.K28Q033.datum042.root
  root1 := Elkies28.K28Q033.datum043.root
  root2 := Elkies28.K28Q033.datum044.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138750)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30659, by decide⟩ ⟨30660, by decide⟩ ⟨30661, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138750) = [(30659, 2), (30660, 2), (30661, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum042 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum043 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum044 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q033.datum042 (mem153 Elkies28.K28Q033.datum042 hm0) ⟨30659, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum043 (mem153 Elkies28.K28Q033.datum043 hm1) ⟨30660, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum044 (mem153 Elkies28.K28Q033.datum044 hm2) ⟨30661, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138750

namespace Row138751
local instance : Fact (Nat.Prime 359279) := ⟨Elkies28.K28Q033.datum048.prime⟩
noncomputable def split : SplitData 359279 where
  t0 := Elkies28.K28Q033.datum048.translatedRoot
  t1 := Elkies28.K28Q033.datum049.translatedRoot
  t2 := Elkies28.K28Q033.datum050.translatedRoot
  exponent := Elkies28.K28Q033.datum048.exponent
  root0 := Elkies28.K28Q033.datum048.root
  root1 := Elkies28.K28Q033.datum049.root
  root2 := Elkies28.K28Q033.datum050.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138751)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30665, by decide⟩ ⟨30666, by decide⟩ ⟨30667, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138751) = [(30665, 2), (30666, 2), (30667, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum048 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum049 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum050 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q033.datum048 (mem153 Elkies28.K28Q033.datum048 hm0) ⟨30665, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum049 (mem153 Elkies28.K28Q033.datum049 hm1) ⟨30666, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum050 (mem153 Elkies28.K28Q033.datum050 hm2) ⟨30667, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138751

namespace Row138752
local instance : Fact (Nat.Prime 359323) := ⟨Elkies28.K28Q033.datum054.prime⟩
noncomputable def split : SplitData 359323 where
  t0 := Elkies28.K28Q033.datum054.translatedRoot
  t1 := Elkies28.K28Q033.datum055.translatedRoot
  t2 := Elkies28.K28Q033.datum056.translatedRoot
  exponent := Elkies28.K28Q033.datum054.exponent
  root0 := Elkies28.K28Q033.datum054.root
  root1 := Elkies28.K28Q033.datum055.root
  root2 := Elkies28.K28Q033.datum056.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138752)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30671, by decide⟩ ⟨30672, by decide⟩ ⟨30673, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138752) = [(30671, 2), (30672, 2), (30673, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum054 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum055 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum056 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q033.datum054 (mem153 Elkies28.K28Q033.datum054 hm0) ⟨30671, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum055 (mem153 Elkies28.K28Q033.datum055 hm1) ⟨30672, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum056 (mem153 Elkies28.K28Q033.datum056 hm2) ⟨30673, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138752

namespace Row138753
local instance : Fact (Nat.Prime 359389) := ⟨Elkies28.K28Q033.datum059.prime⟩
noncomputable def split : SplitData 359389 where
  t0 := Elkies28.K28Q033.datum059.translatedRoot
  t1 := Elkies28.K28Q033.datum060.translatedRoot
  t2 := Elkies28.K28Q033.datum061.translatedRoot
  exponent := Elkies28.K28Q033.datum059.exponent
  root0 := Elkies28.K28Q033.datum059.root
  root1 := Elkies28.K28Q033.datum060.root
  root2 := Elkies28.K28Q033.datum061.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138753)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30676, by decide⟩ ⟨30677, by decide⟩ ⟨30678, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138753) = [(30676, 2), (30677, 2), (30678, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum059 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum060 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum061 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q033.datum059 (mem153 Elkies28.K28Q033.datum059 hm0) ⟨30676, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum060 (mem153 Elkies28.K28Q033.datum060 hm1) ⟨30677, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum061 (mem153 Elkies28.K28Q033.datum061 hm2) ⟨30678, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138753

namespace Row138754
local instance : Fact (Nat.Prime 359417) := ⟨Elkies28.K28Q033.datum063.prime⟩
noncomputable def split : SplitData 359417 where
  t0 := Elkies28.K28Q033.datum063.translatedRoot
  t1 := Elkies28.K28Q033.datum064.translatedRoot
  t2 := Elkies28.K28Q033.datum065.translatedRoot
  exponent := Elkies28.K28Q033.datum063.exponent
  root0 := Elkies28.K28Q033.datum063.root
  root1 := Elkies28.K28Q033.datum064.root
  root2 := Elkies28.K28Q033.datum065.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138754)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30680, by decide⟩ ⟨30681, by decide⟩ ⟨30682, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138754) = [(30680, 2), (30681, 2), (30682, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum063 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum064 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum065 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q033.datum063 (mem153 Elkies28.K28Q033.datum063 hm0) ⟨30680, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum064 (mem153 Elkies28.K28Q033.datum064 hm1) ⟨30681, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum065 (mem153 Elkies28.K28Q033.datum065 hm2) ⟨30682, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138754

namespace Row138755
local instance : Fact (Nat.Prime 359563) := ⟨Elkies28.K28Q033.datum073.prime⟩
noncomputable def split : SplitData 359563 where
  t0 := Elkies28.K28Q033.datum073.translatedRoot
  t1 := Elkies28.K28Q033.datum074.translatedRoot
  t2 := Elkies28.K28Q033.datum075.translatedRoot
  exponent := Elkies28.K28Q033.datum073.exponent
  root0 := Elkies28.K28Q033.datum073.root
  root1 := Elkies28.K28Q033.datum074.root
  root2 := Elkies28.K28Q033.datum075.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138755)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30690, by decide⟩ ⟨30691, by decide⟩ ⟨30692, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138755) = [(30690, 2), (30691, 2), (30692, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum073 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum074 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum075 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q033.datum073 (mem153 Elkies28.K28Q033.datum073 hm0) ⟨30690, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum074 (mem153 Elkies28.K28Q033.datum074 hm1) ⟨30691, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum075 (mem153 Elkies28.K28Q033.datum075 hm2) ⟨30692, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138755

namespace Row138756
local instance : Fact (Nat.Prime 359747) := ⟨Elkies28.K28Q033.datum082.prime⟩
noncomputable def split : SplitData 359747 where
  t0 := Elkies28.K28Q033.datum082.translatedRoot
  t1 := Elkies28.K28Q033.datum083.translatedRoot
  t2 := Elkies28.K28Q033.datum084.translatedRoot
  exponent := Elkies28.K28Q033.datum082.exponent
  root0 := Elkies28.K28Q033.datum082.root
  root1 := Elkies28.K28Q033.datum083.root
  root2 := Elkies28.K28Q033.datum084.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138756)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30699, by decide⟩ ⟨30700, by decide⟩ ⟨30701, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138756) = [(30699, 2), (30700, 2), (30701, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum082 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum083 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum084 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q033.datum082 (mem153 Elkies28.K28Q033.datum082 hm0) ⟨30699, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum083 (mem153 Elkies28.K28Q033.datum083 hm1) ⟨30700, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum084 (mem153 Elkies28.K28Q033.datum084 hm2) ⟨30701, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138756

namespace Row138757
local instance : Fact (Nat.Prime 359753) := ⟨Elkies28.K28Q033.datum085.prime⟩
noncomputable def split : SplitData 359753 where
  t0 := Elkies28.K28Q033.datum085.translatedRoot
  t1 := Elkies28.K28Q033.datum086.translatedRoot
  t2 := Elkies28.K28Q033.datum087.translatedRoot
  exponent := Elkies28.K28Q033.datum085.exponent
  root0 := Elkies28.K28Q033.datum085.root
  root1 := Elkies28.K28Q033.datum086.root
  root2 := Elkies28.K28Q033.datum087.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138757)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30702, by decide⟩ ⟨30703, by decide⟩ ⟨30704, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138757) = [(30702, 2), (30703, 2), (30704, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum085 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum086 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum087 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q033.datum085 (mem153 Elkies28.K28Q033.datum085 hm0) ⟨30702, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum086 (mem153 Elkies28.K28Q033.datum086 hm1) ⟨30703, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum087 (mem153 Elkies28.K28Q033.datum087 hm2) ⟨30704, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138757

namespace Row138758
local instance : Fact (Nat.Prime 359761) := ⟨Elkies28.K28Q033.datum088.prime⟩
noncomputable def split : SplitData 359761 where
  t0 := Elkies28.K28Q033.datum088.translatedRoot
  t1 := Elkies28.K28Q033.datum089.translatedRoot
  t2 := Elkies28.K28Q033.datum090.translatedRoot
  exponent := Elkies28.K28Q033.datum088.exponent
  root0 := Elkies28.K28Q033.datum088.root
  root1 := Elkies28.K28Q033.datum089.root
  root2 := Elkies28.K28Q033.datum090.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138758)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30705, by decide⟩ ⟨30706, by decide⟩ ⟨30707, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138758) = [(30705, 2), (30706, 2), (30707, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum088 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum089 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum090 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q033.datum088 (mem153 Elkies28.K28Q033.datum088 hm0) ⟨30705, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum089 (mem153 Elkies28.K28Q033.datum089 hm1) ⟨30706, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum090 (mem153 Elkies28.K28Q033.datum090 hm2) ⟨30707, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138758

namespace Row138759
local instance : Fact (Nat.Prime 359783) := ⟨Elkies28.K28Q033.datum091.prime⟩
noncomputable def split : SplitData 359783 where
  t0 := Elkies28.K28Q033.datum091.translatedRoot
  t1 := Elkies28.K28Q033.datum092.translatedRoot
  t2 := Elkies28.K28Q033.datum093.translatedRoot
  exponent := Elkies28.K28Q033.datum091.exponent
  root0 := Elkies28.K28Q033.datum091.root
  root1 := Elkies28.K28Q033.datum092.root
  root2 := Elkies28.K28Q033.datum093.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138759)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30708, by decide⟩ ⟨30709, by decide⟩ ⟨30710, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138759) = [(30708, 2), (30709, 2), (30710, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum091 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum092 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum093 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q033.datum091 (mem153 Elkies28.K28Q033.datum091 hm0) ⟨30708, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum092 (mem153 Elkies28.K28Q033.datum092 hm1) ⟨30709, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum093 (mem153 Elkies28.K28Q033.datum093 hm2) ⟨30710, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138759

namespace Row138760
local instance : Fact (Nat.Prime 359929) := ⟨Elkies28.K28Q033.datum099.prime⟩
noncomputable def split : SplitData 359929 where
  t0 := Elkies28.K28Q033.datum099.translatedRoot
  t1 := Elkies28.K28Q033.datum100.translatedRoot
  t2 := Elkies28.K28Q033.datum101.translatedRoot
  exponent := Elkies28.K28Q033.datum099.exponent
  root0 := Elkies28.K28Q033.datum099.root
  root1 := Elkies28.K28Q033.datum100.root
  root2 := Elkies28.K28Q033.datum101.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138760)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30716, by decide⟩ ⟨30717, by decide⟩ ⟨30718, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138760) = [(30716, 2), (30717, 2), (30718, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum099 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum100 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum101 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q033.datum099 (mem153 Elkies28.K28Q033.datum099 hm0) ⟨30716, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum100 (mem153 Elkies28.K28Q033.datum100 hm1) ⟨30717, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum101 (mem153 Elkies28.K28Q033.datum101 hm2) ⟨30718, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138760

namespace Row138761
local instance : Fact (Nat.Prime 359981) := ⟨Elkies28.K28Q033.datum102.prime⟩
noncomputable def split : SplitData 359981 where
  t0 := Elkies28.K28Q033.datum102.translatedRoot
  t1 := Elkies28.K28Q033.datum103.translatedRoot
  t2 := Elkies28.K28Q033.datum104.translatedRoot
  exponent := Elkies28.K28Q033.datum102.exponent
  root0 := Elkies28.K28Q033.datum102.root
  root1 := Elkies28.K28Q033.datum103.root
  root2 := Elkies28.K28Q033.datum104.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138761)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30719, by decide⟩ ⟨30720, by decide⟩ ⟨30721, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138761) = [(30719, 2), (30720, 2), (30721, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum102 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum103 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum104 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q033.datum102 (mem153 Elkies28.K28Q033.datum102 hm0) ⟨30719, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum103 (mem153 Elkies28.K28Q033.datum103 hm1) ⟨30720, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum104 (mem153 Elkies28.K28Q033.datum104 hm2) ⟨30721, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138761

namespace Row138762
local instance : Fact (Nat.Prime 360037) := ⟨Elkies28.K28Q033.datum107.prime⟩
noncomputable def split : SplitData 360037 where
  t0 := Elkies28.K28Q033.datum107.translatedRoot
  t1 := Elkies28.K28Q033.datum108.translatedRoot
  t2 := Elkies28.K28Q033.datum109.translatedRoot
  exponent := Elkies28.K28Q033.datum107.exponent
  root0 := Elkies28.K28Q033.datum107.root
  root1 := Elkies28.K28Q033.datum108.root
  root2 := Elkies28.K28Q033.datum109.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138762)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30724, by decide⟩ ⟨30725, by decide⟩ ⟨30726, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138762) = [(30724, 2), (30725, 2), (30726, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum107 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum108 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum109 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q033.datum107 (mem153 Elkies28.K28Q033.datum107 hm0) ⟨30724, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum108 (mem153 Elkies28.K28Q033.datum108 hm1) ⟨30725, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum109 (mem153 Elkies28.K28Q033.datum109 hm2) ⟨30726, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138762

namespace Row138763
local instance : Fact (Nat.Prime 360089) := ⟨Elkies28.K28Q033.datum112.prime⟩
noncomputable def split : SplitData 360089 where
  t0 := Elkies28.K28Q033.datum112.translatedRoot
  t1 := Elkies28.K28Q033.datum113.translatedRoot
  t2 := Elkies28.K28Q033.datum114.translatedRoot
  exponent := Elkies28.K28Q033.datum112.exponent
  root0 := Elkies28.K28Q033.datum112.root
  root1 := Elkies28.K28Q033.datum113.root
  root2 := Elkies28.K28Q033.datum114.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138763)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30729, by decide⟩ ⟨30730, by decide⟩ ⟨30731, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138763) = [(30729, 2), (30730, 2), (30731, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum112 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum113 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum114 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q033.datum112 (mem153 Elkies28.K28Q033.datum112 hm0) ⟨30729, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum113 (mem153 Elkies28.K28Q033.datum113 hm1) ⟨30730, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum114 (mem153 Elkies28.K28Q033.datum114 hm2) ⟨30731, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138763

namespace Row138764
local instance : Fact (Nat.Prime 360091) := ⟨Elkies28.K28Q033.datum115.prime⟩
noncomputable def split : SplitData 360091 where
  t0 := Elkies28.K28Q033.datum115.translatedRoot
  t1 := Elkies28.K28Q033.datum116.translatedRoot
  t2 := Elkies28.K28Q033.datum117.translatedRoot
  exponent := Elkies28.K28Q033.datum115.exponent
  root0 := Elkies28.K28Q033.datum115.root
  root1 := Elkies28.K28Q033.datum116.root
  root2 := Elkies28.K28Q033.datum117.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138764)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30732, by decide⟩ ⟨30733, by decide⟩ ⟨30734, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138764) = [(30732, 2), (30733, 2), (30734, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum115 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum116 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum117 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q033.datum115 (mem153 Elkies28.K28Q033.datum115 hm0) ⟨30732, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum116 (mem153 Elkies28.K28Q033.datum116 hm1) ⟨30733, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum117 (mem153 Elkies28.K28Q033.datum117 hm2) ⟨30734, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138764

namespace Row138765
local instance : Fact (Nat.Prime 360169) := ⟨Elkies28.K28Q033.datum120.prime⟩
noncomputable def split : SplitData 360169 where
  t0 := Elkies28.K28Q033.datum120.translatedRoot
  t1 := Elkies28.K28Q033.datum121.translatedRoot
  t2 := Elkies28.K28Q033.datum122.translatedRoot
  exponent := Elkies28.K28Q033.datum120.exponent
  root0 := Elkies28.K28Q033.datum120.root
  root1 := Elkies28.K28Q033.datum121.root
  root2 := Elkies28.K28Q033.datum122.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138765)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30737, by decide⟩ ⟨30738, by decide⟩ ⟨30739, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138765) = [(30737, 2), (30738, 2), (30739, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum120 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum121 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum122 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q033.datum120 (mem153 Elkies28.K28Q033.datum120 hm0) ⟨30737, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum121 (mem153 Elkies28.K28Q033.datum121 hm1) ⟨30738, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum122 (mem153 Elkies28.K28Q033.datum122 hm2) ⟨30739, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138765

namespace Row138766
local instance : Fact (Nat.Prime 360287) := ⟨Elkies28.K28Q033.datum127.prime⟩
noncomputable def split : SplitData 360287 where
  t0 := Elkies28.K28Q033.datum127.translatedRoot
  t1 := Elkies28.K28Q033.datum128.translatedRoot
  t2 := Elkies28.K28Q033.datum129.translatedRoot
  exponent := Elkies28.K28Q033.datum127.exponent
  root0 := Elkies28.K28Q033.datum127.root
  root1 := Elkies28.K28Q033.datum128.root
  root2 := Elkies28.K28Q033.datum129.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138766)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30744, by decide⟩ ⟨30745, by decide⟩ ⟨30746, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138766) = [(30744, 2), (30745, 2), (30746, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum127 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum128 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum129 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q033.datum127 (mem153 Elkies28.K28Q033.datum127 hm0) ⟨30744, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum128 (mem153 Elkies28.K28Q033.datum128 hm1) ⟨30745, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum129 (mem153 Elkies28.K28Q033.datum129 hm2) ⟨30746, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138766

namespace Row138767
local instance : Fact (Nat.Prime 360497) := ⟨Elkies28.K28Q033.datum137.prime⟩
noncomputable def split : SplitData 360497 where
  t0 := Elkies28.K28Q033.datum137.translatedRoot
  t1 := Elkies28.K28Q033.datum138.translatedRoot
  t2 := Elkies28.K28Q033.datum139.translatedRoot
  exponent := Elkies28.K28Q033.datum137.exponent
  root0 := Elkies28.K28Q033.datum137.root
  root1 := Elkies28.K28Q033.datum138.root
  root2 := Elkies28.K28Q033.datum139.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138767)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30754, by decide⟩ ⟨30755, by decide⟩ ⟨30756, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138767) = [(30754, 2), (30755, 2), (30756, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum137 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum138 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum139 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q033.datum137 (mem153 Elkies28.K28Q033.datum137 hm0) ⟨30754, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum138 (mem153 Elkies28.K28Q033.datum138 hm1) ⟨30755, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum139 (mem153 Elkies28.K28Q033.datum139 hm2) ⟨30756, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138767

namespace Row138768
local instance : Fact (Nat.Prime 360511) := ⟨Elkies28.K28Q033.datum141.prime⟩
noncomputable def split : SplitData 360511 where
  t0 := Elkies28.K28Q033.datum141.translatedRoot
  t1 := Elkies28.K28Q033.datum142.translatedRoot
  t2 := Elkies28.K28Q033.datum143.translatedRoot
  exponent := Elkies28.K28Q033.datum141.exponent
  root0 := Elkies28.K28Q033.datum141.root
  root1 := Elkies28.K28Q033.datum142.root
  root2 := Elkies28.K28Q033.datum143.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138768)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30758, by decide⟩ ⟨30759, by decide⟩ ⟨30760, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138768) = [(30758, 2), (30759, 2), (30760, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum141 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum142 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum143 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q033.datum141 (mem153 Elkies28.K28Q033.datum141 hm0) ⟨30758, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum142 (mem153 Elkies28.K28Q033.datum142 hm1) ⟨30759, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum143 (mem153 Elkies28.K28Q033.datum143 hm2) ⟨30760, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138768

namespace Row138769
local instance : Fact (Nat.Prime 360749) := ⟨Elkies28.K28Q033.datum149.prime⟩
noncomputable def split : SplitData 360749 where
  t0 := Elkies28.K28Q033.datum149.translatedRoot
  t1 := Elkies28.K28Q033.datum150.translatedRoot
  t2 := Elkies28.K28Q033.datum151.translatedRoot
  exponent := Elkies28.K28Q033.datum149.exponent
  root0 := Elkies28.K28Q033.datum149.root
  root1 := Elkies28.K28Q033.datum150.root
  root2 := Elkies28.K28Q033.datum151.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138769)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30766, by decide⟩ ⟨30767, by decide⟩ ⟨30768, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138769) = [(30766, 2), (30767, 2), (30768, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum149 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum150 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum151 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q033.datum149 (mem153 Elkies28.K28Q033.datum149 hm0) ⟨30766, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum150 (mem153 Elkies28.K28Q033.datum150 hm1) ⟨30767, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum151 (mem153 Elkies28.K28Q033.datum151 hm2) ⟨30768, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138769

namespace Row138770
local instance : Fact (Nat.Prime 360769) := ⟨Elkies28.K28Q033.datum152.prime⟩
noncomputable def split : SplitData 360769 where
  t0 := Elkies28.K28Q033.datum152.translatedRoot
  t1 := Elkies28.K28Q033.datum153.translatedRoot
  t2 := Elkies28.K28Q033.datum154.translatedRoot
  exponent := Elkies28.K28Q033.datum152.exponent
  root0 := Elkies28.K28Q033.datum152.root
  root1 := Elkies28.K28Q033.datum153.root
  root2 := Elkies28.K28Q033.datum154.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138770)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30769, by decide⟩ ⟨30770, by decide⟩ ⟨30771, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138770) = [(30769, 2), (30770, 2), (30771, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum152 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum153 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum154 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q033.datum152 (mem153 Elkies28.K28Q033.datum152 hm0) ⟨30769, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum153 (mem153 Elkies28.K28Q033.datum153 hm1) ⟨30770, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum154 (mem153 Elkies28.K28Q033.datum154 hm2) ⟨30771, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138770

namespace Row138771
local instance : Fact (Nat.Prime 360869) := ⟨Elkies28.K28Q033.datum160.prime⟩
noncomputable def split : SplitData 360869 where
  t0 := Elkies28.K28Q033.datum160.translatedRoot
  t1 := Elkies28.K28Q033.datum161.translatedRoot
  t2 := Elkies28.K28Q033.datum162.translatedRoot
  exponent := Elkies28.K28Q033.datum160.exponent
  root0 := Elkies28.K28Q033.datum160.root
  root1 := Elkies28.K28Q033.datum161.root
  root2 := Elkies28.K28Q033.datum162.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138771)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30777, by decide⟩ ⟨30778, by decide⟩ ⟨30779, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138771) = [(30777, 2), (30778, 2), (30779, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum160 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum161 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum162 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q033.datum160 (mem153 Elkies28.K28Q033.datum160 hm0) ⟨30777, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum161 (mem153 Elkies28.K28Q033.datum161 hm1) ⟨30778, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum162 (mem153 Elkies28.K28Q033.datum162 hm2) ⟨30779, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138771

namespace Row138772
local instance : Fact (Nat.Prime 360973) := ⟨Elkies28.K28Q033.datum167.prime⟩
noncomputable def split : SplitData 360973 where
  t0 := Elkies28.K28Q033.datum167.translatedRoot
  t1 := Elkies28.K28Q033.datum168.translatedRoot
  t2 := Elkies28.K28Q033.datum169.translatedRoot
  exponent := Elkies28.K28Q033.datum167.exponent
  root0 := Elkies28.K28Q033.datum167.root
  root1 := Elkies28.K28Q033.datum168.root
  root2 := Elkies28.K28Q033.datum169.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138772)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30784, by decide⟩ ⟨30785, by decide⟩ ⟨30786, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138772) = [(30784, 2), (30785, 2), (30786, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum167 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum168 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum169 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q033.datum167 (mem153 Elkies28.K28Q033.datum167 hm0) ⟨30784, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum168 (mem153 Elkies28.K28Q033.datum168 hm1) ⟨30785, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum169 (mem153 Elkies28.K28Q033.datum169 hm2) ⟨30786, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138772

namespace Row138773
local instance : Fact (Nat.Prime 361001) := ⟨Elkies28.K28Q033.datum173.prime⟩
noncomputable def split : SplitData 361001 where
  t0 := Elkies28.K28Q033.datum173.translatedRoot
  t1 := Elkies28.K28Q033.datum174.translatedRoot
  t2 := Elkies28.K28Q033.datum175.translatedRoot
  exponent := Elkies28.K28Q033.datum173.exponent
  root0 := Elkies28.K28Q033.datum173.root
  root1 := Elkies28.K28Q033.datum174.root
  root2 := Elkies28.K28Q033.datum175.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138773)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30790, by decide⟩ ⟨30791, by decide⟩ ⟨30792, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138773) = [(30790, 2), (30791, 2), (30792, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum173 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum174 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum175 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q033.datum173 (mem153 Elkies28.K28Q033.datum173 hm0) ⟨30790, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum174 (mem153 Elkies28.K28Q033.datum174 hm1) ⟨30791, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum175 (mem153 Elkies28.K28Q033.datum175 hm2) ⟨30792, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138773

namespace Row138774
local instance : Fact (Nat.Prime 361033) := ⟨Elkies28.K28Q033.datum177.prime⟩
noncomputable def split : SplitData 361033 where
  t0 := Elkies28.K28Q033.datum177.translatedRoot
  t1 := Elkies28.K28Q033.datum178.translatedRoot
  t2 := Elkies28.K28Q033.datum179.translatedRoot
  exponent := Elkies28.K28Q033.datum177.exponent
  root0 := Elkies28.K28Q033.datum177.root
  root1 := Elkies28.K28Q033.datum178.root
  root2 := Elkies28.K28Q033.datum179.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138774)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30794, by decide⟩ ⟨30795, by decide⟩ ⟨30796, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138774) = [(30794, 2), (30795, 2), (30796, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum177 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum178 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum179 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q033.datum177 (mem153 Elkies28.K28Q033.datum177 hm0) ⟨30794, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum178 (mem153 Elkies28.K28Q033.datum178 hm1) ⟨30795, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum179 (mem153 Elkies28.K28Q033.datum179 hm2) ⟨30796, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138774

namespace Row138775
local instance : Fact (Nat.Prime 361111) := ⟨Elkies28.K28Q033.datum181.prime⟩
noncomputable def split : SplitData 361111 where
  t0 := Elkies28.K28Q033.datum181.translatedRoot
  t1 := Elkies28.K28Q033.datum182.translatedRoot
  t2 := Elkies28.K28Q033.datum183.translatedRoot
  exponent := Elkies28.K28Q033.datum181.exponent
  root0 := Elkies28.K28Q033.datum181.root
  root1 := Elkies28.K28Q033.datum182.root
  root2 := Elkies28.K28Q033.datum183.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138775)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30798, by decide⟩ ⟨30799, by decide⟩ ⟨30800, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138775) = [(30798, 2), (30799, 2), (30800, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum181 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum182 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum183 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q033.datum181 (mem153 Elkies28.K28Q033.datum181 hm0) ⟨30798, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum182 (mem153 Elkies28.K28Q033.datum182 hm1) ⟨30799, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum183 (mem154 Elkies28.K28Q033.datum183 hm2) ⟨30800, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138775

namespace Row138776
local instance : Fact (Nat.Prime 361223) := ⟨Elkies28.K28Q033.datum189.prime⟩
noncomputable def split : SplitData 361223 where
  t0 := Elkies28.K28Q033.datum189.translatedRoot
  t1 := Elkies28.K28Q033.datum190.translatedRoot
  t2 := Elkies28.K28Q033.datum191.translatedRoot
  exponent := Elkies28.K28Q033.datum189.exponent
  root0 := Elkies28.K28Q033.datum189.root
  root1 := Elkies28.K28Q033.datum190.root
  root2 := Elkies28.K28Q033.datum191.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138776)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30806, by decide⟩ ⟨30807, by decide⟩ ⟨30808, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138776) = [(30806, 2), (30807, 2), (30808, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum189 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum190 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum191 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q033.datum189 (mem154 Elkies28.K28Q033.datum189 hm0) ⟨30806, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum190 (mem154 Elkies28.K28Q033.datum190 hm1) ⟨30807, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum191 (mem154 Elkies28.K28Q033.datum191 hm2) ⟨30808, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138776

namespace Row138777
local instance : Fact (Nat.Prime 361241) := ⟨Elkies28.K28Q033.datum193.prime⟩
noncomputable def split : SplitData 361241 where
  t0 := Elkies28.K28Q033.datum193.translatedRoot
  t1 := Elkies28.K28Q033.datum194.translatedRoot
  t2 := Elkies28.K28Q033.datum195.translatedRoot
  exponent := Elkies28.K28Q033.datum193.exponent
  root0 := Elkies28.K28Q033.datum193.root
  root1 := Elkies28.K28Q033.datum194.root
  root2 := Elkies28.K28Q033.datum195.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138777)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30810, by decide⟩ ⟨30811, by decide⟩ ⟨30812, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138777) = [(30810, 2), (30811, 2), (30812, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum193 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum194 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum195 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q033.datum193 (mem154 Elkies28.K28Q033.datum193 hm0) ⟨30810, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum194 (mem154 Elkies28.K28Q033.datum194 hm1) ⟨30811, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum195 (mem154 Elkies28.K28Q033.datum195 hm2) ⟨30812, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138777

namespace Row138778
local instance : Fact (Nat.Prime 361271) := ⟨Elkies28.K28Q033.datum196.prime⟩
noncomputable def split : SplitData 361271 where
  t0 := Elkies28.K28Q033.datum196.translatedRoot
  t1 := Elkies28.K28Q033.datum197.translatedRoot
  t2 := Elkies28.K28Q033.datum198.translatedRoot
  exponent := Elkies28.K28Q033.datum196.exponent
  root0 := Elkies28.K28Q033.datum196.root
  root1 := Elkies28.K28Q033.datum197.root
  root2 := Elkies28.K28Q033.datum198.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138778)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30813, by decide⟩ ⟨30814, by decide⟩ ⟨30815, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138778) = [(30813, 2), (30814, 2), (30815, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum196 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum197 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum198 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q033.datum196 (mem154 Elkies28.K28Q033.datum196 hm0) ⟨30813, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum197 (mem154 Elkies28.K28Q033.datum197 hm1) ⟨30814, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum198 (mem154 Elkies28.K28Q033.datum198 hm2) ⟨30815, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138778

namespace Row138779
local instance : Fact (Nat.Prime 361321) := ⟨Elkies28.K28Q033.datum200.prime⟩
noncomputable def split : SplitData 361321 where
  t0 := Elkies28.K28Q033.datum200.translatedRoot
  t1 := Elkies28.K28Q033.datum201.translatedRoot
  t2 := Elkies28.K28Q033.datum202.translatedRoot
  exponent := Elkies28.K28Q033.datum200.exponent
  root0 := Elkies28.K28Q033.datum200.root
  root1 := Elkies28.K28Q033.datum201.root
  root2 := Elkies28.K28Q033.datum202.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138779)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30817, by decide⟩ ⟨30818, by decide⟩ ⟨30819, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138779) = [(30817, 2), (30818, 2), (30819, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum200 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum201 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum202 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q033.datum200 (mem154 Elkies28.K28Q033.datum200 hm0) ⟨30817, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum201 (mem154 Elkies28.K28Q033.datum201 hm1) ⟨30818, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum202 (mem154 Elkies28.K28Q033.datum202 hm2) ⟨30819, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138779

namespace Row138780
local instance : Fact (Nat.Prime 361373) := ⟨Elkies28.K28Q033.datum207.prime⟩
noncomputable def split : SplitData 361373 where
  t0 := Elkies28.K28Q033.datum207.translatedRoot
  t1 := Elkies28.K28Q033.datum208.translatedRoot
  t2 := Elkies28.K28Q033.datum209.translatedRoot
  exponent := Elkies28.K28Q033.datum207.exponent
  root0 := Elkies28.K28Q033.datum207.root
  root1 := Elkies28.K28Q033.datum208.root
  root2 := Elkies28.K28Q033.datum209.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138780)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30824, by decide⟩ ⟨30825, by decide⟩ ⟨30826, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138780) = [(30824, 2), (30825, 2), (30826, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum207 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum208 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum209 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q033.datum207 (mem154 Elkies28.K28Q033.datum207 hm0) ⟨30824, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum208 (mem154 Elkies28.K28Q033.datum208 hm1) ⟨30825, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum209 (mem154 Elkies28.K28Q033.datum209 hm2) ⟨30826, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138780

namespace Row138781
local instance : Fact (Nat.Prime 361411) := ⟨Elkies28.K28Q033.datum210.prime⟩
noncomputable def split : SplitData 361411 where
  t0 := Elkies28.K28Q033.datum210.translatedRoot
  t1 := Elkies28.K28Q033.datum211.translatedRoot
  t2 := Elkies28.K28Q033.datum212.translatedRoot
  exponent := Elkies28.K28Q033.datum210.exponent
  root0 := Elkies28.K28Q033.datum210.root
  root1 := Elkies28.K28Q033.datum211.root
  root2 := Elkies28.K28Q033.datum212.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138781)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30827, by decide⟩ ⟨30828, by decide⟩ ⟨30829, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138781) = [(30827, 2), (30828, 2), (30829, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum210 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum211 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum212 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q033.datum210 (mem154 Elkies28.K28Q033.datum210 hm0) ⟨30827, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum211 (mem154 Elkies28.K28Q033.datum211 hm1) ⟨30828, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum212 (mem154 Elkies28.K28Q033.datum212 hm2) ⟨30829, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138781

namespace Row138782
local instance : Fact (Nat.Prime 361447) := ⟨Elkies28.K28Q033.datum216.prime⟩
noncomputable def split : SplitData 361447 where
  t0 := Elkies28.K28Q033.datum216.translatedRoot
  t1 := Elkies28.K28Q033.datum217.translatedRoot
  t2 := Elkies28.K28Q033.datum218.translatedRoot
  exponent := Elkies28.K28Q033.datum216.exponent
  root0 := Elkies28.K28Q033.datum216.root
  root1 := Elkies28.K28Q033.datum217.root
  root2 := Elkies28.K28Q033.datum218.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138782)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30833, by decide⟩ ⟨30834, by decide⟩ ⟨30835, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138782) = [(30833, 2), (30834, 2), (30835, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum216 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum217 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum218 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q033.datum216 (mem154 Elkies28.K28Q033.datum216 hm0) ⟨30833, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum217 (mem154 Elkies28.K28Q033.datum217 hm1) ⟨30834, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum218 (mem154 Elkies28.K28Q033.datum218 hm2) ⟨30835, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138782

namespace Row138783
local instance : Fact (Nat.Prime 361523) := ⟨Elkies28.K28Q033.datum223.prime⟩
noncomputable def split : SplitData 361523 where
  t0 := Elkies28.K28Q033.datum223.translatedRoot
  t1 := Elkies28.K28Q033.datum224.translatedRoot
  t2 := Elkies28.K28Q033.datum225.translatedRoot
  exponent := Elkies28.K28Q033.datum223.exponent
  root0 := Elkies28.K28Q033.datum223.root
  root1 := Elkies28.K28Q033.datum224.root
  root2 := Elkies28.K28Q033.datum225.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138783)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30840, by decide⟩ ⟨30841, by decide⟩ ⟨30842, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138783) = [(30840, 2), (30841, 2), (30842, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum223 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum224 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum225 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q033.datum223 (mem154 Elkies28.K28Q033.datum223 hm0) ⟨30840, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum224 (mem154 Elkies28.K28Q033.datum224 hm1) ⟨30841, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum225 (mem154 Elkies28.K28Q033.datum225 hm2) ⟨30842, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138783

namespace Row138784
local instance : Fact (Nat.Prime 361679) := ⟨Elkies28.K28Q033.datum232.prime⟩
noncomputable def split : SplitData 361679 where
  t0 := Elkies28.K28Q033.datum232.translatedRoot
  t1 := Elkies28.K28Q033.datum233.translatedRoot
  t2 := Elkies28.K28Q033.datum234.translatedRoot
  exponent := Elkies28.K28Q033.datum232.exponent
  root0 := Elkies28.K28Q033.datum232.root
  root1 := Elkies28.K28Q033.datum233.root
  root2 := Elkies28.K28Q033.datum234.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138784)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30849, by decide⟩ ⟨30850, by decide⟩ ⟨30851, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138784) = [(30849, 2), (30850, 2), (30851, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum232 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum233 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum234 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q033.datum232 (mem154 Elkies28.K28Q033.datum232 hm0) ⟨30849, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum233 (mem154 Elkies28.K28Q033.datum233 hm1) ⟨30850, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum234 (mem154 Elkies28.K28Q033.datum234 hm2) ⟨30851, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138784

namespace Row138785
local instance : Fact (Nat.Prime 361793) := ⟨Elkies28.K28Q033.datum240.prime⟩
noncomputable def split : SplitData 361793 where
  t0 := Elkies28.K28Q033.datum240.translatedRoot
  t1 := Elkies28.K28Q033.datum241.translatedRoot
  t2 := Elkies28.K28Q033.datum242.translatedRoot
  exponent := Elkies28.K28Q033.datum240.exponent
  root0 := Elkies28.K28Q033.datum240.root
  root1 := Elkies28.K28Q033.datum241.root
  root2 := Elkies28.K28Q033.datum242.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138785)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30857, by decide⟩ ⟨30858, by decide⟩ ⟨30859, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138785) = [(30857, 2), (30858, 2), (30859, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum240 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum241 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum242 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q033.datum240 (mem154 Elkies28.K28Q033.datum240 hm0) ⟨30857, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum241 (mem154 Elkies28.K28Q033.datum241 hm1) ⟨30858, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum242 (mem154 Elkies28.K28Q033.datum242 hm2) ⟨30859, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138785

namespace Row138786
local instance : Fact (Nat.Prime 361843) := ⟨Elkies28.K28Q033.datum244.prime⟩
noncomputable def split : SplitData 361843 where
  t0 := Elkies28.K28Q033.datum244.translatedRoot
  t1 := Elkies28.K28Q033.datum245.translatedRoot
  t2 := Elkies28.K28Q033.datum246.translatedRoot
  exponent := Elkies28.K28Q033.datum244.exponent
  root0 := Elkies28.K28Q033.datum244.root
  root1 := Elkies28.K28Q033.datum245.root
  root2 := Elkies28.K28Q033.datum246.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138786)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30861, by decide⟩ ⟨30862, by decide⟩ ⟨30863, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138786) = [(30861, 2), (30862, 2), (30863, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum244 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum245 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum246 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q033.datum244 (mem154 Elkies28.K28Q033.datum244 hm0) ⟨30861, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum245 (mem154 Elkies28.K28Q033.datum245 hm1) ⟨30862, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum246 (mem154 Elkies28.K28Q033.datum246 hm2) ⟨30863, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138786

namespace Row138787
local instance : Fact (Nat.Prime 361901) := ⟨Elkies28.K28Q033.datum249.prime⟩
noncomputable def split : SplitData 361901 where
  t0 := Elkies28.K28Q033.datum249.translatedRoot
  t1 := Elkies28.K28Q033.datum250.translatedRoot
  t2 := Elkies28.K28Q033.datum251.translatedRoot
  exponent := Elkies28.K28Q033.datum249.exponent
  root0 := Elkies28.K28Q033.datum249.root
  root1 := Elkies28.K28Q033.datum250.root
  root2 := Elkies28.K28Q033.datum251.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138787)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30866, by decide⟩ ⟨30867, by decide⟩ ⟨30868, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138787) = [(30866, 2), (30867, 2), (30868, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum249 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum250 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum251 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q033.datum249 (mem154 Elkies28.K28Q033.datum249 hm0) ⟨30866, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum250 (mem154 Elkies28.K28Q033.datum250 hm1) ⟨30867, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum251 (mem154 Elkies28.K28Q033.datum251 hm2) ⟨30868, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138787

namespace Row138788
local instance : Fact (Nat.Prime 361927) := ⟨Elkies28.K28Q033.datum254.prime⟩
noncomputable def split : SplitData 361927 where
  t0 := Elkies28.K28Q033.datum254.translatedRoot
  t1 := Elkies28.K28Q033.datum255.translatedRoot
  t2 := Elkies28.K28Q033.datum256.translatedRoot
  exponent := Elkies28.K28Q033.datum254.exponent
  root0 := Elkies28.K28Q033.datum254.root
  root1 := Elkies28.K28Q033.datum255.root
  root2 := Elkies28.K28Q033.datum256.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138788)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30871, by decide⟩ ⟨30872, by decide⟩ ⟨30873, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138788) = [(30871, 2), (30872, 2), (30873, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum254 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum255 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum256 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q033.datum254 (mem154 Elkies28.K28Q033.datum254 hm0) ⟨30871, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum255 (mem154 Elkies28.K28Q033.datum255 hm1) ⟨30872, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum256 (mem154 Elkies28.K28Q033.datum256 hm2) ⟨30873, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138788

namespace Row138789
local instance : Fact (Nat.Prime 362099) := ⟨Elkies28.K28Q033.datum268.prime⟩
noncomputable def split : SplitData 362099 where
  t0 := Elkies28.K28Q033.datum268.translatedRoot
  t1 := Elkies28.K28Q033.datum269.translatedRoot
  t2 := Elkies28.K28Q033.datum270.translatedRoot
  exponent := Elkies28.K28Q033.datum268.exponent
  root0 := Elkies28.K28Q033.datum268.root
  root1 := Elkies28.K28Q033.datum269.root
  root2 := Elkies28.K28Q033.datum270.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138789)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30885, by decide⟩ ⟨30886, by decide⟩ ⟨30887, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138789) = [(30885, 2), (30886, 2), (30887, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum268 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum269 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum270 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q033.datum268 (mem154 Elkies28.K28Q033.datum268 hm0) ⟨30885, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum269 (mem154 Elkies28.K28Q033.datum269 hm1) ⟨30886, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum270 (mem154 Elkies28.K28Q033.datum270 hm2) ⟨30887, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138789

namespace Row138790
local instance : Fact (Nat.Prime 362137) := ⟨Elkies28.K28Q033.datum272.prime⟩
noncomputable def split : SplitData 362137 where
  t0 := Elkies28.K28Q033.datum272.translatedRoot
  t1 := Elkies28.K28Q033.datum273.translatedRoot
  t2 := Elkies28.K28Q033.datum274.translatedRoot
  exponent := Elkies28.K28Q033.datum272.exponent
  root0 := Elkies28.K28Q033.datum272.root
  root1 := Elkies28.K28Q033.datum273.root
  root2 := Elkies28.K28Q033.datum274.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138790)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30889, by decide⟩ ⟨30890, by decide⟩ ⟨30891, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138790) = [(30889, 2), (30890, 2), (30891, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum272 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum273 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum274 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q033.datum272 (mem154 Elkies28.K28Q033.datum272 hm0) ⟨30889, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum273 (mem154 Elkies28.K28Q033.datum273 hm1) ⟨30890, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum274 (mem154 Elkies28.K28Q033.datum274 hm2) ⟨30891, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138790

namespace Row138791
local instance : Fact (Nat.Prime 362177) := ⟨Elkies28.K28Q033.datum278.prime⟩
noncomputable def split : SplitData 362177 where
  t0 := Elkies28.K28Q033.datum278.translatedRoot
  t1 := Elkies28.K28Q033.datum279.translatedRoot
  t2 := Elkies28.K28Q033.datum280.translatedRoot
  exponent := Elkies28.K28Q033.datum278.exponent
  root0 := Elkies28.K28Q033.datum278.root
  root1 := Elkies28.K28Q033.datum279.root
  root2 := Elkies28.K28Q033.datum280.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138791)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30895, by decide⟩ ⟨30896, by decide⟩ ⟨30897, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138791) = [(30895, 2), (30896, 2), (30897, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum278 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum279 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum280 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q033.datum278 (mem154 Elkies28.K28Q033.datum278 hm0) ⟨30895, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum279 (mem154 Elkies28.K28Q033.datum279 hm1) ⟨30896, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum280 (mem154 Elkies28.K28Q033.datum280 hm2) ⟨30897, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138791

namespace Row138792
local instance : Fact (Nat.Prime 362213) := ⟨Elkies28.K28Q033.datum282.prime⟩
noncomputable def split : SplitData 362213 where
  t0 := Elkies28.K28Q033.datum282.translatedRoot
  t1 := Elkies28.K28Q033.datum283.translatedRoot
  t2 := Elkies28.K28Q033.datum284.translatedRoot
  exponent := Elkies28.K28Q033.datum282.exponent
  root0 := Elkies28.K28Q033.datum282.root
  root1 := Elkies28.K28Q033.datum283.root
  root2 := Elkies28.K28Q033.datum284.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138792)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30899, by decide⟩ ⟨30900, by decide⟩ ⟨30901, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138792) = [(30899, 2), (30900, 2), (30901, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum282 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum283 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum284 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q033.datum282 (mem154 Elkies28.K28Q033.datum282 hm0) ⟨30899, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum283 (mem154 Elkies28.K28Q033.datum283 hm1) ⟨30900, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum284 (mem154 Elkies28.K28Q033.datum284 hm2) ⟨30901, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138792

namespace Row138793
local instance : Fact (Nat.Prime 362281) := ⟨Elkies28.K28Q033.datum287.prime⟩
noncomputable def split : SplitData 362281 where
  t0 := Elkies28.K28Q033.datum287.translatedRoot
  t1 := Elkies28.K28Q033.datum288.translatedRoot
  t2 := Elkies28.K28Q033.datum289.translatedRoot
  exponent := Elkies28.K28Q033.datum287.exponent
  root0 := Elkies28.K28Q033.datum287.root
  root1 := Elkies28.K28Q033.datum288.root
  root2 := Elkies28.K28Q033.datum289.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138793)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30904, by decide⟩ ⟨30905, by decide⟩ ⟨30906, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138793) = [(30904, 2), (30905, 2), (30906, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum287 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum288 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum289 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q033.datum287 (mem154 Elkies28.K28Q033.datum287 hm0) ⟨30904, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum288 (mem154 Elkies28.K28Q033.datum288 hm1) ⟨30905, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum289 (mem154 Elkies28.K28Q033.datum289 hm2) ⟨30906, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138793

namespace Row138794
local instance : Fact (Nat.Prime 362293) := ⟨Elkies28.K28Q033.datum291.prime⟩
noncomputable def split : SplitData 362293 where
  t0 := Elkies28.K28Q033.datum291.translatedRoot
  t1 := Elkies28.K28Q033.datum292.translatedRoot
  t2 := Elkies28.K28Q033.datum293.translatedRoot
  exponent := Elkies28.K28Q033.datum291.exponent
  root0 := Elkies28.K28Q033.datum291.root
  root1 := Elkies28.K28Q033.datum292.root
  root2 := Elkies28.K28Q033.datum293.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138794)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30908, by decide⟩ ⟨30909, by decide⟩ ⟨30910, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138794) = [(30908, 2), (30909, 2), (30910, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum291 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum292 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum293 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q033.datum291 (mem154 Elkies28.K28Q033.datum291 hm0) ⟨30908, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum292 (mem154 Elkies28.K28Q033.datum292 hm1) ⟨30909, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum293 (mem154 Elkies28.K28Q033.datum293 hm2) ⟨30910, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138794

namespace Row138795
local instance : Fact (Nat.Prime 362381) := ⟨Elkies28.K28Q033.datum299.prime⟩
noncomputable def split : SplitData 362381 where
  t0 := Elkies28.K28Q033.datum299.translatedRoot
  t1 := Elkies28.K28Q033.datum300.translatedRoot
  t2 := Elkies28.K28Q033.datum301.translatedRoot
  exponent := Elkies28.K28Q033.datum299.exponent
  root0 := Elkies28.K28Q033.datum299.root
  root1 := Elkies28.K28Q033.datum300.root
  root2 := Elkies28.K28Q033.datum301.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138795)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30916, by decide⟩ ⟨30917, by decide⟩ ⟨30918, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138795) = [(30916, 2), (30917, 2), (30918, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum299 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum300 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum301 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q033.datum299 (mem154 Elkies28.K28Q033.datum299 hm0) ⟨30916, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum300 (mem154 Elkies28.K28Q033.datum300 hm1) ⟨30917, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum301 (mem154 Elkies28.K28Q033.datum301 hm2) ⟨30918, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138795

namespace Row138796
local instance : Fact (Nat.Prime 362521) := ⟨Elkies28.K28Q033.datum308.prime⟩
noncomputable def split : SplitData 362521 where
  t0 := Elkies28.K28Q033.datum308.translatedRoot
  t1 := Elkies28.K28Q033.datum309.translatedRoot
  t2 := Elkies28.K28Q033.datum310.translatedRoot
  exponent := Elkies28.K28Q033.datum308.exponent
  root0 := Elkies28.K28Q033.datum308.root
  root1 := Elkies28.K28Q033.datum309.root
  root2 := Elkies28.K28Q033.datum310.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138796)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30925, by decide⟩ ⟨30926, by decide⟩ ⟨30927, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138796) = [(30925, 2), (30926, 2), (30927, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum308 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum309 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum310 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q033.datum308 (mem154 Elkies28.K28Q033.datum308 hm0) ⟨30925, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum309 (mem154 Elkies28.K28Q033.datum309 hm1) ⟨30926, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum310 (mem154 Elkies28.K28Q033.datum310 hm2) ⟨30927, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138796

namespace Row138797
local instance : Fact (Nat.Prime 362693) := ⟨Elkies28.K28Q033.datum315.prime⟩
noncomputable def split : SplitData 362693 where
  t0 := Elkies28.K28Q033.datum315.translatedRoot
  t1 := Elkies28.K28Q033.datum316.translatedRoot
  t2 := Elkies28.K28Q033.datum317.translatedRoot
  exponent := Elkies28.K28Q033.datum315.exponent
  root0 := Elkies28.K28Q033.datum315.root
  root1 := Elkies28.K28Q033.datum316.root
  root2 := Elkies28.K28Q033.datum317.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138797)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30932, by decide⟩ ⟨30933, by decide⟩ ⟨30934, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138797) = [(30932, 2), (30933, 2), (30934, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum315 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum316 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum317 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q033.datum315 (mem154 Elkies28.K28Q033.datum315 hm0) ⟨30932, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum316 (mem154 Elkies28.K28Q033.datum316 hm1) ⟨30933, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum317 (mem154 Elkies28.K28Q033.datum317 hm2) ⟨30934, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138797

namespace Row138798
local instance : Fact (Nat.Prime 362863) := ⟨Elkies28.K28Q033.datum323.prime⟩
noncomputable def split : SplitData 362863 where
  t0 := Elkies28.K28Q033.datum323.translatedRoot
  t1 := Elkies28.K28Q033.datum324.translatedRoot
  t2 := Elkies28.K28Q033.datum325.translatedRoot
  exponent := Elkies28.K28Q033.datum323.exponent
  root0 := Elkies28.K28Q033.datum323.root
  root1 := Elkies28.K28Q033.datum324.root
  root2 := Elkies28.K28Q033.datum325.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138798)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30940, by decide⟩ ⟨30941, by decide⟩ ⟨30942, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138798) = [(30940, 2), (30941, 2), (30942, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum323 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum324 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum325 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q033.datum323 (mem154 Elkies28.K28Q033.datum323 hm0) ⟨30940, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum324 (mem154 Elkies28.K28Q033.datum324 hm1) ⟨30941, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum325 (mem154 Elkies28.K28Q033.datum325 hm2) ⟨30942, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138798

namespace Row138799
local instance : Fact (Nat.Prime 362927) := ⟨Elkies28.K28Q033.datum327.prime⟩
noncomputable def split : SplitData 362927 where
  t0 := Elkies28.K28Q033.datum327.translatedRoot
  t1 := Elkies28.K28Q033.datum328.translatedRoot
  t2 := Elkies28.K28Q033.datum329.translatedRoot
  exponent := Elkies28.K28Q033.datum327.exponent
  root0 := Elkies28.K28Q033.datum327.root
  root1 := Elkies28.K28Q033.datum328.root
  root2 := Elkies28.K28Q033.datum329.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138799)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30944, by decide⟩ ⟨30945, by decide⟩ ⟨30946, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138799) = [(30944, 2), (30945, 2), (30946, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum327 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum328 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum329 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q033.datum327 (mem154 Elkies28.K28Q033.datum327 hm0) ⟨30944, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum328 (mem154 Elkies28.K28Q033.datum328 hm1) ⟨30945, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum329 (mem154 Elkies28.K28Q033.datum329 hm2) ⟨30946, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138799

namespace Row138800
local instance : Fact (Nat.Prime 363017) := ⟨Elkies28.K28Q033.datum332.prime⟩
noncomputable def split : SplitData 363017 where
  t0 := Elkies28.K28Q033.datum332.translatedRoot
  t1 := Elkies28.K28Q033.datum333.translatedRoot
  t2 := Elkies28.K28Q033.datum334.translatedRoot
  exponent := Elkies28.K28Q033.datum332.exponent
  root0 := Elkies28.K28Q033.datum332.root
  root1 := Elkies28.K28Q033.datum333.root
  root2 := Elkies28.K28Q033.datum334.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138800)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30949, by decide⟩ ⟨30950, by decide⟩ ⟨30951, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138800) = [(30949, 2), (30950, 2), (30951, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum332 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum333 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum334 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q033.datum332 (mem154 Elkies28.K28Q033.datum332 hm0) ⟨30949, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum333 (mem154 Elkies28.K28Q033.datum333 hm1) ⟨30950, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum334 (mem154 Elkies28.K28Q033.datum334 hm2) ⟨30951, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138800

namespace Row138801
local instance : Fact (Nat.Prime 363061) := ⟨Elkies28.K28Q033.datum339.prime⟩
noncomputable def split : SplitData 363061 where
  t0 := Elkies28.K28Q033.datum339.translatedRoot
  t1 := Elkies28.K28Q033.datum340.translatedRoot
  t2 := Elkies28.K28Q033.datum341.translatedRoot
  exponent := Elkies28.K28Q033.datum339.exponent
  root0 := Elkies28.K28Q033.datum339.root
  root1 := Elkies28.K28Q033.datum340.root
  root2 := Elkies28.K28Q033.datum341.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138801)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30956, by decide⟩ ⟨30957, by decide⟩ ⟨30958, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138801) = [(30956, 2), (30957, 2), (30958, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum339 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum340 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum341 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q033.datum339 (mem154 Elkies28.K28Q033.datum339 hm0) ⟨30956, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum340 (mem154 Elkies28.K28Q033.datum340 hm1) ⟨30957, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum341 (mem154 Elkies28.K28Q033.datum341 hm2) ⟨30958, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138801

namespace Row138802
local instance : Fact (Nat.Prime 363161) := ⟨Elkies28.K28Q033.datum344.prime⟩
noncomputable def split : SplitData 363161 where
  t0 := Elkies28.K28Q033.datum344.translatedRoot
  t1 := Elkies28.K28Q033.datum345.translatedRoot
  t2 := Elkies28.K28Q033.datum346.translatedRoot
  exponent := Elkies28.K28Q033.datum344.exponent
  root0 := Elkies28.K28Q033.datum344.root
  root1 := Elkies28.K28Q033.datum345.root
  root2 := Elkies28.K28Q033.datum346.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138802)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30961, by decide⟩ ⟨30962, by decide⟩ ⟨30963, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138802) = [(30961, 2), (30962, 2), (30963, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum344 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum345 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum346 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q033.datum344 (mem154 Elkies28.K28Q033.datum344 hm0) ⟨30961, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum345 (mem154 Elkies28.K28Q033.datum345 hm1) ⟨30962, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum346 (mem154 Elkies28.K28Q033.datum346 hm2) ⟨30963, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138802

namespace Row138803
local instance : Fact (Nat.Prime 363179) := ⟨Elkies28.K28Q033.datum348.prime⟩
noncomputable def split : SplitData 363179 where
  t0 := Elkies28.K28Q033.datum348.translatedRoot
  t1 := Elkies28.K28Q033.datum349.translatedRoot
  t2 := Elkies28.K28Q033.datum350.translatedRoot
  exponent := Elkies28.K28Q033.datum348.exponent
  root0 := Elkies28.K28Q033.datum348.root
  root1 := Elkies28.K28Q033.datum349.root
  root2 := Elkies28.K28Q033.datum350.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138803)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30965, by decide⟩ ⟨30966, by decide⟩ ⟨30967, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138803) = [(30965, 2), (30966, 2), (30967, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum348 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum349 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum350 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q033.datum348 (mem154 Elkies28.K28Q033.datum348 hm0) ⟨30965, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum349 (mem154 Elkies28.K28Q033.datum349 hm1) ⟨30966, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum350 (mem154 Elkies28.K28Q033.datum350 hm2) ⟨30967, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138803

namespace Row138804
local instance : Fact (Nat.Prime 363343) := ⟨Elkies28.K28Q033.datum358.prime⟩
noncomputable def split : SplitData 363343 where
  t0 := Elkies28.K28Q033.datum358.translatedRoot
  t1 := Elkies28.K28Q033.datum359.translatedRoot
  t2 := Elkies28.K28Q033.datum360.translatedRoot
  exponent := Elkies28.K28Q033.datum358.exponent
  root0 := Elkies28.K28Q033.datum358.root
  root1 := Elkies28.K28Q033.datum359.root
  root2 := Elkies28.K28Q033.datum360.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138804)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30975, by decide⟩ ⟨30976, by decide⟩ ⟨30977, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138804) = [(30975, 2), (30976, 2), (30977, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum358 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum359 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum360 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q033.datum358 (mem154 Elkies28.K28Q033.datum358 hm0) ⟨30975, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum359 (mem154 Elkies28.K28Q033.datum359 hm1) ⟨30976, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum360 (mem154 Elkies28.K28Q033.datum360 hm2) ⟨30977, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138804

namespace Row138805
local instance : Fact (Nat.Prime 363523) := ⟨Elkies28.K28Q033.datum370.prime⟩
noncomputable def split : SplitData 363523 where
  t0 := Elkies28.K28Q033.datum370.translatedRoot
  t1 := Elkies28.K28Q033.datum371.translatedRoot
  t2 := Elkies28.K28Q033.datum372.translatedRoot
  exponent := Elkies28.K28Q033.datum370.exponent
  root0 := Elkies28.K28Q033.datum370.root
  root1 := Elkies28.K28Q033.datum371.root
  root2 := Elkies28.K28Q033.datum372.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138805)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30987, by decide⟩ ⟨30988, by decide⟩ ⟨30989, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138805) = [(30987, 2), (30988, 2), (30989, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum370 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum371 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum372 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q033.datum370 (mem154 Elkies28.K28Q033.datum370 hm0) ⟨30987, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum371 (mem154 Elkies28.K28Q033.datum371 hm1) ⟨30988, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum372 (mem154 Elkies28.K28Q033.datum372 hm2) ⟨30989, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138805

namespace Row138806
local instance : Fact (Nat.Prime 363563) := ⟨Elkies28.K28Q033.datum378.prime⟩
noncomputable def split : SplitData 363563 where
  t0 := Elkies28.K28Q033.datum378.translatedRoot
  t1 := Elkies28.K28Q033.datum379.translatedRoot
  t2 := Elkies28.K28Q033.datum380.translatedRoot
  exponent := Elkies28.K28Q033.datum378.exponent
  root0 := Elkies28.K28Q033.datum378.root
  root1 := Elkies28.K28Q033.datum379.root
  root2 := Elkies28.K28Q033.datum380.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138806)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30995, by decide⟩ ⟨30996, by decide⟩ ⟨30997, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138806) = [(30995, 2), (30996, 2), (30997, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum378 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum379 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum380 ∈ Elkies28.K28C154.rawData := by simp [Elkies28.K28C154.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q033.datum378 (mem154 Elkies28.K28Q033.datum378 hm0) ⟨30995, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum379 (mem154 Elkies28.K28Q033.datum379 hm1) ⟨30996, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum380 (mem154 Elkies28.K28Q033.datum380 hm2) ⟨30997, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138806

namespace Row138807
local instance : Fact (Nat.Prime 363731) := ⟨Elkies28.K28Q033.datum389.prime⟩
noncomputable def split : SplitData 363731 where
  t0 := Elkies28.K28Q033.datum389.translatedRoot
  t1 := Elkies28.K28Q033.datum390.translatedRoot
  t2 := Elkies28.K28Q033.datum391.translatedRoot
  exponent := Elkies28.K28Q033.datum389.exponent
  root0 := Elkies28.K28Q033.datum389.root
  root1 := Elkies28.K28Q033.datum390.root
  root2 := Elkies28.K28Q033.datum391.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138807)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31006, by decide⟩ ⟨31007, by decide⟩ ⟨31008, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138807) = [(31006, 2), (31007, 2), (31008, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum389 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum390 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum391 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q033.datum389 (mem155 Elkies28.K28Q033.datum389 hm0) ⟨31006, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum390 (mem155 Elkies28.K28Q033.datum390 hm1) ⟨31007, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum391 (mem155 Elkies28.K28Q033.datum391 hm2) ⟨31008, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138807

namespace Row138808
local instance : Fact (Nat.Prime 364073) := ⟨Elkies28.K28Q034.datum007.prime⟩
noncomputable def split : SplitData 364073 where
  t0 := Elkies28.K28Q034.datum007.translatedRoot
  t1 := Elkies28.K28Q034.datum008.translatedRoot
  t2 := Elkies28.K28Q034.datum009.translatedRoot
  exponent := Elkies28.K28Q034.datum007.exponent
  root0 := Elkies28.K28Q034.datum007.root
  root1 := Elkies28.K28Q034.datum008.root
  root2 := Elkies28.K28Q034.datum009.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138808)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31024, by decide⟩ ⟨31025, by decide⟩ ⟨31026, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138808) = [(31024, 2), (31025, 2), (31026, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum007 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum008 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum009 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q034.datum007 (mem155 Elkies28.K28Q034.datum007 hm0) ⟨31024, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum008 (mem155 Elkies28.K28Q034.datum008 hm1) ⟨31025, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum009 (mem155 Elkies28.K28Q034.datum009 hm2) ⟨31026, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138808

namespace Row138809
local instance : Fact (Nat.Prime 364171) := ⟨Elkies28.K28Q034.datum012.prime⟩
noncomputable def split : SplitData 364171 where
  t0 := Elkies28.K28Q034.datum012.translatedRoot
  t1 := Elkies28.K28Q034.datum013.translatedRoot
  t2 := Elkies28.K28Q034.datum014.translatedRoot
  exponent := Elkies28.K28Q034.datum012.exponent
  root0 := Elkies28.K28Q034.datum012.root
  root1 := Elkies28.K28Q034.datum013.root
  root2 := Elkies28.K28Q034.datum014.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138809)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31029, by decide⟩ ⟨31030, by decide⟩ ⟨31031, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138809) = [(31029, 2), (31030, 2), (31031, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum012 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum013 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum014 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q034.datum012 (mem155 Elkies28.K28Q034.datum012 hm0) ⟨31029, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum013 (mem155 Elkies28.K28Q034.datum013 hm1) ⟨31030, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum014 (mem155 Elkies28.K28Q034.datum014 hm2) ⟨31031, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138809

namespace Row138810
local instance : Fact (Nat.Prime 364183) := ⟨Elkies28.K28Q034.datum015.prime⟩
noncomputable def split : SplitData 364183 where
  t0 := Elkies28.K28Q034.datum015.translatedRoot
  t1 := Elkies28.K28Q034.datum016.translatedRoot
  t2 := Elkies28.K28Q034.datum017.translatedRoot
  exponent := Elkies28.K28Q034.datum015.exponent
  root0 := Elkies28.K28Q034.datum015.root
  root1 := Elkies28.K28Q034.datum016.root
  root2 := Elkies28.K28Q034.datum017.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138810)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31032, by decide⟩ ⟨31033, by decide⟩ ⟨31034, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138810) = [(31032, 2), (31033, 2), (31034, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum015 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum016 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum017 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q034.datum015 (mem155 Elkies28.K28Q034.datum015 hm0) ⟨31032, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum016 (mem155 Elkies28.K28Q034.datum016 hm1) ⟨31033, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum017 (mem155 Elkies28.K28Q034.datum017 hm2) ⟨31034, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138810

namespace Row138811
local instance : Fact (Nat.Prime 364187) := ⟨Elkies28.K28Q034.datum018.prime⟩
noncomputable def split : SplitData 364187 where
  t0 := Elkies28.K28Q034.datum018.translatedRoot
  t1 := Elkies28.K28Q034.datum019.translatedRoot
  t2 := Elkies28.K28Q034.datum020.translatedRoot
  exponent := Elkies28.K28Q034.datum018.exponent
  root0 := Elkies28.K28Q034.datum018.root
  root1 := Elkies28.K28Q034.datum019.root
  root2 := Elkies28.K28Q034.datum020.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138811)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31035, by decide⟩ ⟨31036, by decide⟩ ⟨31037, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138811) = [(31035, 2), (31036, 2), (31037, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum018 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum019 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum020 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q034.datum018 (mem155 Elkies28.K28Q034.datum018 hm0) ⟨31035, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum019 (mem155 Elkies28.K28Q034.datum019 hm1) ⟨31036, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum020 (mem155 Elkies28.K28Q034.datum020 hm2) ⟨31037, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138811

namespace Row138812
local instance : Fact (Nat.Prime 364223) := ⟨Elkies28.K28Q034.datum022.prime⟩
noncomputable def split : SplitData 364223 where
  t0 := Elkies28.K28Q034.datum022.translatedRoot
  t1 := Elkies28.K28Q034.datum023.translatedRoot
  t2 := Elkies28.K28Q034.datum024.translatedRoot
  exponent := Elkies28.K28Q034.datum022.exponent
  root0 := Elkies28.K28Q034.datum022.root
  root1 := Elkies28.K28Q034.datum023.root
  root2 := Elkies28.K28Q034.datum024.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138812)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31039, by decide⟩ ⟨31040, by decide⟩ ⟨31041, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138812) = [(31039, 2), (31040, 2), (31041, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum022 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum023 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum024 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q034.datum022 (mem155 Elkies28.K28Q034.datum022 hm0) ⟨31039, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum023 (mem155 Elkies28.K28Q034.datum023 hm1) ⟨31040, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum024 (mem155 Elkies28.K28Q034.datum024 hm2) ⟨31041, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138812

namespace Row138813
local instance : Fact (Nat.Prime 364267) := ⟨Elkies28.K28Q034.datum026.prime⟩
noncomputable def split : SplitData 364267 where
  t0 := Elkies28.K28Q034.datum026.translatedRoot
  t1 := Elkies28.K28Q034.datum027.translatedRoot
  t2 := Elkies28.K28Q034.datum028.translatedRoot
  exponent := Elkies28.K28Q034.datum026.exponent
  root0 := Elkies28.K28Q034.datum026.root
  root1 := Elkies28.K28Q034.datum027.root
  root2 := Elkies28.K28Q034.datum028.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138813)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31043, by decide⟩ ⟨31044, by decide⟩ ⟨31045, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138813) = [(31043, 2), (31044, 2), (31045, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum026 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum027 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum028 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q034.datum026 (mem155 Elkies28.K28Q034.datum026 hm0) ⟨31043, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum027 (mem155 Elkies28.K28Q034.datum027 hm1) ⟨31044, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum028 (mem155 Elkies28.K28Q034.datum028 hm2) ⟨31045, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138813

namespace Row138814
local instance : Fact (Nat.Prime 364379) := ⟨Elkies28.K28Q034.datum035.prime⟩
noncomputable def split : SplitData 364379 where
  t0 := Elkies28.K28Q034.datum035.translatedRoot
  t1 := Elkies28.K28Q034.datum036.translatedRoot
  t2 := Elkies28.K28Q034.datum037.translatedRoot
  exponent := Elkies28.K28Q034.datum035.exponent
  root0 := Elkies28.K28Q034.datum035.root
  root1 := Elkies28.K28Q034.datum036.root
  root2 := Elkies28.K28Q034.datum037.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138814)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31052, by decide⟩ ⟨31053, by decide⟩ ⟨31054, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138814) = [(31052, 2), (31053, 2), (31054, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum035 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum036 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum037 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q034.datum035 (mem155 Elkies28.K28Q034.datum035 hm0) ⟨31052, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum036 (mem155 Elkies28.K28Q034.datum036 hm1) ⟨31053, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum037 (mem155 Elkies28.K28Q034.datum037 hm2) ⟨31054, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138814

namespace Row138815
local instance : Fact (Nat.Prime 364411) := ⟨Elkies28.K28Q034.datum038.prime⟩
noncomputable def split : SplitData 364411 where
  t0 := Elkies28.K28Q034.datum038.translatedRoot
  t1 := Elkies28.K28Q034.datum039.translatedRoot
  t2 := Elkies28.K28Q034.datum040.translatedRoot
  exponent := Elkies28.K28Q034.datum038.exponent
  root0 := Elkies28.K28Q034.datum038.root
  root1 := Elkies28.K28Q034.datum039.root
  root2 := Elkies28.K28Q034.datum040.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138815)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31055, by decide⟩ ⟨31056, by decide⟩ ⟨31057, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138815) = [(31055, 2), (31056, 2), (31057, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum038 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum039 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum040 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q034.datum038 (mem155 Elkies28.K28Q034.datum038 hm0) ⟨31055, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum039 (mem155 Elkies28.K28Q034.datum039 hm1) ⟨31056, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum040 (mem155 Elkies28.K28Q034.datum040 hm2) ⟨31057, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138815

namespace Row138816
local instance : Fact (Nat.Prime 364601) := ⟨Elkies28.K28Q034.datum052.prime⟩
noncomputable def split : SplitData 364601 where
  t0 := Elkies28.K28Q034.datum052.translatedRoot
  t1 := Elkies28.K28Q034.datum053.translatedRoot
  t2 := Elkies28.K28Q034.datum054.translatedRoot
  exponent := Elkies28.K28Q034.datum052.exponent
  root0 := Elkies28.K28Q034.datum052.root
  root1 := Elkies28.K28Q034.datum053.root
  root2 := Elkies28.K28Q034.datum054.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138816)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31069, by decide⟩ ⟨31070, by decide⟩ ⟨31071, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138816) = [(31069, 2), (31070, 2), (31071, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum052 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum053 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum054 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q034.datum052 (mem155 Elkies28.K28Q034.datum052 hm0) ⟨31069, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum053 (mem155 Elkies28.K28Q034.datum053 hm1) ⟨31070, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum054 (mem155 Elkies28.K28Q034.datum054 hm2) ⟨31071, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138816

namespace Row138817
local instance : Fact (Nat.Prime 364643) := ⟨Elkies28.K28Q034.datum057.prime⟩
noncomputable def split : SplitData 364643 where
  t0 := Elkies28.K28Q034.datum057.translatedRoot
  t1 := Elkies28.K28Q034.datum058.translatedRoot
  t2 := Elkies28.K28Q034.datum059.translatedRoot
  exponent := Elkies28.K28Q034.datum057.exponent
  root0 := Elkies28.K28Q034.datum057.root
  root1 := Elkies28.K28Q034.datum058.root
  root2 := Elkies28.K28Q034.datum059.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138817)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31074, by decide⟩ ⟨31075, by decide⟩ ⟨31076, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138817) = [(31074, 2), (31075, 2), (31076, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum057 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum058 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum059 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q034.datum057 (mem155 Elkies28.K28Q034.datum057 hm0) ⟨31074, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum058 (mem155 Elkies28.K28Q034.datum058 hm1) ⟨31075, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum059 (mem155 Elkies28.K28Q034.datum059 hm2) ⟨31076, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138817

namespace Row138818
local instance : Fact (Nat.Prime 364829) := ⟨Elkies28.K28Q034.datum068.prime⟩
noncomputable def split : SplitData 364829 where
  t0 := Elkies28.K28Q034.datum068.translatedRoot
  t1 := Elkies28.K28Q034.datum069.translatedRoot
  t2 := Elkies28.K28Q034.datum070.translatedRoot
  exponent := Elkies28.K28Q034.datum068.exponent
  root0 := Elkies28.K28Q034.datum068.root
  root1 := Elkies28.K28Q034.datum069.root
  root2 := Elkies28.K28Q034.datum070.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138818)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31085, by decide⟩ ⟨31086, by decide⟩ ⟨31087, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138818) = [(31085, 2), (31086, 2), (31087, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum068 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum069 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum070 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q034.datum068 (mem155 Elkies28.K28Q034.datum068 hm0) ⟨31085, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum069 (mem155 Elkies28.K28Q034.datum069 hm1) ⟨31086, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum070 (mem155 Elkies28.K28Q034.datum070 hm2) ⟨31087, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138818

namespace Row138819
local instance : Fact (Nat.Prime 364883) := ⟨Elkies28.K28Q034.datum073.prime⟩
noncomputable def split : SplitData 364883 where
  t0 := Elkies28.K28Q034.datum073.translatedRoot
  t1 := Elkies28.K28Q034.datum074.translatedRoot
  t2 := Elkies28.K28Q034.datum075.translatedRoot
  exponent := Elkies28.K28Q034.datum073.exponent
  root0 := Elkies28.K28Q034.datum073.root
  root1 := Elkies28.K28Q034.datum074.root
  root2 := Elkies28.K28Q034.datum075.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138819)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31090, by decide⟩ ⟨31091, by decide⟩ ⟨31092, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138819) = [(31090, 2), (31091, 2), (31092, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum073 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum074 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum075 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q034.datum073 (mem155 Elkies28.K28Q034.datum073 hm0) ⟨31090, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum074 (mem155 Elkies28.K28Q034.datum074 hm1) ⟨31091, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum075 (mem155 Elkies28.K28Q034.datum075 hm2) ⟨31092, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138819

namespace Row138820
local instance : Fact (Nat.Prime 364891) := ⟨Elkies28.K28Q034.datum076.prime⟩
noncomputable def split : SplitData 364891 where
  t0 := Elkies28.K28Q034.datum076.translatedRoot
  t1 := Elkies28.K28Q034.datum077.translatedRoot
  t2 := Elkies28.K28Q034.datum078.translatedRoot
  exponent := Elkies28.K28Q034.datum076.exponent
  root0 := Elkies28.K28Q034.datum076.root
  root1 := Elkies28.K28Q034.datum077.root
  root2 := Elkies28.K28Q034.datum078.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138820)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31093, by decide⟩ ⟨31094, by decide⟩ ⟨31095, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138820) = [(31093, 2), (31094, 2), (31095, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum076 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum077 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum078 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q034.datum076 (mem155 Elkies28.K28Q034.datum076 hm0) ⟨31093, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum077 (mem155 Elkies28.K28Q034.datum077 hm1) ⟨31094, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum078 (mem155 Elkies28.K28Q034.datum078 hm2) ⟨31095, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138820

namespace Row138821
local instance : Fact (Nat.Prime 365017) := ⟨Elkies28.K28Q034.datum084.prime⟩
noncomputable def split : SplitData 365017 where
  t0 := Elkies28.K28Q034.datum084.translatedRoot
  t1 := Elkies28.K28Q034.datum085.translatedRoot
  t2 := Elkies28.K28Q034.datum086.translatedRoot
  exponent := Elkies28.K28Q034.datum084.exponent
  root0 := Elkies28.K28Q034.datum084.root
  root1 := Elkies28.K28Q034.datum085.root
  root2 := Elkies28.K28Q034.datum086.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138821)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31101, by decide⟩ ⟨31102, by decide⟩ ⟨31103, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138821) = [(31101, 2), (31102, 2), (31103, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum084 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum085 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum086 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q034.datum084 (mem155 Elkies28.K28Q034.datum084 hm0) ⟨31101, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum085 (mem155 Elkies28.K28Q034.datum085 hm1) ⟨31102, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum086 (mem155 Elkies28.K28Q034.datum086 hm2) ⟨31103, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138821

namespace Row138822
local instance : Fact (Nat.Prime 365021) := ⟨Elkies28.K28Q034.datum087.prime⟩
noncomputable def split : SplitData 365021 where
  t0 := Elkies28.K28Q034.datum087.translatedRoot
  t1 := Elkies28.K28Q034.datum088.translatedRoot
  t2 := Elkies28.K28Q034.datum089.translatedRoot
  exponent := Elkies28.K28Q034.datum087.exponent
  root0 := Elkies28.K28Q034.datum087.root
  root1 := Elkies28.K28Q034.datum088.root
  root2 := Elkies28.K28Q034.datum089.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138822)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31104, by decide⟩ ⟨31105, by decide⟩ ⟨31106, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138822) = [(31104, 2), (31105, 2), (31106, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum087 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum088 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum089 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q034.datum087 (mem155 Elkies28.K28Q034.datum087 hm0) ⟨31104, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum088 (mem155 Elkies28.K28Q034.datum088 hm1) ⟨31105, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum089 (mem155 Elkies28.K28Q034.datum089 hm2) ⟨31106, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138822

namespace Row138823
local instance : Fact (Nat.Prime 365039) := ⟨Elkies28.K28Q034.datum090.prime⟩
noncomputable def split : SplitData 365039 where
  t0 := Elkies28.K28Q034.datum090.translatedRoot
  t1 := Elkies28.K28Q034.datum091.translatedRoot
  t2 := Elkies28.K28Q034.datum092.translatedRoot
  exponent := Elkies28.K28Q034.datum090.exponent
  root0 := Elkies28.K28Q034.datum090.root
  root1 := Elkies28.K28Q034.datum091.root
  root2 := Elkies28.K28Q034.datum092.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138823)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31107, by decide⟩ ⟨31108, by decide⟩ ⟨31109, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138823) = [(31107, 2), (31108, 2), (31109, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum090 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum091 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum092 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q034.datum090 (mem155 Elkies28.K28Q034.datum090 hm0) ⟨31107, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum091 (mem155 Elkies28.K28Q034.datum091 hm1) ⟨31108, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum092 (mem155 Elkies28.K28Q034.datum092 hm2) ⟨31109, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138823

namespace Row138824
local instance : Fact (Nat.Prime 365063) := ⟨Elkies28.K28Q034.datum093.prime⟩
noncomputable def split : SplitData 365063 where
  t0 := Elkies28.K28Q034.datum093.translatedRoot
  t1 := Elkies28.K28Q034.datum094.translatedRoot
  t2 := Elkies28.K28Q034.datum095.translatedRoot
  exponent := Elkies28.K28Q034.datum093.exponent
  root0 := Elkies28.K28Q034.datum093.root
  root1 := Elkies28.K28Q034.datum094.root
  root2 := Elkies28.K28Q034.datum095.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138824)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31110, by decide⟩ ⟨31111, by decide⟩ ⟨31112, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138824) = [(31110, 2), (31111, 2), (31112, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum093 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum094 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum095 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q034.datum093 (mem155 Elkies28.K28Q034.datum093 hm0) ⟨31110, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum094 (mem155 Elkies28.K28Q034.datum094 hm1) ⟨31111, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum095 (mem155 Elkies28.K28Q034.datum095 hm2) ⟨31112, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138824

namespace Row138825
local instance : Fact (Nat.Prime 365089) := ⟨Elkies28.K28Q034.datum097.prime⟩
noncomputable def split : SplitData 365089 where
  t0 := Elkies28.K28Q034.datum097.translatedRoot
  t1 := Elkies28.K28Q034.datum098.translatedRoot
  t2 := Elkies28.K28Q034.datum099.translatedRoot
  exponent := Elkies28.K28Q034.datum097.exponent
  root0 := Elkies28.K28Q034.datum097.root
  root1 := Elkies28.K28Q034.datum098.root
  root2 := Elkies28.K28Q034.datum099.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138825)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31114, by decide⟩ ⟨31115, by decide⟩ ⟨31116, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138825) = [(31114, 2), (31115, 2), (31116, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum097 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum098 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum099 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q034.datum097 (mem155 Elkies28.K28Q034.datum097 hm0) ⟨31114, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum098 (mem155 Elkies28.K28Q034.datum098 hm1) ⟨31115, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum099 (mem155 Elkies28.K28Q034.datum099 hm2) ⟨31116, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138825

namespace Row138826
local instance : Fact (Nat.Prime 365129) := ⟨Elkies28.K28Q034.datum101.prime⟩
noncomputable def split : SplitData 365129 where
  t0 := Elkies28.K28Q034.datum101.translatedRoot
  t1 := Elkies28.K28Q034.datum102.translatedRoot
  t2 := Elkies28.K28Q034.datum103.translatedRoot
  exponent := Elkies28.K28Q034.datum101.exponent
  root0 := Elkies28.K28Q034.datum101.root
  root1 := Elkies28.K28Q034.datum102.root
  root2 := Elkies28.K28Q034.datum103.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138826)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31118, by decide⟩ ⟨31119, by decide⟩ ⟨31120, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138826) = [(31118, 2), (31119, 2), (31120, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum101 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum102 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum103 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q034.datum101 (mem155 Elkies28.K28Q034.datum101 hm0) ⟨31118, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum102 (mem155 Elkies28.K28Q034.datum102 hm1) ⟨31119, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum103 (mem155 Elkies28.K28Q034.datum103 hm2) ⟨31120, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138826

namespace Row138827
local instance : Fact (Nat.Prime 365159) := ⟨Elkies28.K28Q034.datum105.prime⟩
noncomputable def split : SplitData 365159 where
  t0 := Elkies28.K28Q034.datum105.translatedRoot
  t1 := Elkies28.K28Q034.datum106.translatedRoot
  t2 := Elkies28.K28Q034.datum107.translatedRoot
  exponent := Elkies28.K28Q034.datum105.exponent
  root0 := Elkies28.K28Q034.datum105.root
  root1 := Elkies28.K28Q034.datum106.root
  root2 := Elkies28.K28Q034.datum107.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138827)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31122, by decide⟩ ⟨31123, by decide⟩ ⟨31124, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138827) = [(31122, 2), (31123, 2), (31124, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum105 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum106 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum107 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q034.datum105 (mem155 Elkies28.K28Q034.datum105 hm0) ⟨31122, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum106 (mem155 Elkies28.K28Q034.datum106 hm1) ⟨31123, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum107 (mem155 Elkies28.K28Q034.datum107 hm2) ⟨31124, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138827

namespace Row138828
local instance : Fact (Nat.Prime 365297) := ⟨Elkies28.K28Q034.datum116.prime⟩
noncomputable def split : SplitData 365297 where
  t0 := Elkies28.K28Q034.datum116.translatedRoot
  t1 := Elkies28.K28Q034.datum117.translatedRoot
  t2 := Elkies28.K28Q034.datum118.translatedRoot
  exponent := Elkies28.K28Q034.datum116.exponent
  root0 := Elkies28.K28Q034.datum116.root
  root1 := Elkies28.K28Q034.datum117.root
  root2 := Elkies28.K28Q034.datum118.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138828)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31133, by decide⟩ ⟨31134, by decide⟩ ⟨31135, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138828) = [(31133, 2), (31134, 2), (31135, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum116 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum117 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum118 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q034.datum116 (mem155 Elkies28.K28Q034.datum116 hm0) ⟨31133, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum117 (mem155 Elkies28.K28Q034.datum117 hm1) ⟨31134, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum118 (mem155 Elkies28.K28Q034.datum118 hm2) ⟨31135, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138828

namespace Row138829
local instance : Fact (Nat.Prime 365357) := ⟨Elkies28.K28Q034.datum120.prime⟩
noncomputable def split : SplitData 365357 where
  t0 := Elkies28.K28Q034.datum120.translatedRoot
  t1 := Elkies28.K28Q034.datum121.translatedRoot
  t2 := Elkies28.K28Q034.datum122.translatedRoot
  exponent := Elkies28.K28Q034.datum120.exponent
  root0 := Elkies28.K28Q034.datum120.root
  root1 := Elkies28.K28Q034.datum121.root
  root2 := Elkies28.K28Q034.datum122.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138829)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31137, by decide⟩ ⟨31138, by decide⟩ ⟨31139, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138829) = [(31137, 2), (31138, 2), (31139, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum120 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum121 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum122 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q034.datum120 (mem155 Elkies28.K28Q034.datum120 hm0) ⟨31137, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum121 (mem155 Elkies28.K28Q034.datum121 hm1) ⟨31138, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum122 (mem155 Elkies28.K28Q034.datum122 hm2) ⟨31139, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138829

namespace Row138830
local instance : Fact (Nat.Prime 365369) := ⟨Elkies28.K28Q034.datum123.prime⟩
noncomputable def split : SplitData 365369 where
  t0 := Elkies28.K28Q034.datum123.translatedRoot
  t1 := Elkies28.K28Q034.datum124.translatedRoot
  t2 := Elkies28.K28Q034.datum125.translatedRoot
  exponent := Elkies28.K28Q034.datum123.exponent
  root0 := Elkies28.K28Q034.datum123.root
  root1 := Elkies28.K28Q034.datum124.root
  root2 := Elkies28.K28Q034.datum125.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138830)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31140, by decide⟩ ⟨31141, by decide⟩ ⟨31142, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138830) = [(31140, 2), (31141, 2), (31142, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum123 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum124 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum125 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q034.datum123 (mem155 Elkies28.K28Q034.datum123 hm0) ⟨31140, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum124 (mem155 Elkies28.K28Q034.datum124 hm1) ⟨31141, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum125 (mem155 Elkies28.K28Q034.datum125 hm2) ⟨31142, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138830

namespace Row138831
local instance : Fact (Nat.Prime 365591) := ⟨Elkies28.K28Q034.datum137.prime⟩
noncomputable def split : SplitData 365591 where
  t0 := Elkies28.K28Q034.datum137.translatedRoot
  t1 := Elkies28.K28Q034.datum138.translatedRoot
  t2 := Elkies28.K28Q034.datum139.translatedRoot
  exponent := Elkies28.K28Q034.datum137.exponent
  root0 := Elkies28.K28Q034.datum137.root
  root1 := Elkies28.K28Q034.datum138.root
  root2 := Elkies28.K28Q034.datum139.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138831)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31154, by decide⟩ ⟨31155, by decide⟩ ⟨31156, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138831) = [(31154, 2), (31155, 2), (31156, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum137 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum138 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum139 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q034.datum137 (mem155 Elkies28.K28Q034.datum137 hm0) ⟨31154, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum138 (mem155 Elkies28.K28Q034.datum138 hm1) ⟨31155, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum139 (mem155 Elkies28.K28Q034.datum139 hm2) ⟨31156, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138831

namespace Row138832
local instance : Fact (Nat.Prime 365779) := ⟨Elkies28.K28Q034.datum148.prime⟩
noncomputable def split : SplitData 365779 where
  t0 := Elkies28.K28Q034.datum148.translatedRoot
  t1 := Elkies28.K28Q034.datum149.translatedRoot
  t2 := Elkies28.K28Q034.datum150.translatedRoot
  exponent := Elkies28.K28Q034.datum148.exponent
  root0 := Elkies28.K28Q034.datum148.root
  root1 := Elkies28.K28Q034.datum149.root
  root2 := Elkies28.K28Q034.datum150.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138832)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31165, by decide⟩ ⟨31166, by decide⟩ ⟨31167, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138832) = [(31165, 2), (31166, 2), (31167, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum148 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum149 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum150 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q034.datum148 (mem155 Elkies28.K28Q034.datum148 hm0) ⟨31165, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum149 (mem155 Elkies28.K28Q034.datum149 hm1) ⟨31166, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum150 (mem155 Elkies28.K28Q034.datum150 hm2) ⟨31167, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138832

namespace Row138833
local instance : Fact (Nat.Prime 365837) := ⟨Elkies28.K28Q034.datum153.prime⟩
noncomputable def split : SplitData 365837 where
  t0 := Elkies28.K28Q034.datum153.translatedRoot
  t1 := Elkies28.K28Q034.datum154.translatedRoot
  t2 := Elkies28.K28Q034.datum155.translatedRoot
  exponent := Elkies28.K28Q034.datum153.exponent
  root0 := Elkies28.K28Q034.datum153.root
  root1 := Elkies28.K28Q034.datum154.root
  root2 := Elkies28.K28Q034.datum155.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138833)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31170, by decide⟩ ⟨31171, by decide⟩ ⟨31172, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138833) = [(31170, 2), (31171, 2), (31172, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum153 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum154 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum155 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q034.datum153 (mem155 Elkies28.K28Q034.datum153 hm0) ⟨31170, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum154 (mem155 Elkies28.K28Q034.datum154 hm1) ⟨31171, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum155 (mem155 Elkies28.K28Q034.datum155 hm2) ⟨31172, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138833

namespace Row138834
local instance : Fact (Nat.Prime 365941) := ⟨Elkies28.K28Q034.datum158.prime⟩
noncomputable def split : SplitData 365941 where
  t0 := Elkies28.K28Q034.datum158.translatedRoot
  t1 := Elkies28.K28Q034.datum159.translatedRoot
  t2 := Elkies28.K28Q034.datum160.translatedRoot
  exponent := Elkies28.K28Q034.datum158.exponent
  root0 := Elkies28.K28Q034.datum158.root
  root1 := Elkies28.K28Q034.datum159.root
  root2 := Elkies28.K28Q034.datum160.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138834)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31175, by decide⟩ ⟨31176, by decide⟩ ⟨31177, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138834) = [(31175, 2), (31176, 2), (31177, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum158 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum159 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum160 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q034.datum158 (mem155 Elkies28.K28Q034.datum158 hm0) ⟨31175, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum159 (mem155 Elkies28.K28Q034.datum159 hm1) ⟨31176, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum160 (mem155 Elkies28.K28Q034.datum160 hm2) ⟨31177, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138834

namespace Row138835
local instance : Fact (Nat.Prime 366193) := ⟨Elkies28.K28Q034.datum171.prime⟩
noncomputable def split : SplitData 366193 where
  t0 := Elkies28.K28Q034.datum171.translatedRoot
  t1 := Elkies28.K28Q034.datum172.translatedRoot
  t2 := Elkies28.K28Q034.datum173.translatedRoot
  exponent := Elkies28.K28Q034.datum171.exponent
  root0 := Elkies28.K28Q034.datum171.root
  root1 := Elkies28.K28Q034.datum172.root
  root2 := Elkies28.K28Q034.datum173.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138835)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31188, by decide⟩ ⟨31189, by decide⟩ ⟨31190, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138835) = [(31188, 2), (31189, 2), (31190, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum171 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum172 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum173 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q034.datum171 (mem155 Elkies28.K28Q034.datum171 hm0) ⟨31188, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum172 (mem155 Elkies28.K28Q034.datum172 hm1) ⟨31189, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum173 (mem155 Elkies28.K28Q034.datum173 hm2) ⟨31190, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138835

namespace Row138836
local instance : Fact (Nat.Prime 366239) := ⟨Elkies28.K28Q034.datum178.prime⟩
noncomputable def split : SplitData 366239 where
  t0 := Elkies28.K28Q034.datum178.translatedRoot
  t1 := Elkies28.K28Q034.datum179.translatedRoot
  t2 := Elkies28.K28Q034.datum180.translatedRoot
  exponent := Elkies28.K28Q034.datum178.exponent
  root0 := Elkies28.K28Q034.datum178.root
  root1 := Elkies28.K28Q034.datum179.root
  root2 := Elkies28.K28Q034.datum180.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138836)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31195, by decide⟩ ⟨31196, by decide⟩ ⟨31197, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138836) = [(31195, 2), (31196, 2), (31197, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum178 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum179 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum180 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q034.datum178 (mem155 Elkies28.K28Q034.datum178 hm0) ⟨31195, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum179 (mem155 Elkies28.K28Q034.datum179 hm1) ⟨31196, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum180 (mem155 Elkies28.K28Q034.datum180 hm2) ⟨31197, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138836

namespace Row138837
local instance : Fact (Nat.Prime 366259) := ⟨Elkies28.K28Q034.datum181.prime⟩
noncomputable def split : SplitData 366259 where
  t0 := Elkies28.K28Q034.datum181.translatedRoot
  t1 := Elkies28.K28Q034.datum182.translatedRoot
  t2 := Elkies28.K28Q034.datum183.translatedRoot
  exponent := Elkies28.K28Q034.datum181.exponent
  root0 := Elkies28.K28Q034.datum181.root
  root1 := Elkies28.K28Q034.datum182.root
  root2 := Elkies28.K28Q034.datum183.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138837)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31198, by decide⟩ ⟨31199, by decide⟩ ⟨31200, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138837) = [(31198, 2), (31199, 2), (31200, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum181 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum182 ∈ Elkies28.K28C155.rawData := by simp [Elkies28.K28C155.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum183 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q034.datum181 (mem155 Elkies28.K28Q034.datum181 hm0) ⟨31198, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum182 (mem155 Elkies28.K28Q034.datum182 hm1) ⟨31199, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum183 (mem156 Elkies28.K28Q034.datum183 hm2) ⟨31200, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138837

namespace Row138838
local instance : Fact (Nat.Prime 366313) := ⟨Elkies28.K28Q034.datum189.prime⟩
noncomputable def split : SplitData 366313 where
  t0 := Elkies28.K28Q034.datum189.translatedRoot
  t1 := Elkies28.K28Q034.datum190.translatedRoot
  t2 := Elkies28.K28Q034.datum191.translatedRoot
  exponent := Elkies28.K28Q034.datum189.exponent
  root0 := Elkies28.K28Q034.datum189.root
  root1 := Elkies28.K28Q034.datum190.root
  root2 := Elkies28.K28Q034.datum191.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138838)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31206, by decide⟩ ⟨31207, by decide⟩ ⟨31208, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138838) = [(31206, 2), (31207, 2), (31208, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum189 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum190 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum191 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q034.datum189 (mem156 Elkies28.K28Q034.datum189 hm0) ⟨31206, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum190 (mem156 Elkies28.K28Q034.datum190 hm1) ⟨31207, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum191 (mem156 Elkies28.K28Q034.datum191 hm2) ⟨31208, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138838

namespace Row138839
local instance : Fact (Nat.Prime 366341) := ⟨Elkies28.K28Q034.datum193.prime⟩
noncomputable def split : SplitData 366341 where
  t0 := Elkies28.K28Q034.datum193.translatedRoot
  t1 := Elkies28.K28Q034.datum194.translatedRoot
  t2 := Elkies28.K28Q034.datum195.translatedRoot
  exponent := Elkies28.K28Q034.datum193.exponent
  root0 := Elkies28.K28Q034.datum193.root
  root1 := Elkies28.K28Q034.datum194.root
  root2 := Elkies28.K28Q034.datum195.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138839)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31210, by decide⟩ ⟨31211, by decide⟩ ⟨31212, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138839) = [(31210, 2), (31211, 2), (31212, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum193 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum194 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum195 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q034.datum193 (mem156 Elkies28.K28Q034.datum193 hm0) ⟨31210, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum194 (mem156 Elkies28.K28Q034.datum194 hm1) ⟨31211, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum195 (mem156 Elkies28.K28Q034.datum195 hm2) ⟨31212, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138839

namespace Row138840
local instance : Fact (Nat.Prime 366347) := ⟨Elkies28.K28Q034.datum196.prime⟩
noncomputable def split : SplitData 366347 where
  t0 := Elkies28.K28Q034.datum196.translatedRoot
  t1 := Elkies28.K28Q034.datum197.translatedRoot
  t2 := Elkies28.K28Q034.datum198.translatedRoot
  exponent := Elkies28.K28Q034.datum196.exponent
  root0 := Elkies28.K28Q034.datum196.root
  root1 := Elkies28.K28Q034.datum197.root
  root2 := Elkies28.K28Q034.datum198.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138840)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31213, by decide⟩ ⟨31214, by decide⟩ ⟨31215, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138840) = [(31213, 2), (31214, 2), (31215, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum196 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum197 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum198 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q034.datum196 (mem156 Elkies28.K28Q034.datum196 hm0) ⟨31213, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum197 (mem156 Elkies28.K28Q034.datum197 hm1) ⟨31214, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum198 (mem156 Elkies28.K28Q034.datum198 hm2) ⟨31215, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138840

namespace Row138841
local instance : Fact (Nat.Prime 366419) := ⟨Elkies28.K28Q034.datum200.prime⟩
noncomputable def split : SplitData 366419 where
  t0 := Elkies28.K28Q034.datum200.translatedRoot
  t1 := Elkies28.K28Q034.datum201.translatedRoot
  t2 := Elkies28.K28Q034.datum202.translatedRoot
  exponent := Elkies28.K28Q034.datum200.exponent
  root0 := Elkies28.K28Q034.datum200.root
  root1 := Elkies28.K28Q034.datum201.root
  root2 := Elkies28.K28Q034.datum202.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138841)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31217, by decide⟩ ⟨31218, by decide⟩ ⟨31219, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138841) = [(31217, 2), (31218, 2), (31219, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum200 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum201 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum202 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q034.datum200 (mem156 Elkies28.K28Q034.datum200 hm0) ⟨31217, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum201 (mem156 Elkies28.K28Q034.datum201 hm1) ⟨31218, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum202 (mem156 Elkies28.K28Q034.datum202 hm2) ⟨31219, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138841

namespace Row138842
local instance : Fact (Nat.Prime 366479) := ⟨Elkies28.K28Q034.datum206.prime⟩
noncomputable def split : SplitData 366479 where
  t0 := Elkies28.K28Q034.datum206.translatedRoot
  t1 := Elkies28.K28Q034.datum207.translatedRoot
  t2 := Elkies28.K28Q034.datum208.translatedRoot
  exponent := Elkies28.K28Q034.datum206.exponent
  root0 := Elkies28.K28Q034.datum206.root
  root1 := Elkies28.K28Q034.datum207.root
  root2 := Elkies28.K28Q034.datum208.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138842)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31223, by decide⟩ ⟨31224, by decide⟩ ⟨31225, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138842) = [(31223, 2), (31224, 2), (31225, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum206 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum207 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum208 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q034.datum206 (mem156 Elkies28.K28Q034.datum206 hm0) ⟨31223, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum207 (mem156 Elkies28.K28Q034.datum207 hm1) ⟨31224, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum208 (mem156 Elkies28.K28Q034.datum208 hm2) ⟨31225, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138842

namespace Row138843
local instance : Fact (Nat.Prime 366497) := ⟨Elkies28.K28Q034.datum209.prime⟩
noncomputable def split : SplitData 366497 where
  t0 := Elkies28.K28Q034.datum209.translatedRoot
  t1 := Elkies28.K28Q034.datum210.translatedRoot
  t2 := Elkies28.K28Q034.datum211.translatedRoot
  exponent := Elkies28.K28Q034.datum209.exponent
  root0 := Elkies28.K28Q034.datum209.root
  root1 := Elkies28.K28Q034.datum210.root
  root2 := Elkies28.K28Q034.datum211.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138843)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31226, by decide⟩ ⟨31227, by decide⟩ ⟨31228, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138843) = [(31226, 2), (31227, 2), (31228, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum209 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum210 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum211 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q034.datum209 (mem156 Elkies28.K28Q034.datum209 hm0) ⟨31226, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum210 (mem156 Elkies28.K28Q034.datum210 hm1) ⟨31227, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum211 (mem156 Elkies28.K28Q034.datum211 hm2) ⟨31228, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138843

namespace Row138844
local instance : Fact (Nat.Prime 366599) := ⟨Elkies28.K28Q034.datum217.prime⟩
noncomputable def split : SplitData 366599 where
  t0 := Elkies28.K28Q034.datum217.translatedRoot
  t1 := Elkies28.K28Q034.datum218.translatedRoot
  t2 := Elkies28.K28Q034.datum219.translatedRoot
  exponent := Elkies28.K28Q034.datum217.exponent
  root0 := Elkies28.K28Q034.datum217.root
  root1 := Elkies28.K28Q034.datum218.root
  root2 := Elkies28.K28Q034.datum219.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138844)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31234, by decide⟩ ⟨31235, by decide⟩ ⟨31236, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138844) = [(31234, 2), (31235, 2), (31236, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum217 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum218 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum219 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q034.datum217 (mem156 Elkies28.K28Q034.datum217 hm0) ⟨31234, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum218 (mem156 Elkies28.K28Q034.datum218 hm1) ⟨31235, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum219 (mem156 Elkies28.K28Q034.datum219 hm2) ⟨31236, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138844

namespace Row138845
local instance : Fact (Nat.Prime 366697) := ⟨Elkies28.K28Q034.datum223.prime⟩
noncomputable def split : SplitData 366697 where
  t0 := Elkies28.K28Q034.datum223.translatedRoot
  t1 := Elkies28.K28Q034.datum224.translatedRoot
  t2 := Elkies28.K28Q034.datum225.translatedRoot
  exponent := Elkies28.K28Q034.datum223.exponent
  root0 := Elkies28.K28Q034.datum223.root
  root1 := Elkies28.K28Q034.datum224.root
  root2 := Elkies28.K28Q034.datum225.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138845)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31240, by decide⟩ ⟨31241, by decide⟩ ⟨31242, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138845) = [(31240, 2), (31241, 2), (31242, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum223 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum224 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum225 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q034.datum223 (mem156 Elkies28.K28Q034.datum223 hm0) ⟨31240, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum224 (mem156 Elkies28.K28Q034.datum224 hm1) ⟨31241, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum225 (mem156 Elkies28.K28Q034.datum225 hm2) ⟨31242, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138845

namespace Row138846
local instance : Fact (Nat.Prime 366853) := ⟨Elkies28.K28Q034.datum235.prime⟩
noncomputable def split : SplitData 366853 where
  t0 := Elkies28.K28Q034.datum235.translatedRoot
  t1 := Elkies28.K28Q034.datum236.translatedRoot
  t2 := Elkies28.K28Q034.datum237.translatedRoot
  exponent := Elkies28.K28Q034.datum235.exponent
  root0 := Elkies28.K28Q034.datum235.root
  root1 := Elkies28.K28Q034.datum236.root
  root2 := Elkies28.K28Q034.datum237.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138846)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31252, by decide⟩ ⟨31253, by decide⟩ ⟨31254, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138846) = [(31252, 2), (31253, 2), (31254, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum235 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum236 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum237 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q034.datum235 (mem156 Elkies28.K28Q034.datum235 hm0) ⟨31252, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum236 (mem156 Elkies28.K28Q034.datum236 hm1) ⟨31253, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum237 (mem156 Elkies28.K28Q034.datum237 hm2) ⟨31254, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138846

namespace Row138847
local instance : Fact (Nat.Prime 366907) := ⟨Elkies28.K28Q034.datum243.prime⟩
noncomputable def split : SplitData 366907 where
  t0 := Elkies28.K28Q034.datum243.translatedRoot
  t1 := Elkies28.K28Q034.datum244.translatedRoot
  t2 := Elkies28.K28Q034.datum245.translatedRoot
  exponent := Elkies28.K28Q034.datum243.exponent
  root0 := Elkies28.K28Q034.datum243.root
  root1 := Elkies28.K28Q034.datum244.root
  root2 := Elkies28.K28Q034.datum245.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138847)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31260, by decide⟩ ⟨31261, by decide⟩ ⟨31262, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138847) = [(31260, 2), (31261, 2), (31262, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum243 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum244 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum245 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q034.datum243 (mem156 Elkies28.K28Q034.datum243 hm0) ⟨31260, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum244 (mem156 Elkies28.K28Q034.datum244 hm1) ⟨31261, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum245 (mem156 Elkies28.K28Q034.datum245 hm2) ⟨31262, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138847

def part000 : List (Fin 149155) := [rowFin 138748, rowFin 138749, rowFin 138750, rowFin 138751, rowFin 138752, rowFin 138753, rowFin 138754, rowFin 138755, rowFin 138756, rowFin 138757]

def part001 : List (Fin 149155) := [rowFin 138758, rowFin 138759, rowFin 138760, rowFin 138761, rowFin 138762, rowFin 138763, rowFin 138764, rowFin 138765, rowFin 138766, rowFin 138767]

def part002 : List (Fin 149155) := [rowFin 138768, rowFin 138769, rowFin 138770, rowFin 138771, rowFin 138772, rowFin 138773, rowFin 138774, rowFin 138775, rowFin 138776, rowFin 138777]

def part003 : List (Fin 149155) := [rowFin 138778, rowFin 138779, rowFin 138780, rowFin 138781, rowFin 138782, rowFin 138783, rowFin 138784, rowFin 138785, rowFin 138786, rowFin 138787]

def part004 : List (Fin 149155) := [rowFin 138788, rowFin 138789, rowFin 138790, rowFin 138791, rowFin 138792, rowFin 138793, rowFin 138794, rowFin 138795, rowFin 138796, rowFin 138797]

def part005 : List (Fin 149155) := [rowFin 138798, rowFin 138799, rowFin 138800, rowFin 138801, rowFin 138802, rowFin 138803, rowFin 138804, rowFin 138805, rowFin 138806, rowFin 138807]

def part006 : List (Fin 149155) := [rowFin 138808, rowFin 138809, rowFin 138810, rowFin 138811, rowFin 138812, rowFin 138813, rowFin 138814, rowFin 138815, rowFin 138816, rowFin 138817]

def part007 : List (Fin 149155) := [rowFin 138818, rowFin 138819, rowFin 138820, rowFin 138821, rowFin 138822, rowFin 138823, rowFin 138824, rowFin 138825, rowFin 138826, rowFin 138827]

def part008 : List (Fin 149155) := [rowFin 138828, rowFin 138829, rowFin 138830, rowFin 138831, rowFin 138832, rowFin 138833, rowFin 138834, rowFin 138835, rowFin 138836, rowFin 138837]

def part009 : List (Fin 149155) := [rowFin 138838, rowFin 138839, rowFin 138840, rowFin 138841, rowFin 138842, rowFin 138843, rowFin 138844, rowFin 138845, rowFin 138846, rowFin 138847]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138748.done (And.intro Row138749.done (And.intro Row138750.done (And.intro Row138751.done (And.intro Row138752.done (And.intro Row138753.done (And.intro Row138754.done (And.intro Row138755.done (And.intro Row138756.done (Row138757.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138758.done (And.intro Row138759.done (And.intro Row138760.done (And.intro Row138761.done (And.intro Row138762.done (And.intro Row138763.done (And.intro Row138764.done (And.intro Row138765.done (And.intro Row138766.done (Row138767.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138768.done (And.intro Row138769.done (And.intro Row138770.done (And.intro Row138771.done (And.intro Row138772.done (And.intro Row138773.done (And.intro Row138774.done (And.intro Row138775.done (And.intro Row138776.done (Row138777.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138778.done (And.intro Row138779.done (And.intro Row138780.done (And.intro Row138781.done (And.intro Row138782.done (And.intro Row138783.done (And.intro Row138784.done (And.intro Row138785.done (And.intro Row138786.done (Row138787.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138788.done (And.intro Row138789.done (And.intro Row138790.done (And.intro Row138791.done (And.intro Row138792.done (And.intro Row138793.done (And.intro Row138794.done (And.intro Row138795.done (And.intro Row138796.done (Row138797.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138798.done (And.intro Row138799.done (And.intro Row138800.done (And.intro Row138801.done (And.intro Row138802.done (And.intro Row138803.done (And.intro Row138804.done (And.intro Row138805.done (And.intro Row138806.done (Row138807.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138808.done (And.intro Row138809.done (And.intro Row138810.done (And.intro Row138811.done (And.intro Row138812.done (And.intro Row138813.done (And.intro Row138814.done (And.intro Row138815.done (And.intro Row138816.done (Row138817.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138818.done (And.intro Row138819.done (And.intro Row138820.done (And.intro Row138821.done (And.intro Row138822.done (And.intro Row138823.done (And.intro Row138824.done (And.intro Row138825.done (And.intro Row138826.done (Row138827.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138828.done (And.intro Row138829.done (And.intro Row138830.done (And.intro Row138831.done (And.intro Row138832.done (And.intro Row138833.done (And.intro Row138834.done (And.intro Row138835.done (And.intro Row138836.done (Row138837.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138838.done (And.intro Row138839.done (And.intro Row138840.done (And.intro Row138841.done (And.intro Row138842.done (And.intro Row138843.done (And.intro Row138844.done (And.intro Row138845.done (And.intro Row138846.done (Row138847.done)))))))))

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
end Elkies28.ScalarShards.G052
