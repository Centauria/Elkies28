import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28R063
import roots.K28R064
import roots.K28R065
import roots.K28R066

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G022
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem063 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C063.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N007.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr h))))))))))))

private lemma mem064 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C064.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N001.rawData,
    Elkies28.K28T00N008.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))))))))))))))))))))

private lemma mem065 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C065.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N001.rawData,
    Elkies28.K28T00N008.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))))))))

private lemma mem066 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C066.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N001.rawData,
    Elkies28.K28T00N008.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))))))

namespace Row135748
local instance : Fact (Nat.Prime 136471) := ⟨Elkies28.K28R063.datum106.prime⟩
noncomputable def split : SplitData 136471 where
  t0 := Elkies28.K28R063.datum106.translatedRoot
  t1 := Elkies28.K28R063.datum107.translatedRoot
  t2 := Elkies28.K28R063.datum108.translatedRoot
  exponent := Elkies28.K28R063.datum106.exponent
  root0 := Elkies28.K28R063.datum106.root
  root1 := Elkies28.K28R063.datum107.root
  root2 := Elkies28.K28R063.datum108.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135748)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12723, by decide⟩ ⟨12724, by decide⟩ ⟨12725, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135748) = [(12723, 2), (12724, 2), (12725, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum106 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum107 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum108 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R063.datum106 (mem063 Elkies28.K28R063.datum106 hm0) ⟨12723, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R063.datum107 (mem063 Elkies28.K28R063.datum107 hm1) ⟨12724, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R063.datum108 (mem063 Elkies28.K28R063.datum108 hm2) ⟨12725, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135748

namespace Row135749
local instance : Fact (Nat.Prime 136531) := ⟨Elkies28.K28R063.datum114.prime⟩
noncomputable def split : SplitData 136531 where
  t0 := Elkies28.K28R063.datum114.translatedRoot
  t1 := Elkies28.K28R063.datum115.translatedRoot
  t2 := Elkies28.K28R063.datum116.translatedRoot
  exponent := Elkies28.K28R063.datum114.exponent
  root0 := Elkies28.K28R063.datum114.root
  root1 := Elkies28.K28R063.datum115.root
  root2 := Elkies28.K28R063.datum116.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135749)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12731, by decide⟩ ⟨12732, by decide⟩ ⟨12733, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135749) = [(12731, 2), (12732, 2), (12733, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum114 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum115 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum116 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R063.datum114 (mem063 Elkies28.K28R063.datum114 hm0) ⟨12731, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R063.datum115 (mem063 Elkies28.K28R063.datum115 hm1) ⟨12732, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R063.datum116 (mem063 Elkies28.K28R063.datum116 hm2) ⟨12733, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135749

namespace Row135750
local instance : Fact (Nat.Prime 136607) := ⟨Elkies28.K28R063.datum119.prime⟩
noncomputable def split : SplitData 136607 where
  t0 := Elkies28.K28R063.datum119.translatedRoot
  t1 := Elkies28.K28R063.datum120.translatedRoot
  t2 := Elkies28.K28R063.datum121.translatedRoot
  exponent := Elkies28.K28R063.datum119.exponent
  root0 := Elkies28.K28R063.datum119.root
  root1 := Elkies28.K28R063.datum120.root
  root2 := Elkies28.K28R063.datum121.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135750)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12736, by decide⟩ ⟨12737, by decide⟩ ⟨12738, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135750) = [(12736, 2), (12737, 2), (12738, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum119 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum120 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum121 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R063.datum119 (mem063 Elkies28.K28R063.datum119 hm0) ⟨12736, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R063.datum120 (mem063 Elkies28.K28R063.datum120 hm1) ⟨12737, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R063.datum121 (mem063 Elkies28.K28R063.datum121 hm2) ⟨12738, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135750

namespace Row135751
local instance : Fact (Nat.Prime 136649) := ⟨Elkies28.K28R063.datum123.prime⟩
noncomputable def split : SplitData 136649 where
  t0 := Elkies28.K28R063.datum123.translatedRoot
  t1 := Elkies28.K28R063.datum124.translatedRoot
  t2 := Elkies28.K28R063.datum125.translatedRoot
  exponent := Elkies28.K28R063.datum123.exponent
  root0 := Elkies28.K28R063.datum123.root
  root1 := Elkies28.K28R063.datum124.root
  root2 := Elkies28.K28R063.datum125.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135751)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12740, by decide⟩ ⟨12741, by decide⟩ ⟨12742, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135751) = [(12740, 2), (12741, 2), (12742, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum123 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum124 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum125 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R063.datum123 (mem063 Elkies28.K28R063.datum123 hm0) ⟨12740, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R063.datum124 (mem063 Elkies28.K28R063.datum124 hm1) ⟨12741, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R063.datum125 (mem063 Elkies28.K28R063.datum125 hm2) ⟨12742, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135751

namespace Row135752
local instance : Fact (Nat.Prime 136693) := ⟨Elkies28.K28R063.datum129.prime⟩
noncomputable def split : SplitData 136693 where
  t0 := Elkies28.K28R063.datum129.translatedRoot
  t1 := Elkies28.K28R063.datum130.translatedRoot
  t2 := Elkies28.K28R063.datum131.translatedRoot
  exponent := Elkies28.K28R063.datum129.exponent
  root0 := Elkies28.K28R063.datum129.root
  root1 := Elkies28.K28R063.datum130.root
  root2 := Elkies28.K28R063.datum131.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135752)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12746, by decide⟩ ⟨12747, by decide⟩ ⟨12748, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135752) = [(12746, 2), (12747, 2), (12748, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum129 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum130 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum131 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R063.datum129 (mem063 Elkies28.K28R063.datum129 hm0) ⟨12746, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R063.datum130 (mem063 Elkies28.K28R063.datum130 hm1) ⟨12747, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R063.datum131 (mem063 Elkies28.K28R063.datum131 hm2) ⟨12748, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135752

namespace Row135753
local instance : Fact (Nat.Prime 136709) := ⟨Elkies28.K28R063.datum132.prime⟩
noncomputable def split : SplitData 136709 where
  t0 := Elkies28.K28R063.datum132.translatedRoot
  t1 := Elkies28.K28R063.datum133.translatedRoot
  t2 := Elkies28.K28R063.datum134.translatedRoot
  exponent := Elkies28.K28R063.datum132.exponent
  root0 := Elkies28.K28R063.datum132.root
  root1 := Elkies28.K28R063.datum133.root
  root2 := Elkies28.K28R063.datum134.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135753)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12749, by decide⟩ ⟨12750, by decide⟩ ⟨12751, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135753) = [(12749, 2), (12750, 2), (12751, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum132 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum133 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum134 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R063.datum132 (mem063 Elkies28.K28R063.datum132 hm0) ⟨12749, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R063.datum133 (mem063 Elkies28.K28R063.datum133 hm1) ⟨12750, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R063.datum134 (mem063 Elkies28.K28R063.datum134 hm2) ⟨12751, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135753

namespace Row135754
local instance : Fact (Nat.Prime 136751) := ⟨Elkies28.K28R063.datum139.prime⟩
noncomputable def split : SplitData 136751 where
  t0 := Elkies28.K28R063.datum139.translatedRoot
  t1 := Elkies28.K28R063.datum140.translatedRoot
  t2 := Elkies28.K28R063.datum141.translatedRoot
  exponent := Elkies28.K28R063.datum139.exponent
  root0 := Elkies28.K28R063.datum139.root
  root1 := Elkies28.K28R063.datum140.root
  root2 := Elkies28.K28R063.datum141.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135754)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12756, by decide⟩ ⟨12757, by decide⟩ ⟨12758, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135754) = [(12756, 2), (12757, 2), (12758, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum139 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum140 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum141 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R063.datum139 (mem063 Elkies28.K28R063.datum139 hm0) ⟨12756, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R063.datum140 (mem063 Elkies28.K28R063.datum140 hm1) ⟨12757, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R063.datum141 (mem063 Elkies28.K28R063.datum141 hm2) ⟨12758, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135754

namespace Row135755
local instance : Fact (Nat.Prime 136777) := ⟨Elkies28.K28R063.datum142.prime⟩
noncomputable def split : SplitData 136777 where
  t0 := Elkies28.K28R063.datum142.translatedRoot
  t1 := Elkies28.K28R063.datum143.translatedRoot
  t2 := Elkies28.K28R063.datum144.translatedRoot
  exponent := Elkies28.K28R063.datum142.exponent
  root0 := Elkies28.K28R063.datum142.root
  root1 := Elkies28.K28R063.datum143.root
  root2 := Elkies28.K28R063.datum144.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135755)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12759, by decide⟩ ⟨12760, by decide⟩ ⟨12761, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135755) = [(12759, 2), (12760, 2), (12761, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum142 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum143 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum144 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R063.datum142 (mem063 Elkies28.K28R063.datum142 hm0) ⟨12759, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R063.datum143 (mem063 Elkies28.K28R063.datum143 hm1) ⟨12760, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R063.datum144 (mem063 Elkies28.K28R063.datum144 hm2) ⟨12761, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135755

namespace Row135756
local instance : Fact (Nat.Prime 136811) := ⟨Elkies28.K28R063.datum145.prime⟩
noncomputable def split : SplitData 136811 where
  t0 := Elkies28.K28R063.datum145.translatedRoot
  t1 := Elkies28.K28R063.datum146.translatedRoot
  t2 := Elkies28.K28R063.datum147.translatedRoot
  exponent := Elkies28.K28R063.datum145.exponent
  root0 := Elkies28.K28R063.datum145.root
  root1 := Elkies28.K28R063.datum146.root
  root2 := Elkies28.K28R063.datum147.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135756)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12762, by decide⟩ ⟨12763, by decide⟩ ⟨12764, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135756) = [(12762, 2), (12763, 2), (12764, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum145 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum146 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum147 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R063.datum145 (mem063 Elkies28.K28R063.datum145 hm0) ⟨12762, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R063.datum146 (mem063 Elkies28.K28R063.datum146 hm1) ⟨12763, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R063.datum147 (mem063 Elkies28.K28R063.datum147 hm2) ⟨12764, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135756

namespace Row135757
local instance : Fact (Nat.Prime 136813) := ⟨Elkies28.K28R063.datum148.prime⟩
noncomputable def split : SplitData 136813 where
  t0 := Elkies28.K28R063.datum148.translatedRoot
  t1 := Elkies28.K28R063.datum149.translatedRoot
  t2 := Elkies28.K28R063.datum150.translatedRoot
  exponent := Elkies28.K28R063.datum148.exponent
  root0 := Elkies28.K28R063.datum148.root
  root1 := Elkies28.K28R063.datum149.root
  root2 := Elkies28.K28R063.datum150.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135757)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12765, by decide⟩ ⟨12766, by decide⟩ ⟨12767, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135757) = [(12765, 2), (12766, 2), (12767, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum148 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum149 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum150 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R063.datum148 (mem063 Elkies28.K28R063.datum148 hm0) ⟨12765, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R063.datum149 (mem063 Elkies28.K28R063.datum149 hm1) ⟨12766, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R063.datum150 (mem063 Elkies28.K28R063.datum150 hm2) ⟨12767, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135757

namespace Row135758
local instance : Fact (Nat.Prime 136883) := ⟨Elkies28.K28R063.datum154.prime⟩
noncomputable def split : SplitData 136883 where
  t0 := Elkies28.K28R063.datum154.translatedRoot
  t1 := Elkies28.K28R063.datum155.translatedRoot
  t2 := Elkies28.K28R063.datum156.translatedRoot
  exponent := Elkies28.K28R063.datum154.exponent
  root0 := Elkies28.K28R063.datum154.root
  root1 := Elkies28.K28R063.datum155.root
  root2 := Elkies28.K28R063.datum156.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135758)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12771, by decide⟩ ⟨12772, by decide⟩ ⟨12773, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135758) = [(12771, 2), (12772, 2), (12773, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum154 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum155 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum156 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R063.datum154 (mem063 Elkies28.K28R063.datum154 hm0) ⟨12771, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R063.datum155 (mem063 Elkies28.K28R063.datum155 hm1) ⟨12772, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R063.datum156 (mem063 Elkies28.K28R063.datum156 hm2) ⟨12773, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135758

namespace Row135759
local instance : Fact (Nat.Prime 136963) := ⟨Elkies28.K28R063.datum160.prime⟩
noncomputable def split : SplitData 136963 where
  t0 := Elkies28.K28R063.datum160.translatedRoot
  t1 := Elkies28.K28R063.datum161.translatedRoot
  t2 := Elkies28.K28R063.datum162.translatedRoot
  exponent := Elkies28.K28R063.datum160.exponent
  root0 := Elkies28.K28R063.datum160.root
  root1 := Elkies28.K28R063.datum161.root
  root2 := Elkies28.K28R063.datum162.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135759)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12777, by decide⟩ ⟨12778, by decide⟩ ⟨12779, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135759) = [(12777, 2), (12778, 2), (12779, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum160 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum161 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum162 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R063.datum160 (mem063 Elkies28.K28R063.datum160 hm0) ⟨12777, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R063.datum161 (mem063 Elkies28.K28R063.datum161 hm1) ⟨12778, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R063.datum162 (mem063 Elkies28.K28R063.datum162 hm2) ⟨12779, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135759

namespace Row135760
local instance : Fact (Nat.Prime 136987) := ⟨Elkies28.K28R063.datum165.prime⟩
noncomputable def split : SplitData 136987 where
  t0 := Elkies28.K28R063.datum165.translatedRoot
  t1 := Elkies28.K28R063.datum166.translatedRoot
  t2 := Elkies28.K28R063.datum167.translatedRoot
  exponent := Elkies28.K28R063.datum165.exponent
  root0 := Elkies28.K28R063.datum165.root
  root1 := Elkies28.K28R063.datum166.root
  root2 := Elkies28.K28R063.datum167.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135760)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12782, by decide⟩ ⟨12783, by decide⟩ ⟨12784, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135760) = [(12782, 2), (12783, 2), (12784, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum165 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum166 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum167 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R063.datum165 (mem063 Elkies28.K28R063.datum165 hm0) ⟨12782, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R063.datum166 (mem063 Elkies28.K28R063.datum166 hm1) ⟨12783, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R063.datum167 (mem063 Elkies28.K28R063.datum167 hm2) ⟨12784, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135760

namespace Row135761
local instance : Fact (Nat.Prime 136993) := ⟨Elkies28.K28R063.datum169.prime⟩
noncomputable def split : SplitData 136993 where
  t0 := Elkies28.K28R063.datum169.translatedRoot
  t1 := Elkies28.K28R063.datum170.translatedRoot
  t2 := Elkies28.K28R063.datum171.translatedRoot
  exponent := Elkies28.K28R063.datum169.exponent
  root0 := Elkies28.K28R063.datum169.root
  root1 := Elkies28.K28R063.datum170.root
  root2 := Elkies28.K28R063.datum171.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135761)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12786, by decide⟩ ⟨12787, by decide⟩ ⟨12788, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135761) = [(12786, 2), (12787, 2), (12788, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum169 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum170 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum171 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R063.datum169 (mem063 Elkies28.K28R063.datum169 hm0) ⟨12786, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R063.datum170 (mem063 Elkies28.K28R063.datum170 hm1) ⟨12787, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R063.datum171 (mem063 Elkies28.K28R063.datum171 hm2) ⟨12788, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135761

namespace Row135762
local instance : Fact (Nat.Prime 137131) := ⟨Elkies28.K28R063.datum177.prime⟩
noncomputable def split : SplitData 137131 where
  t0 := Elkies28.K28R063.datum177.translatedRoot
  t1 := Elkies28.K28R063.datum178.translatedRoot
  t2 := Elkies28.K28R063.datum179.translatedRoot
  exponent := Elkies28.K28R063.datum177.exponent
  root0 := Elkies28.K28R063.datum177.root
  root1 := Elkies28.K28R063.datum178.root
  root2 := Elkies28.K28R063.datum179.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135762)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12794, by decide⟩ ⟨12795, by decide⟩ ⟨12796, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135762) = [(12794, 2), (12795, 2), (12796, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum177 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum178 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum179 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R063.datum177 (mem063 Elkies28.K28R063.datum177 hm0) ⟨12794, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R063.datum178 (mem063 Elkies28.K28R063.datum178 hm1) ⟨12795, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R063.datum179 (mem063 Elkies28.K28R063.datum179 hm2) ⟨12796, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135762

namespace Row135763
local instance : Fact (Nat.Prime 137143) := ⟨Elkies28.K28R063.datum180.prime⟩
noncomputable def split : SplitData 137143 where
  t0 := Elkies28.K28R063.datum180.translatedRoot
  t1 := Elkies28.K28R063.datum181.translatedRoot
  t2 := Elkies28.K28R063.datum182.translatedRoot
  exponent := Elkies28.K28R063.datum180.exponent
  root0 := Elkies28.K28R063.datum180.root
  root1 := Elkies28.K28R063.datum181.root
  root2 := Elkies28.K28R063.datum182.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135763)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12797, by decide⟩ ⟨12798, by decide⟩ ⟨12799, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135763) = [(12797, 2), (12798, 2), (12799, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum180 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum181 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum182 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R063.datum180 (mem063 Elkies28.K28R063.datum180 hm0) ⟨12797, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R063.datum181 (mem063 Elkies28.K28R063.datum181 hm1) ⟨12798, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R063.datum182 (mem063 Elkies28.K28R063.datum182 hm2) ⟨12799, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135763

namespace Row135764
local instance : Fact (Nat.Prime 137177) := ⟨Elkies28.K28R063.datum185.prime⟩
noncomputable def split : SplitData 137177 where
  t0 := Elkies28.K28R063.datum185.translatedRoot
  t1 := Elkies28.K28R063.datum186.translatedRoot
  t2 := Elkies28.K28R063.datum187.translatedRoot
  exponent := Elkies28.K28R063.datum185.exponent
  root0 := Elkies28.K28R063.datum185.root
  root1 := Elkies28.K28R063.datum186.root
  root2 := Elkies28.K28R063.datum187.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135764)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12802, by decide⟩ ⟨12803, by decide⟩ ⟨12804, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135764) = [(12802, 2), (12803, 2), (12804, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum185 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum186 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum187 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R063.datum185 (mem064 Elkies28.K28R063.datum185 hm0) ⟨12802, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R063.datum186 (mem064 Elkies28.K28R063.datum186 hm1) ⟨12803, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R063.datum187 (mem064 Elkies28.K28R063.datum187 hm2) ⟨12804, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135764

namespace Row135765
local instance : Fact (Nat.Prime 137209) := ⟨Elkies28.K28R063.datum191.prime⟩
noncomputable def split : SplitData 137209 where
  t0 := Elkies28.K28R063.datum191.translatedRoot
  t1 := Elkies28.K28R063.datum192.translatedRoot
  t2 := Elkies28.K28R063.datum193.translatedRoot
  exponent := Elkies28.K28R063.datum191.exponent
  root0 := Elkies28.K28R063.datum191.root
  root1 := Elkies28.K28R063.datum192.root
  root2 := Elkies28.K28R063.datum193.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135765)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12808, by decide⟩ ⟨12809, by decide⟩ ⟨12810, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135765) = [(12808, 2), (12809, 2), (12810, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum191 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum192 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum193 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R063.datum191 (mem064 Elkies28.K28R063.datum191 hm0) ⟨12808, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R063.datum192 (mem064 Elkies28.K28R063.datum192 hm1) ⟨12809, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R063.datum193 (mem064 Elkies28.K28R063.datum193 hm2) ⟨12810, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135765

namespace Row135766
local instance : Fact (Nat.Prime 137537) := ⟨Elkies28.K28R064.datum008.prime⟩
noncomputable def split : SplitData 137537 where
  t0 := Elkies28.K28R064.datum008.translatedRoot
  t1 := Elkies28.K28R064.datum009.translatedRoot
  t2 := Elkies28.K28R064.datum010.translatedRoot
  exponent := Elkies28.K28R064.datum008.exponent
  root0 := Elkies28.K28R064.datum008.root
  root1 := Elkies28.K28R064.datum009.root
  root2 := Elkies28.K28R064.datum010.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135766)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12825, by decide⟩ ⟨12826, by decide⟩ ⟨12827, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135766) = [(12825, 2), (12826, 2), (12827, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum008 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum009 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum010 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R064.datum008 (mem064 Elkies28.K28R064.datum008 hm0) ⟨12825, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R064.datum009 (mem064 Elkies28.K28R064.datum009 hm1) ⟨12826, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R064.datum010 (mem064 Elkies28.K28R064.datum010 hm2) ⟨12827, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135766

namespace Row135767
local instance : Fact (Nat.Prime 137567) := ⟨Elkies28.K28R064.datum011.prime⟩
noncomputable def split : SplitData 137567 where
  t0 := Elkies28.K28R064.datum011.translatedRoot
  t1 := Elkies28.K28R064.datum012.translatedRoot
  t2 := Elkies28.K28R064.datum013.translatedRoot
  exponent := Elkies28.K28R064.datum011.exponent
  root0 := Elkies28.K28R064.datum011.root
  root1 := Elkies28.K28R064.datum012.root
  root2 := Elkies28.K28R064.datum013.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135767)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12828, by decide⟩ ⟨12829, by decide⟩ ⟨12830, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135767) = [(12828, 2), (12829, 2), (12830, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum011 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum012 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum013 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R064.datum011 (mem064 Elkies28.K28R064.datum011 hm0) ⟨12828, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R064.datum012 (mem064 Elkies28.K28R064.datum012 hm1) ⟨12829, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R064.datum013 (mem064 Elkies28.K28R064.datum013 hm2) ⟨12830, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135767

namespace Row135768
local instance : Fact (Nat.Prime 137633) := ⟨Elkies28.K28R064.datum016.prime⟩
noncomputable def split : SplitData 137633 where
  t0 := Elkies28.K28R064.datum016.translatedRoot
  t1 := Elkies28.K28R064.datum017.translatedRoot
  t2 := Elkies28.K28R064.datum018.translatedRoot
  exponent := Elkies28.K28R064.datum016.exponent
  root0 := Elkies28.K28R064.datum016.root
  root1 := Elkies28.K28R064.datum017.root
  root2 := Elkies28.K28R064.datum018.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135768)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12833, by decide⟩ ⟨12834, by decide⟩ ⟨12835, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135768) = [(12833, 2), (12834, 2), (12835, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum016 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum017 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum018 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R064.datum016 (mem064 Elkies28.K28R064.datum016 hm0) ⟨12833, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R064.datum017 (mem064 Elkies28.K28R064.datum017 hm1) ⟨12834, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R064.datum018 (mem064 Elkies28.K28R064.datum018 hm2) ⟨12835, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135768

namespace Row135769
local instance : Fact (Nat.Prime 137639) := ⟨Elkies28.K28R064.datum019.prime⟩
noncomputable def split : SplitData 137639 where
  t0 := Elkies28.K28R064.datum019.translatedRoot
  t1 := Elkies28.K28R064.datum020.translatedRoot
  t2 := Elkies28.K28R064.datum021.translatedRoot
  exponent := Elkies28.K28R064.datum019.exponent
  root0 := Elkies28.K28R064.datum019.root
  root1 := Elkies28.K28R064.datum020.root
  root2 := Elkies28.K28R064.datum021.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135769)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12836, by decide⟩ ⟨12837, by decide⟩ ⟨12838, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135769) = [(12836, 2), (12837, 2), (12838, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum019 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum020 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum021 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R064.datum019 (mem064 Elkies28.K28R064.datum019 hm0) ⟨12836, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R064.datum020 (mem064 Elkies28.K28R064.datum020 hm1) ⟨12837, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R064.datum021 (mem064 Elkies28.K28R064.datum021 hm2) ⟨12838, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135769

namespace Row135770
local instance : Fact (Nat.Prime 137699) := ⟨Elkies28.K28R064.datum023.prime⟩
noncomputable def split : SplitData 137699 where
  t0 := Elkies28.K28R064.datum023.translatedRoot
  t1 := Elkies28.K28R064.datum024.translatedRoot
  t2 := Elkies28.K28R064.datum025.translatedRoot
  exponent := Elkies28.K28R064.datum023.exponent
  root0 := Elkies28.K28R064.datum023.root
  root1 := Elkies28.K28R064.datum024.root
  root2 := Elkies28.K28R064.datum025.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135770)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12840, by decide⟩ ⟨12841, by decide⟩ ⟨12842, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135770) = [(12840, 2), (12841, 2), (12842, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum023 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum024 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum025 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R064.datum023 (mem064 Elkies28.K28R064.datum023 hm0) ⟨12840, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R064.datum024 (mem064 Elkies28.K28R064.datum024 hm1) ⟨12841, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R064.datum025 (mem064 Elkies28.K28R064.datum025 hm2) ⟨12842, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135770

namespace Row135771
local instance : Fact (Nat.Prime 137737) := ⟨Elkies28.K28R064.datum027.prime⟩
noncomputable def split : SplitData 137737 where
  t0 := Elkies28.K28R064.datum027.translatedRoot
  t1 := Elkies28.K28R064.datum028.translatedRoot
  t2 := Elkies28.K28R064.datum029.translatedRoot
  exponent := Elkies28.K28R064.datum027.exponent
  root0 := Elkies28.K28R064.datum027.root
  root1 := Elkies28.K28R064.datum028.root
  root2 := Elkies28.K28R064.datum029.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135771)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12844, by decide⟩ ⟨12845, by decide⟩ ⟨12846, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135771) = [(12844, 2), (12845, 2), (12846, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum027 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum028 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum029 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R064.datum027 (mem064 Elkies28.K28R064.datum027 hm0) ⟨12844, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R064.datum028 (mem064 Elkies28.K28R064.datum028 hm1) ⟨12845, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R064.datum029 (mem064 Elkies28.K28R064.datum029 hm2) ⟨12846, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135771

namespace Row135772
local instance : Fact (Nat.Prime 137791) := ⟨Elkies28.K28R064.datum032.prime⟩
noncomputable def split : SplitData 137791 where
  t0 := Elkies28.K28R064.datum032.translatedRoot
  t1 := Elkies28.K28R064.datum033.translatedRoot
  t2 := Elkies28.K28R064.datum034.translatedRoot
  exponent := Elkies28.K28R064.datum032.exponent
  root0 := Elkies28.K28R064.datum032.root
  root1 := Elkies28.K28R064.datum033.root
  root2 := Elkies28.K28R064.datum034.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135772)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12849, by decide⟩ ⟨12850, by decide⟩ ⟨12851, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135772) = [(12849, 2), (12850, 2), (12851, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum032 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum033 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum034 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R064.datum032 (mem064 Elkies28.K28R064.datum032 hm0) ⟨12849, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R064.datum033 (mem064 Elkies28.K28R064.datum033 hm1) ⟨12850, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R064.datum034 (mem064 Elkies28.K28R064.datum034 hm2) ⟨12851, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135772

namespace Row135773
local instance : Fact (Nat.Prime 137867) := ⟨Elkies28.K28R064.datum036.prime⟩
noncomputable def split : SplitData 137867 where
  t0 := Elkies28.K28R064.datum036.translatedRoot
  t1 := Elkies28.K28R064.datum037.translatedRoot
  t2 := Elkies28.K28R064.datum038.translatedRoot
  exponent := Elkies28.K28R064.datum036.exponent
  root0 := Elkies28.K28R064.datum036.root
  root1 := Elkies28.K28R064.datum037.root
  root2 := Elkies28.K28R064.datum038.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135773)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12853, by decide⟩ ⟨12854, by decide⟩ ⟨12855, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135773) = [(12853, 2), (12854, 2), (12855, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum036 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum037 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum038 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R064.datum036 (mem064 Elkies28.K28R064.datum036 hm0) ⟨12853, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R064.datum037 (mem064 Elkies28.K28R064.datum037 hm1) ⟨12854, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R064.datum038 (mem064 Elkies28.K28R064.datum038 hm2) ⟨12855, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135773

namespace Row135774
local instance : Fact (Nat.Prime 137869) := ⟨Elkies28.K28R064.datum039.prime⟩
noncomputable def split : SplitData 137869 where
  t0 := Elkies28.K28R064.datum039.translatedRoot
  t1 := Elkies28.K28R064.datum040.translatedRoot
  t2 := Elkies28.K28R064.datum041.translatedRoot
  exponent := Elkies28.K28R064.datum039.exponent
  root0 := Elkies28.K28R064.datum039.root
  root1 := Elkies28.K28R064.datum040.root
  root2 := Elkies28.K28R064.datum041.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135774)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12856, by decide⟩ ⟨12857, by decide⟩ ⟨12858, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135774) = [(12856, 2), (12857, 2), (12858, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum039 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum040 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum041 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R064.datum039 (mem064 Elkies28.K28R064.datum039 hm0) ⟨12856, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R064.datum040 (mem064 Elkies28.K28R064.datum040 hm1) ⟨12857, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R064.datum041 (mem064 Elkies28.K28R064.datum041 hm2) ⟨12858, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135774

namespace Row135775
local instance : Fact (Nat.Prime 138071) := ⟨Elkies28.K28R064.datum050.prime⟩
noncomputable def split : SplitData 138071 where
  t0 := Elkies28.K28R064.datum050.translatedRoot
  t1 := Elkies28.K28R064.datum051.translatedRoot
  t2 := Elkies28.K28R064.datum052.translatedRoot
  exponent := Elkies28.K28R064.datum050.exponent
  root0 := Elkies28.K28R064.datum050.root
  root1 := Elkies28.K28R064.datum051.root
  root2 := Elkies28.K28R064.datum052.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135775)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12867, by decide⟩ ⟨12868, by decide⟩ ⟨12869, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135775) = [(12867, 2), (12868, 2), (12869, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum050 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum051 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum052 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R064.datum050 (mem064 Elkies28.K28R064.datum050 hm0) ⟨12867, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R064.datum051 (mem064 Elkies28.K28R064.datum051 hm1) ⟨12868, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R064.datum052 (mem064 Elkies28.K28R064.datum052 hm2) ⟨12869, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135775

namespace Row135776
local instance : Fact (Nat.Prime 138079) := ⟨Elkies28.K28R064.datum054.prime⟩
noncomputable def split : SplitData 138079 where
  t0 := Elkies28.K28R064.datum054.translatedRoot
  t1 := Elkies28.K28R064.datum055.translatedRoot
  t2 := Elkies28.K28R064.datum056.translatedRoot
  exponent := Elkies28.K28R064.datum054.exponent
  root0 := Elkies28.K28R064.datum054.root
  root1 := Elkies28.K28R064.datum055.root
  root2 := Elkies28.K28R064.datum056.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135776)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12871, by decide⟩ ⟨12872, by decide⟩ ⟨12873, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135776) = [(12871, 2), (12872, 2), (12873, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum054 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum055 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum056 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R064.datum054 (mem064 Elkies28.K28R064.datum054 hm0) ⟨12871, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R064.datum055 (mem064 Elkies28.K28R064.datum055 hm1) ⟨12872, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R064.datum056 (mem064 Elkies28.K28R064.datum056 hm2) ⟨12873, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135776

namespace Row135777
local instance : Fact (Nat.Prime 138179) := ⟨Elkies28.K28R064.datum060.prime⟩
noncomputable def split : SplitData 138179 where
  t0 := Elkies28.K28R064.datum060.translatedRoot
  t1 := Elkies28.K28R064.datum061.translatedRoot
  t2 := Elkies28.K28R064.datum062.translatedRoot
  exponent := Elkies28.K28R064.datum060.exponent
  root0 := Elkies28.K28R064.datum060.root
  root1 := Elkies28.K28R064.datum061.root
  root2 := Elkies28.K28R064.datum062.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135777)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12877, by decide⟩ ⟨12878, by decide⟩ ⟨12879, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135777) = [(12877, 2), (12878, 2), (12879, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum060 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum061 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum062 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R064.datum060 (mem064 Elkies28.K28R064.datum060 hm0) ⟨12877, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R064.datum061 (mem064 Elkies28.K28R064.datum061 hm1) ⟨12878, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R064.datum062 (mem064 Elkies28.K28R064.datum062 hm2) ⟨12879, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135777

namespace Row135778
local instance : Fact (Nat.Prime 138191) := ⟨Elkies28.K28R064.datum064.prime⟩
noncomputable def split : SplitData 138191 where
  t0 := Elkies28.K28R064.datum064.translatedRoot
  t1 := Elkies28.K28R064.datum065.translatedRoot
  t2 := Elkies28.K28R064.datum066.translatedRoot
  exponent := Elkies28.K28R064.datum064.exponent
  root0 := Elkies28.K28R064.datum064.root
  root1 := Elkies28.K28R064.datum065.root
  root2 := Elkies28.K28R064.datum066.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135778)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12881, by decide⟩ ⟨12882, by decide⟩ ⟨12883, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135778) = [(12881, 2), (12882, 2), (12883, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum064 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum065 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum066 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R064.datum064 (mem064 Elkies28.K28R064.datum064 hm0) ⟨12881, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R064.datum065 (mem064 Elkies28.K28R064.datum065 hm1) ⟨12882, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R064.datum066 (mem064 Elkies28.K28R064.datum066 hm2) ⟨12883, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135778

namespace Row135779
local instance : Fact (Nat.Prime 138451) := ⟨Elkies28.K28R064.datum082.prime⟩
noncomputable def split : SplitData 138451 where
  t0 := Elkies28.K28R064.datum082.translatedRoot
  t1 := Elkies28.K28R064.datum083.translatedRoot
  t2 := Elkies28.K28R064.datum084.translatedRoot
  exponent := Elkies28.K28R064.datum082.exponent
  root0 := Elkies28.K28R064.datum082.root
  root1 := Elkies28.K28R064.datum083.root
  root2 := Elkies28.K28R064.datum084.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135779)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12899, by decide⟩ ⟨12900, by decide⟩ ⟨12901, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135779) = [(12899, 2), (12900, 2), (12901, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum082 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum083 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum084 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R064.datum082 (mem064 Elkies28.K28R064.datum082 hm0) ⟨12899, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R064.datum083 (mem064 Elkies28.K28R064.datum083 hm1) ⟨12900, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R064.datum084 (mem064 Elkies28.K28R064.datum084 hm2) ⟨12901, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135779

namespace Row135780
local instance : Fact (Nat.Prime 138469) := ⟨Elkies28.K28R064.datum085.prime⟩
noncomputable def split : SplitData 138469 where
  t0 := Elkies28.K28R064.datum085.translatedRoot
  t1 := Elkies28.K28R064.datum086.translatedRoot
  t2 := Elkies28.K28R064.datum087.translatedRoot
  exponent := Elkies28.K28R064.datum085.exponent
  root0 := Elkies28.K28R064.datum085.root
  root1 := Elkies28.K28R064.datum086.root
  root2 := Elkies28.K28R064.datum087.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135780)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12902, by decide⟩ ⟨12903, by decide⟩ ⟨12904, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135780) = [(12902, 2), (12903, 2), (12904, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum085 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum086 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum087 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R064.datum085 (mem064 Elkies28.K28R064.datum085 hm0) ⟨12902, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R064.datum086 (mem064 Elkies28.K28R064.datum086 hm1) ⟨12903, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R064.datum087 (mem064 Elkies28.K28R064.datum087 hm2) ⟨12904, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135780

namespace Row135781
local instance : Fact (Nat.Prime 138511) := ⟨Elkies28.K28R064.datum090.prime⟩
noncomputable def split : SplitData 138511 where
  t0 := Elkies28.K28R064.datum090.translatedRoot
  t1 := Elkies28.K28R064.datum091.translatedRoot
  t2 := Elkies28.K28R064.datum092.translatedRoot
  exponent := Elkies28.K28R064.datum090.exponent
  root0 := Elkies28.K28R064.datum090.root
  root1 := Elkies28.K28R064.datum091.root
  root2 := Elkies28.K28R064.datum092.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135781)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12907, by decide⟩ ⟨12908, by decide⟩ ⟨12909, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135781) = [(12907, 2), (12908, 2), (12909, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum090 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum091 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum092 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R064.datum090 (mem064 Elkies28.K28R064.datum090 hm0) ⟨12907, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R064.datum091 (mem064 Elkies28.K28R064.datum091 hm1) ⟨12908, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R064.datum092 (mem064 Elkies28.K28R064.datum092 hm2) ⟨12909, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135781

namespace Row135782
local instance : Fact (Nat.Prime 138547) := ⟨Elkies28.K28R064.datum094.prime⟩
noncomputable def split : SplitData 138547 where
  t0 := Elkies28.K28R064.datum094.translatedRoot
  t1 := Elkies28.K28R064.datum095.translatedRoot
  t2 := Elkies28.K28R064.datum096.translatedRoot
  exponent := Elkies28.K28R064.datum094.exponent
  root0 := Elkies28.K28R064.datum094.root
  root1 := Elkies28.K28R064.datum095.root
  root2 := Elkies28.K28R064.datum096.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135782)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12911, by decide⟩ ⟨12912, by decide⟩ ⟨12913, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135782) = [(12911, 2), (12912, 2), (12913, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum094 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum095 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum096 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R064.datum094 (mem064 Elkies28.K28R064.datum094 hm0) ⟨12911, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R064.datum095 (mem064 Elkies28.K28R064.datum095 hm1) ⟨12912, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R064.datum096 (mem064 Elkies28.K28R064.datum096 hm2) ⟨12913, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135782

namespace Row135783
local instance : Fact (Nat.Prime 138563) := ⟨Elkies28.K28R064.datum098.prime⟩
noncomputable def split : SplitData 138563 where
  t0 := Elkies28.K28R064.datum098.translatedRoot
  t1 := Elkies28.K28R064.datum099.translatedRoot
  t2 := Elkies28.K28R064.datum100.translatedRoot
  exponent := Elkies28.K28R064.datum098.exponent
  root0 := Elkies28.K28R064.datum098.root
  root1 := Elkies28.K28R064.datum099.root
  root2 := Elkies28.K28R064.datum100.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135783)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12915, by decide⟩ ⟨12916, by decide⟩ ⟨12917, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135783) = [(12915, 2), (12916, 2), (12917, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum098 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum099 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum100 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R064.datum098 (mem064 Elkies28.K28R064.datum098 hm0) ⟨12915, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R064.datum099 (mem064 Elkies28.K28R064.datum099 hm1) ⟨12916, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R064.datum100 (mem064 Elkies28.K28R064.datum100 hm2) ⟨12917, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135783

namespace Row135784
local instance : Fact (Nat.Prime 138683) := ⟨Elkies28.K28R064.datum109.prime⟩
noncomputable def split : SplitData 138683 where
  t0 := Elkies28.K28R064.datum109.translatedRoot
  t1 := Elkies28.K28R064.datum110.translatedRoot
  t2 := Elkies28.K28R064.datum111.translatedRoot
  exponent := Elkies28.K28R064.datum109.exponent
  root0 := Elkies28.K28R064.datum109.root
  root1 := Elkies28.K28R064.datum110.root
  root2 := Elkies28.K28R064.datum111.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135784)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12926, by decide⟩ ⟨12927, by decide⟩ ⟨12928, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135784) = [(12926, 2), (12927, 2), (12928, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum109 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum110 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum111 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R064.datum109 (mem064 Elkies28.K28R064.datum109 hm0) ⟨12926, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R064.datum110 (mem064 Elkies28.K28R064.datum110 hm1) ⟨12927, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R064.datum111 (mem064 Elkies28.K28R064.datum111 hm2) ⟨12928, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135784

namespace Row135785
local instance : Fact (Nat.Prime 138727) := ⟨Elkies28.K28R064.datum112.prime⟩
noncomputable def split : SplitData 138727 where
  t0 := Elkies28.K28R064.datum112.translatedRoot
  t1 := Elkies28.K28R064.datum113.translatedRoot
  t2 := Elkies28.K28R064.datum114.translatedRoot
  exponent := Elkies28.K28R064.datum112.exponent
  root0 := Elkies28.K28R064.datum112.root
  root1 := Elkies28.K28R064.datum113.root
  root2 := Elkies28.K28R064.datum114.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135785)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12929, by decide⟩ ⟨12930, by decide⟩ ⟨12931, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135785) = [(12929, 2), (12930, 2), (12931, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum112 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum113 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum114 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R064.datum112 (mem064 Elkies28.K28R064.datum112 hm0) ⟨12929, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R064.datum113 (mem064 Elkies28.K28R064.datum113 hm1) ⟨12930, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R064.datum114 (mem064 Elkies28.K28R064.datum114 hm2) ⟨12931, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135785

namespace Row135786
local instance : Fact (Nat.Prime 138739) := ⟨Elkies28.K28R064.datum115.prime⟩
noncomputable def split : SplitData 138739 where
  t0 := Elkies28.K28R064.datum115.translatedRoot
  t1 := Elkies28.K28R064.datum116.translatedRoot
  t2 := Elkies28.K28R064.datum117.translatedRoot
  exponent := Elkies28.K28R064.datum115.exponent
  root0 := Elkies28.K28R064.datum115.root
  root1 := Elkies28.K28R064.datum116.root
  root2 := Elkies28.K28R064.datum117.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135786)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12932, by decide⟩ ⟨12933, by decide⟩ ⟨12934, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135786) = [(12932, 2), (12933, 2), (12934, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum115 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum116 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum117 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R064.datum115 (mem064 Elkies28.K28R064.datum115 hm0) ⟨12932, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R064.datum116 (mem064 Elkies28.K28R064.datum116 hm1) ⟨12933, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R064.datum117 (mem064 Elkies28.K28R064.datum117 hm2) ⟨12934, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135786

namespace Row135787
local instance : Fact (Nat.Prime 138883) := ⟨Elkies28.K28R064.datum124.prime⟩
noncomputable def split : SplitData 138883 where
  t0 := Elkies28.K28R064.datum124.translatedRoot
  t1 := Elkies28.K28R064.datum125.translatedRoot
  t2 := Elkies28.K28R064.datum126.translatedRoot
  exponent := Elkies28.K28R064.datum124.exponent
  root0 := Elkies28.K28R064.datum124.root
  root1 := Elkies28.K28R064.datum125.root
  root2 := Elkies28.K28R064.datum126.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135787)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12941, by decide⟩ ⟨12942, by decide⟩ ⟨12943, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135787) = [(12941, 2), (12942, 2), (12943, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum124 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum125 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum126 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R064.datum124 (mem064 Elkies28.K28R064.datum124 hm0) ⟨12941, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R064.datum125 (mem064 Elkies28.K28R064.datum125 hm1) ⟨12942, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R064.datum126 (mem064 Elkies28.K28R064.datum126 hm2) ⟨12943, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135787

namespace Row135788
local instance : Fact (Nat.Prime 138893) := ⟨Elkies28.K28R064.datum127.prime⟩
noncomputable def split : SplitData 138893 where
  t0 := Elkies28.K28R064.datum127.translatedRoot
  t1 := Elkies28.K28R064.datum128.translatedRoot
  t2 := Elkies28.K28R064.datum129.translatedRoot
  exponent := Elkies28.K28R064.datum127.exponent
  root0 := Elkies28.K28R064.datum127.root
  root1 := Elkies28.K28R064.datum128.root
  root2 := Elkies28.K28R064.datum129.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135788)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12944, by decide⟩ ⟨12945, by decide⟩ ⟨12946, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135788) = [(12944, 2), (12945, 2), (12946, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum127 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum128 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum129 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R064.datum127 (mem064 Elkies28.K28R064.datum127 hm0) ⟨12944, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R064.datum128 (mem064 Elkies28.K28R064.datum128 hm1) ⟨12945, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R064.datum129 (mem064 Elkies28.K28R064.datum129 hm2) ⟨12946, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135788

namespace Row135789
local instance : Fact (Nat.Prime 138899) := ⟨Elkies28.K28R064.datum130.prime⟩
noncomputable def split : SplitData 138899 where
  t0 := Elkies28.K28R064.datum130.translatedRoot
  t1 := Elkies28.K28R064.datum131.translatedRoot
  t2 := Elkies28.K28R064.datum132.translatedRoot
  exponent := Elkies28.K28R064.datum130.exponent
  root0 := Elkies28.K28R064.datum130.root
  root1 := Elkies28.K28R064.datum131.root
  root2 := Elkies28.K28R064.datum132.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135789)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12947, by decide⟩ ⟨12948, by decide⟩ ⟨12949, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135789) = [(12947, 2), (12948, 2), (12949, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum130 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum131 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum132 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R064.datum130 (mem064 Elkies28.K28R064.datum130 hm0) ⟨12947, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R064.datum131 (mem064 Elkies28.K28R064.datum131 hm1) ⟨12948, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R064.datum132 (mem064 Elkies28.K28R064.datum132 hm2) ⟨12949, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135789

namespace Row135790
local instance : Fact (Nat.Prime 138923) := ⟨Elkies28.K28R064.datum134.prime⟩
noncomputable def split : SplitData 138923 where
  t0 := Elkies28.K28R064.datum134.translatedRoot
  t1 := Elkies28.K28R064.datum135.translatedRoot
  t2 := Elkies28.K28R064.datum136.translatedRoot
  exponent := Elkies28.K28R064.datum134.exponent
  root0 := Elkies28.K28R064.datum134.root
  root1 := Elkies28.K28R064.datum135.root
  root2 := Elkies28.K28R064.datum136.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135790)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12951, by decide⟩ ⟨12952, by decide⟩ ⟨12953, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135790) = [(12951, 2), (12952, 2), (12953, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum134 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum135 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum136 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R064.datum134 (mem064 Elkies28.K28R064.datum134 hm0) ⟨12951, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R064.datum135 (mem064 Elkies28.K28R064.datum135 hm1) ⟨12952, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R064.datum136 (mem064 Elkies28.K28R064.datum136 hm2) ⟨12953, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135790

namespace Row135791
local instance : Fact (Nat.Prime 138937) := ⟨Elkies28.K28R064.datum137.prime⟩
noncomputable def split : SplitData 138937 where
  t0 := Elkies28.K28R064.datum137.translatedRoot
  t1 := Elkies28.K28R064.datum138.translatedRoot
  t2 := Elkies28.K28R064.datum139.translatedRoot
  exponent := Elkies28.K28R064.datum137.exponent
  root0 := Elkies28.K28R064.datum137.root
  root1 := Elkies28.K28R064.datum138.root
  root2 := Elkies28.K28R064.datum139.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135791)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12954, by decide⟩ ⟨12955, by decide⟩ ⟨12956, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135791) = [(12954, 2), (12955, 2), (12956, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum137 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum138 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum139 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R064.datum137 (mem064 Elkies28.K28R064.datum137 hm0) ⟨12954, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R064.datum138 (mem064 Elkies28.K28R064.datum138 hm1) ⟨12955, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R064.datum139 (mem064 Elkies28.K28R064.datum139 hm2) ⟨12956, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135791

namespace Row135792
local instance : Fact (Nat.Prime 138959) := ⟨Elkies28.K28R064.datum140.prime⟩
noncomputable def split : SplitData 138959 where
  t0 := Elkies28.K28R064.datum140.translatedRoot
  t1 := Elkies28.K28R064.datum141.translatedRoot
  t2 := Elkies28.K28R064.datum142.translatedRoot
  exponent := Elkies28.K28R064.datum140.exponent
  root0 := Elkies28.K28R064.datum140.root
  root1 := Elkies28.K28R064.datum141.root
  root2 := Elkies28.K28R064.datum142.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135792)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12957, by decide⟩ ⟨12958, by decide⟩ ⟨12959, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135792) = [(12957, 2), (12958, 2), (12959, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum140 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum141 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum142 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R064.datum140 (mem064 Elkies28.K28R064.datum140 hm0) ⟨12957, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R064.datum141 (mem064 Elkies28.K28R064.datum141 hm1) ⟨12958, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R064.datum142 (mem064 Elkies28.K28R064.datum142 hm2) ⟨12959, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135792

namespace Row135793
local instance : Fact (Nat.Prime 139091) := ⟨Elkies28.K28R064.datum144.prime⟩
noncomputable def split : SplitData 139091 where
  t0 := Elkies28.K28R064.datum144.translatedRoot
  t1 := Elkies28.K28R064.datum145.translatedRoot
  t2 := Elkies28.K28R064.datum146.translatedRoot
  exponent := Elkies28.K28R064.datum144.exponent
  root0 := Elkies28.K28R064.datum144.root
  root1 := Elkies28.K28R064.datum145.root
  root2 := Elkies28.K28R064.datum146.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135793)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12961, by decide⟩ ⟨12962, by decide⟩ ⟨12963, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135793) = [(12961, 2), (12962, 2), (12963, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum144 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum145 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum146 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R064.datum144 (mem064 Elkies28.K28R064.datum144 hm0) ⟨12961, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R064.datum145 (mem064 Elkies28.K28R064.datum145 hm1) ⟨12962, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R064.datum146 (mem064 Elkies28.K28R064.datum146 hm2) ⟨12963, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135793

namespace Row135794
local instance : Fact (Nat.Prime 139169) := ⟨Elkies28.K28R064.datum149.prime⟩
noncomputable def split : SplitData 139169 where
  t0 := Elkies28.K28R064.datum149.translatedRoot
  t1 := Elkies28.K28R064.datum150.translatedRoot
  t2 := Elkies28.K28R064.datum151.translatedRoot
  exponent := Elkies28.K28R064.datum149.exponent
  root0 := Elkies28.K28R064.datum149.root
  root1 := Elkies28.K28R064.datum150.root
  root2 := Elkies28.K28R064.datum151.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135794)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12966, by decide⟩ ⟨12967, by decide⟩ ⟨12968, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135794) = [(12966, 2), (12967, 2), (12968, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum149 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum150 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum151 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R064.datum149 (mem064 Elkies28.K28R064.datum149 hm0) ⟨12966, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R064.datum150 (mem064 Elkies28.K28R064.datum150 hm1) ⟨12967, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R064.datum151 (mem064 Elkies28.K28R064.datum151 hm2) ⟨12968, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135794

namespace Row135795
local instance : Fact (Nat.Prime 139201) := ⟨Elkies28.K28R064.datum155.prime⟩
noncomputable def split : SplitData 139201 where
  t0 := Elkies28.K28R064.datum155.translatedRoot
  t1 := Elkies28.K28R064.datum156.translatedRoot
  t2 := Elkies28.K28R064.datum157.translatedRoot
  exponent := Elkies28.K28R064.datum155.exponent
  root0 := Elkies28.K28R064.datum155.root
  root1 := Elkies28.K28R064.datum156.root
  root2 := Elkies28.K28R064.datum157.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135795)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12972, by decide⟩ ⟨12973, by decide⟩ ⟨12974, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135795) = [(12972, 2), (12973, 2), (12974, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum155 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum156 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum157 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R064.datum155 (mem064 Elkies28.K28R064.datum155 hm0) ⟨12972, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R064.datum156 (mem064 Elkies28.K28R064.datum156 hm1) ⟨12973, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R064.datum157 (mem064 Elkies28.K28R064.datum157 hm2) ⟨12974, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135795

namespace Row135796
local instance : Fact (Nat.Prime 139241) := ⟨Elkies28.K28R064.datum158.prime⟩
noncomputable def split : SplitData 139241 where
  t0 := Elkies28.K28R064.datum158.translatedRoot
  t1 := Elkies28.K28R064.datum159.translatedRoot
  t2 := Elkies28.K28R064.datum160.translatedRoot
  exponent := Elkies28.K28R064.datum158.exponent
  root0 := Elkies28.K28R064.datum158.root
  root1 := Elkies28.K28R064.datum159.root
  root2 := Elkies28.K28R064.datum160.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135796)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12975, by decide⟩ ⟨12976, by decide⟩ ⟨12977, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135796) = [(12975, 2), (12976, 2), (12977, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum158 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum159 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum160 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R064.datum158 (mem064 Elkies28.K28R064.datum158 hm0) ⟨12975, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R064.datum159 (mem064 Elkies28.K28R064.datum159 hm1) ⟨12976, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R064.datum160 (mem064 Elkies28.K28R064.datum160 hm2) ⟨12977, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135796

namespace Row135797
local instance : Fact (Nat.Prime 139301) := ⟨Elkies28.K28R064.datum165.prime⟩
noncomputable def split : SplitData 139301 where
  t0 := Elkies28.K28R064.datum165.translatedRoot
  t1 := Elkies28.K28R064.datum166.translatedRoot
  t2 := Elkies28.K28R064.datum167.translatedRoot
  exponent := Elkies28.K28R064.datum165.exponent
  root0 := Elkies28.K28R064.datum165.root
  root1 := Elkies28.K28R064.datum166.root
  root2 := Elkies28.K28R064.datum167.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135797)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12982, by decide⟩ ⟨12983, by decide⟩ ⟨12984, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135797) = [(12982, 2), (12983, 2), (12984, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum165 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum166 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum167 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R064.datum165 (mem064 Elkies28.K28R064.datum165 hm0) ⟨12982, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R064.datum166 (mem064 Elkies28.K28R064.datum166 hm1) ⟨12983, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R064.datum167 (mem064 Elkies28.K28R064.datum167 hm2) ⟨12984, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135797

namespace Row135798
local instance : Fact (Nat.Prime 139313) := ⟨Elkies28.K28R064.datum169.prime⟩
noncomputable def split : SplitData 139313 where
  t0 := Elkies28.K28R064.datum169.translatedRoot
  t1 := Elkies28.K28R064.datum170.translatedRoot
  t2 := Elkies28.K28R064.datum171.translatedRoot
  exponent := Elkies28.K28R064.datum169.exponent
  root0 := Elkies28.K28R064.datum169.root
  root1 := Elkies28.K28R064.datum170.root
  root2 := Elkies28.K28R064.datum171.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135798)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12986, by decide⟩ ⟨12987, by decide⟩ ⟨12988, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135798) = [(12986, 2), (12987, 2), (12988, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum169 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum170 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum171 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R064.datum169 (mem064 Elkies28.K28R064.datum169 hm0) ⟨12986, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R064.datum170 (mem064 Elkies28.K28R064.datum170 hm1) ⟨12987, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R064.datum171 (mem064 Elkies28.K28R064.datum171 hm2) ⟨12988, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135798

namespace Row135799
local instance : Fact (Nat.Prime 139429) := ⟨Elkies28.K28R064.datum177.prime⟩
noncomputable def split : SplitData 139429 where
  t0 := Elkies28.K28R064.datum177.translatedRoot
  t1 := Elkies28.K28R064.datum178.translatedRoot
  t2 := Elkies28.K28R064.datum179.translatedRoot
  exponent := Elkies28.K28R064.datum177.exponent
  root0 := Elkies28.K28R064.datum177.root
  root1 := Elkies28.K28R064.datum178.root
  root2 := Elkies28.K28R064.datum179.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135799)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12994, by decide⟩ ⟨12995, by decide⟩ ⟨12996, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135799) = [(12994, 2), (12995, 2), (12996, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum177 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum178 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum179 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R064.datum177 (mem064 Elkies28.K28R064.datum177 hm0) ⟨12994, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R064.datum178 (mem064 Elkies28.K28R064.datum178 hm1) ⟨12995, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R064.datum179 (mem064 Elkies28.K28R064.datum179 hm2) ⟨12996, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135799

namespace Row135800
local instance : Fact (Nat.Prime 139483) := ⟨Elkies28.K28R064.datum180.prime⟩
noncomputable def split : SplitData 139483 where
  t0 := Elkies28.K28R064.datum180.translatedRoot
  t1 := Elkies28.K28R064.datum181.translatedRoot
  t2 := Elkies28.K28R064.datum182.translatedRoot
  exponent := Elkies28.K28R064.datum180.exponent
  root0 := Elkies28.K28R064.datum180.root
  root1 := Elkies28.K28R064.datum181.root
  root2 := Elkies28.K28R064.datum182.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135800)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12997, by decide⟩ ⟨12998, by decide⟩ ⟨12999, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135800) = [(12997, 2), (12998, 2), (12999, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum180 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum181 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum182 ∈ Elkies28.K28C064.rawData := by simp [Elkies28.K28C064.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R064.datum180 (mem064 Elkies28.K28R064.datum180 hm0) ⟨12997, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R064.datum181 (mem064 Elkies28.K28R064.datum181 hm1) ⟨12998, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R064.datum182 (mem064 Elkies28.K28R064.datum182 hm2) ⟨12999, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135800

namespace Row135801
local instance : Fact (Nat.Prime 139511) := ⟨Elkies28.K28R064.datum186.prime⟩
noncomputable def split : SplitData 139511 where
  t0 := Elkies28.K28R064.datum186.translatedRoot
  t1 := Elkies28.K28R064.datum187.translatedRoot
  t2 := Elkies28.K28R064.datum188.translatedRoot
  exponent := Elkies28.K28R064.datum186.exponent
  root0 := Elkies28.K28R064.datum186.root
  root1 := Elkies28.K28R064.datum187.root
  root2 := Elkies28.K28R064.datum188.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135801)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13003, by decide⟩ ⟨13004, by decide⟩ ⟨13005, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135801) = [(13003, 2), (13004, 2), (13005, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum186 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum187 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R064.datum188 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R064.datum186 (mem065 Elkies28.K28R064.datum186 hm0) ⟨13003, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R064.datum187 (mem065 Elkies28.K28R064.datum187 hm1) ⟨13004, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R064.datum188 (mem065 Elkies28.K28R064.datum188 hm2) ⟨13005, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135801

namespace Row135802
local instance : Fact (Nat.Prime 139787) := ⟨Elkies28.K28R065.datum003.prime⟩
noncomputable def split : SplitData 139787 where
  t0 := Elkies28.K28R065.datum003.translatedRoot
  t1 := Elkies28.K28R065.datum004.translatedRoot
  t2 := Elkies28.K28R065.datum005.translatedRoot
  exponent := Elkies28.K28R065.datum003.exponent
  root0 := Elkies28.K28R065.datum003.root
  root1 := Elkies28.K28R065.datum004.root
  root2 := Elkies28.K28R065.datum005.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135802)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13020, by decide⟩ ⟨13021, by decide⟩ ⟨13022, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135802) = [(13020, 2), (13021, 2), (13022, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum003 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum004 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum005 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R065.datum003 (mem065 Elkies28.K28R065.datum003 hm0) ⟨13020, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R065.datum004 (mem065 Elkies28.K28R065.datum004 hm1) ⟨13021, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R065.datum005 (mem065 Elkies28.K28R065.datum005 hm2) ⟨13022, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135802

namespace Row135803
local instance : Fact (Nat.Prime 139831) := ⟨Elkies28.K28R065.datum008.prime⟩
noncomputable def split : SplitData 139831 where
  t0 := Elkies28.K28R065.datum008.translatedRoot
  t1 := Elkies28.K28R065.datum009.translatedRoot
  t2 := Elkies28.K28R065.datum010.translatedRoot
  exponent := Elkies28.K28R065.datum008.exponent
  root0 := Elkies28.K28R065.datum008.root
  root1 := Elkies28.K28R065.datum009.root
  root2 := Elkies28.K28R065.datum010.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135803)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13025, by decide⟩ ⟨13026, by decide⟩ ⟨13027, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135803) = [(13025, 2), (13026, 2), (13027, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum008 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum009 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum010 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R065.datum008 (mem065 Elkies28.K28R065.datum008 hm0) ⟨13025, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R065.datum009 (mem065 Elkies28.K28R065.datum009 hm1) ⟨13026, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R065.datum010 (mem065 Elkies28.K28R065.datum010 hm2) ⟨13027, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135803

namespace Row135804
local instance : Fact (Nat.Prime 139891) := ⟨Elkies28.K28R065.datum013.prime⟩
noncomputable def split : SplitData 139891 where
  t0 := Elkies28.K28R065.datum013.translatedRoot
  t1 := Elkies28.K28R065.datum014.translatedRoot
  t2 := Elkies28.K28R065.datum015.translatedRoot
  exponent := Elkies28.K28R065.datum013.exponent
  root0 := Elkies28.K28R065.datum013.root
  root1 := Elkies28.K28R065.datum014.root
  root2 := Elkies28.K28R065.datum015.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135804)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13030, by decide⟩ ⟨13031, by decide⟩ ⟨13032, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135804) = [(13030, 2), (13031, 2), (13032, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum013 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum014 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum015 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R065.datum013 (mem065 Elkies28.K28R065.datum013 hm0) ⟨13030, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R065.datum014 (mem065 Elkies28.K28R065.datum014 hm1) ⟨13031, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R065.datum015 (mem065 Elkies28.K28R065.datum015 hm2) ⟨13032, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135804

namespace Row135805
local instance : Fact (Nat.Prime 140071) := ⟨Elkies28.K28R065.datum026.prime⟩
noncomputable def split : SplitData 140071 where
  t0 := Elkies28.K28R065.datum026.translatedRoot
  t1 := Elkies28.K28R065.datum027.translatedRoot
  t2 := Elkies28.K28R065.datum028.translatedRoot
  exponent := Elkies28.K28R065.datum026.exponent
  root0 := Elkies28.K28R065.datum026.root
  root1 := Elkies28.K28R065.datum027.root
  root2 := Elkies28.K28R065.datum028.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135805)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13043, by decide⟩ ⟨13044, by decide⟩ ⟨13045, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135805) = [(13043, 2), (13044, 2), (13045, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum026 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum027 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum028 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R065.datum026 (mem065 Elkies28.K28R065.datum026 hm0) ⟨13043, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R065.datum027 (mem065 Elkies28.K28R065.datum027 hm1) ⟨13044, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R065.datum028 (mem065 Elkies28.K28R065.datum028 hm2) ⟨13045, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135805

namespace Row135806
local instance : Fact (Nat.Prime 140167) := ⟨Elkies28.K28R065.datum030.prime⟩
noncomputable def split : SplitData 140167 where
  t0 := Elkies28.K28R065.datum030.translatedRoot
  t1 := Elkies28.K28R065.datum031.translatedRoot
  t2 := Elkies28.K28R065.datum032.translatedRoot
  exponent := Elkies28.K28R065.datum030.exponent
  root0 := Elkies28.K28R065.datum030.root
  root1 := Elkies28.K28R065.datum031.root
  root2 := Elkies28.K28R065.datum032.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135806)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13047, by decide⟩ ⟨13048, by decide⟩ ⟨13049, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135806) = [(13047, 2), (13048, 2), (13049, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum030 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum031 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum032 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R065.datum030 (mem065 Elkies28.K28R065.datum030 hm0) ⟨13047, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R065.datum031 (mem065 Elkies28.K28R065.datum031 hm1) ⟨13048, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R065.datum032 (mem065 Elkies28.K28R065.datum032 hm2) ⟨13049, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135806

namespace Row135807
local instance : Fact (Nat.Prime 140171) := ⟨Elkies28.K28R065.datum033.prime⟩
noncomputable def split : SplitData 140171 where
  t0 := Elkies28.K28R065.datum033.translatedRoot
  t1 := Elkies28.K28R065.datum034.translatedRoot
  t2 := Elkies28.K28R065.datum035.translatedRoot
  exponent := Elkies28.K28R065.datum033.exponent
  root0 := Elkies28.K28R065.datum033.root
  root1 := Elkies28.K28R065.datum034.root
  root2 := Elkies28.K28R065.datum035.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135807)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13050, by decide⟩ ⟨13051, by decide⟩ ⟨13052, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135807) = [(13050, 2), (13051, 2), (13052, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum033 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum034 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum035 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R065.datum033 (mem065 Elkies28.K28R065.datum033 hm0) ⟨13050, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R065.datum034 (mem065 Elkies28.K28R065.datum034 hm1) ⟨13051, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R065.datum035 (mem065 Elkies28.K28R065.datum035 hm2) ⟨13052, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135807

namespace Row135808
local instance : Fact (Nat.Prime 140191) := ⟨Elkies28.K28R065.datum036.prime⟩
noncomputable def split : SplitData 140191 where
  t0 := Elkies28.K28R065.datum036.translatedRoot
  t1 := Elkies28.K28R065.datum037.translatedRoot
  t2 := Elkies28.K28R065.datum038.translatedRoot
  exponent := Elkies28.K28R065.datum036.exponent
  root0 := Elkies28.K28R065.datum036.root
  root1 := Elkies28.K28R065.datum037.root
  root2 := Elkies28.K28R065.datum038.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135808)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13053, by decide⟩ ⟨13054, by decide⟩ ⟨13055, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135808) = [(13053, 2), (13054, 2), (13055, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum036 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum037 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum038 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R065.datum036 (mem065 Elkies28.K28R065.datum036 hm0) ⟨13053, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R065.datum037 (mem065 Elkies28.K28R065.datum037 hm1) ⟨13054, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R065.datum038 (mem065 Elkies28.K28R065.datum038 hm2) ⟨13055, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135808

namespace Row135809
local instance : Fact (Nat.Prime 140237) := ⟨Elkies28.K28R065.datum041.prime⟩
noncomputable def split : SplitData 140237 where
  t0 := Elkies28.K28R065.datum041.translatedRoot
  t1 := Elkies28.K28R065.datum042.translatedRoot
  t2 := Elkies28.K28R065.datum043.translatedRoot
  exponent := Elkies28.K28R065.datum041.exponent
  root0 := Elkies28.K28R065.datum041.root
  root1 := Elkies28.K28R065.datum042.root
  root2 := Elkies28.K28R065.datum043.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135809)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13058, by decide⟩ ⟨13059, by decide⟩ ⟨13060, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135809) = [(13058, 2), (13059, 2), (13060, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum041 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum042 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum043 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R065.datum041 (mem065 Elkies28.K28R065.datum041 hm0) ⟨13058, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R065.datum042 (mem065 Elkies28.K28R065.datum042 hm1) ⟨13059, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R065.datum043 (mem065 Elkies28.K28R065.datum043 hm2) ⟨13060, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135809

namespace Row135810
local instance : Fact (Nat.Prime 140263) := ⟨Elkies28.K28R065.datum044.prime⟩
noncomputable def split : SplitData 140263 where
  t0 := Elkies28.K28R065.datum044.translatedRoot
  t1 := Elkies28.K28R065.datum045.translatedRoot
  t2 := Elkies28.K28R065.datum046.translatedRoot
  exponent := Elkies28.K28R065.datum044.exponent
  root0 := Elkies28.K28R065.datum044.root
  root1 := Elkies28.K28R065.datum045.root
  root2 := Elkies28.K28R065.datum046.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135810)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13061, by decide⟩ ⟨13062, by decide⟩ ⟨13063, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135810) = [(13061, 2), (13062, 2), (13063, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum044 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum045 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum046 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R065.datum044 (mem065 Elkies28.K28R065.datum044 hm0) ⟨13061, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R065.datum045 (mem065 Elkies28.K28R065.datum045 hm1) ⟨13062, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R065.datum046 (mem065 Elkies28.K28R065.datum046 hm2) ⟨13063, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135810

namespace Row135811
local instance : Fact (Nat.Prime 140269) := ⟨Elkies28.K28R065.datum047.prime⟩
noncomputable def split : SplitData 140269 where
  t0 := Elkies28.K28R065.datum047.translatedRoot
  t1 := Elkies28.K28R065.datum048.translatedRoot
  t2 := Elkies28.K28R065.datum049.translatedRoot
  exponent := Elkies28.K28R065.datum047.exponent
  root0 := Elkies28.K28R065.datum047.root
  root1 := Elkies28.K28R065.datum048.root
  root2 := Elkies28.K28R065.datum049.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135811)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13064, by decide⟩ ⟨13065, by decide⟩ ⟨13066, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135811) = [(13064, 2), (13065, 2), (13066, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum047 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum048 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum049 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R065.datum047 (mem065 Elkies28.K28R065.datum047 hm0) ⟨13064, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R065.datum048 (mem065 Elkies28.K28R065.datum048 hm1) ⟨13065, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R065.datum049 (mem065 Elkies28.K28R065.datum049 hm2) ⟨13066, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135811

namespace Row135812
local instance : Fact (Nat.Prime 140317) := ⟨Elkies28.K28R065.datum051.prime⟩
noncomputable def split : SplitData 140317 where
  t0 := Elkies28.K28R065.datum051.translatedRoot
  t1 := Elkies28.K28R065.datum052.translatedRoot
  t2 := Elkies28.K28R065.datum053.translatedRoot
  exponent := Elkies28.K28R065.datum051.exponent
  root0 := Elkies28.K28R065.datum051.root
  root1 := Elkies28.K28R065.datum052.root
  root2 := Elkies28.K28R065.datum053.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135812)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13068, by decide⟩ ⟨13069, by decide⟩ ⟨13070, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135812) = [(13068, 2), (13069, 2), (13070, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum051 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum052 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum053 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R065.datum051 (mem065 Elkies28.K28R065.datum051 hm0) ⟨13068, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R065.datum052 (mem065 Elkies28.K28R065.datum052 hm1) ⟨13069, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R065.datum053 (mem065 Elkies28.K28R065.datum053 hm2) ⟨13070, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135812

namespace Row135813
local instance : Fact (Nat.Prime 140351) := ⟨Elkies28.K28R065.datum057.prime⟩
noncomputable def split : SplitData 140351 where
  t0 := Elkies28.K28R065.datum057.translatedRoot
  t1 := Elkies28.K28R065.datum058.translatedRoot
  t2 := Elkies28.K28R065.datum059.translatedRoot
  exponent := Elkies28.K28R065.datum057.exponent
  root0 := Elkies28.K28R065.datum057.root
  root1 := Elkies28.K28R065.datum058.root
  root2 := Elkies28.K28R065.datum059.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135813)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13074, by decide⟩ ⟨13075, by decide⟩ ⟨13076, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135813) = [(13074, 2), (13075, 2), (13076, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum057 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum058 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum059 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R065.datum057 (mem065 Elkies28.K28R065.datum057 hm0) ⟨13074, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R065.datum058 (mem065 Elkies28.K28R065.datum058 hm1) ⟨13075, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R065.datum059 (mem065 Elkies28.K28R065.datum059 hm2) ⟨13076, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135813

namespace Row135814
local instance : Fact (Nat.Prime 140417) := ⟨Elkies28.K28R065.datum062.prime⟩
noncomputable def split : SplitData 140417 where
  t0 := Elkies28.K28R065.datum062.translatedRoot
  t1 := Elkies28.K28R065.datum063.translatedRoot
  t2 := Elkies28.K28R065.datum064.translatedRoot
  exponent := Elkies28.K28R065.datum062.exponent
  root0 := Elkies28.K28R065.datum062.root
  root1 := Elkies28.K28R065.datum063.root
  root2 := Elkies28.K28R065.datum064.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135814)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13079, by decide⟩ ⟨13080, by decide⟩ ⟨13081, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135814) = [(13079, 2), (13080, 2), (13081, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum062 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum063 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum064 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R065.datum062 (mem065 Elkies28.K28R065.datum062 hm0) ⟨13079, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R065.datum063 (mem065 Elkies28.K28R065.datum063 hm1) ⟨13080, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R065.datum064 (mem065 Elkies28.K28R065.datum064 hm2) ⟨13081, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135814

namespace Row135815
local instance : Fact (Nat.Prime 140419) := ⟨Elkies28.K28R065.datum065.prime⟩
noncomputable def split : SplitData 140419 where
  t0 := Elkies28.K28R065.datum065.translatedRoot
  t1 := Elkies28.K28R065.datum066.translatedRoot
  t2 := Elkies28.K28R065.datum067.translatedRoot
  exponent := Elkies28.K28R065.datum065.exponent
  root0 := Elkies28.K28R065.datum065.root
  root1 := Elkies28.K28R065.datum066.root
  root2 := Elkies28.K28R065.datum067.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135815)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13082, by decide⟩ ⟨13083, by decide⟩ ⟨13084, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135815) = [(13082, 2), (13083, 2), (13084, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum065 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum066 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum067 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R065.datum065 (mem065 Elkies28.K28R065.datum065 hm0) ⟨13082, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R065.datum066 (mem065 Elkies28.K28R065.datum066 hm1) ⟨13083, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R065.datum067 (mem065 Elkies28.K28R065.datum067 hm2) ⟨13084, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135815

namespace Row135816
local instance : Fact (Nat.Prime 140549) := ⟨Elkies28.K28R065.datum072.prime⟩
noncomputable def split : SplitData 140549 where
  t0 := Elkies28.K28R065.datum072.translatedRoot
  t1 := Elkies28.K28R065.datum073.translatedRoot
  t2 := Elkies28.K28R065.datum074.translatedRoot
  exponent := Elkies28.K28R065.datum072.exponent
  root0 := Elkies28.K28R065.datum072.root
  root1 := Elkies28.K28R065.datum073.root
  root2 := Elkies28.K28R065.datum074.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135816)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13089, by decide⟩ ⟨13090, by decide⟩ ⟨13091, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135816) = [(13089, 2), (13090, 2), (13091, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum072 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum073 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum074 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R065.datum072 (mem065 Elkies28.K28R065.datum072 hm0) ⟨13089, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R065.datum073 (mem065 Elkies28.K28R065.datum073 hm1) ⟨13090, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R065.datum074 (mem065 Elkies28.K28R065.datum074 hm2) ⟨13091, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135816

namespace Row135817
local instance : Fact (Nat.Prime 140617) := ⟨Elkies28.K28R065.datum078.prime⟩
noncomputable def split : SplitData 140617 where
  t0 := Elkies28.K28R065.datum078.translatedRoot
  t1 := Elkies28.K28R065.datum079.translatedRoot
  t2 := Elkies28.K28R065.datum080.translatedRoot
  exponent := Elkies28.K28R065.datum078.exponent
  root0 := Elkies28.K28R065.datum078.root
  root1 := Elkies28.K28R065.datum079.root
  root2 := Elkies28.K28R065.datum080.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135817)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13095, by decide⟩ ⟨13096, by decide⟩ ⟨13097, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135817) = [(13095, 2), (13096, 2), (13097, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum078 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum079 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum080 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R065.datum078 (mem065 Elkies28.K28R065.datum078 hm0) ⟨13095, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R065.datum079 (mem065 Elkies28.K28R065.datum079 hm1) ⟨13096, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R065.datum080 (mem065 Elkies28.K28R065.datum080 hm2) ⟨13097, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135817

namespace Row135818
local instance : Fact (Nat.Prime 140659) := ⟨Elkies28.K28R065.datum083.prime⟩
noncomputable def split : SplitData 140659 where
  t0 := Elkies28.K28R065.datum083.translatedRoot
  t1 := Elkies28.K28R065.datum084.translatedRoot
  t2 := Elkies28.K28R065.datum085.translatedRoot
  exponent := Elkies28.K28R065.datum083.exponent
  root0 := Elkies28.K28R065.datum083.root
  root1 := Elkies28.K28R065.datum084.root
  root2 := Elkies28.K28R065.datum085.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135818)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13100, by decide⟩ ⟨13101, by decide⟩ ⟨13102, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135818) = [(13100, 2), (13101, 2), (13102, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum083 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum084 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum085 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R065.datum083 (mem065 Elkies28.K28R065.datum083 hm0) ⟨13100, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R065.datum084 (mem065 Elkies28.K28R065.datum084 hm1) ⟨13101, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R065.datum085 (mem065 Elkies28.K28R065.datum085 hm2) ⟨13102, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135818

namespace Row135819
local instance : Fact (Nat.Prime 140677) := ⟨Elkies28.K28R065.datum086.prime⟩
noncomputable def split : SplitData 140677 where
  t0 := Elkies28.K28R065.datum086.translatedRoot
  t1 := Elkies28.K28R065.datum087.translatedRoot
  t2 := Elkies28.K28R065.datum088.translatedRoot
  exponent := Elkies28.K28R065.datum086.exponent
  root0 := Elkies28.K28R065.datum086.root
  root1 := Elkies28.K28R065.datum087.root
  root2 := Elkies28.K28R065.datum088.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135819)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13103, by decide⟩ ⟨13104, by decide⟩ ⟨13105, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135819) = [(13103, 2), (13104, 2), (13105, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum086 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum087 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum088 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R065.datum086 (mem065 Elkies28.K28R065.datum086 hm0) ⟨13103, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R065.datum087 (mem065 Elkies28.K28R065.datum087 hm1) ⟨13104, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R065.datum088 (mem065 Elkies28.K28R065.datum088 hm2) ⟨13105, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135819

namespace Row135820
local instance : Fact (Nat.Prime 140689) := ⟨Elkies28.K28R065.datum090.prime⟩
noncomputable def split : SplitData 140689 where
  t0 := Elkies28.K28R065.datum090.translatedRoot
  t1 := Elkies28.K28R065.datum091.translatedRoot
  t2 := Elkies28.K28R065.datum092.translatedRoot
  exponent := Elkies28.K28R065.datum090.exponent
  root0 := Elkies28.K28R065.datum090.root
  root1 := Elkies28.K28R065.datum091.root
  root2 := Elkies28.K28R065.datum092.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135820)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13107, by decide⟩ ⟨13108, by decide⟩ ⟨13109, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135820) = [(13107, 2), (13108, 2), (13109, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum090 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum091 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum092 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R065.datum090 (mem065 Elkies28.K28R065.datum090 hm0) ⟨13107, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R065.datum091 (mem065 Elkies28.K28R065.datum091 hm1) ⟨13108, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R065.datum092 (mem065 Elkies28.K28R065.datum092 hm2) ⟨13109, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135820

namespace Row135821
local instance : Fact (Nat.Prime 140863) := ⟨Elkies28.K28R065.datum100.prime⟩
noncomputable def split : SplitData 140863 where
  t0 := Elkies28.K28R065.datum100.translatedRoot
  t1 := Elkies28.K28R065.datum101.translatedRoot
  t2 := Elkies28.K28R065.datum102.translatedRoot
  exponent := Elkies28.K28R065.datum100.exponent
  root0 := Elkies28.K28R065.datum100.root
  root1 := Elkies28.K28R065.datum101.root
  root2 := Elkies28.K28R065.datum102.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135821)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13117, by decide⟩ ⟨13118, by decide⟩ ⟨13119, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135821) = [(13117, 2), (13118, 2), (13119, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum100 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum101 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum102 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R065.datum100 (mem065 Elkies28.K28R065.datum100 hm0) ⟨13117, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R065.datum101 (mem065 Elkies28.K28R065.datum101 hm1) ⟨13118, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R065.datum102 (mem065 Elkies28.K28R065.datum102 hm2) ⟨13119, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135821

namespace Row135822
local instance : Fact (Nat.Prime 140909) := ⟨Elkies28.K28R065.datum106.prime⟩
noncomputable def split : SplitData 140909 where
  t0 := Elkies28.K28R065.datum106.translatedRoot
  t1 := Elkies28.K28R065.datum107.translatedRoot
  t2 := Elkies28.K28R065.datum108.translatedRoot
  exponent := Elkies28.K28R065.datum106.exponent
  root0 := Elkies28.K28R065.datum106.root
  root1 := Elkies28.K28R065.datum107.root
  root2 := Elkies28.K28R065.datum108.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135822)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13123, by decide⟩ ⟨13124, by decide⟩ ⟨13125, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135822) = [(13123, 2), (13124, 2), (13125, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum106 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum107 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum108 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R065.datum106 (mem065 Elkies28.K28R065.datum106 hm0) ⟨13123, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R065.datum107 (mem065 Elkies28.K28R065.datum107 hm1) ⟨13124, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R065.datum108 (mem065 Elkies28.K28R065.datum108 hm2) ⟨13125, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135822

namespace Row135823
local instance : Fact (Nat.Prime 140939) := ⟨Elkies28.K28R065.datum109.prime⟩
noncomputable def split : SplitData 140939 where
  t0 := Elkies28.K28R065.datum109.translatedRoot
  t1 := Elkies28.K28R065.datum110.translatedRoot
  t2 := Elkies28.K28R065.datum111.translatedRoot
  exponent := Elkies28.K28R065.datum109.exponent
  root0 := Elkies28.K28R065.datum109.root
  root1 := Elkies28.K28R065.datum110.root
  root2 := Elkies28.K28R065.datum111.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135823)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13126, by decide⟩ ⟨13127, by decide⟩ ⟨13128, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135823) = [(13126, 2), (13127, 2), (13128, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum109 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum110 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum111 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R065.datum109 (mem065 Elkies28.K28R065.datum109 hm0) ⟨13126, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R065.datum110 (mem065 Elkies28.K28R065.datum110 hm1) ⟨13127, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R065.datum111 (mem065 Elkies28.K28R065.datum111 hm2) ⟨13128, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135823

namespace Row135824
local instance : Fact (Nat.Prime 140989) := ⟨Elkies28.K28R065.datum113.prime⟩
noncomputable def split : SplitData 140989 where
  t0 := Elkies28.K28R065.datum113.translatedRoot
  t1 := Elkies28.K28R065.datum114.translatedRoot
  t2 := Elkies28.K28R065.datum115.translatedRoot
  exponent := Elkies28.K28R065.datum113.exponent
  root0 := Elkies28.K28R065.datum113.root
  root1 := Elkies28.K28R065.datum114.root
  root2 := Elkies28.K28R065.datum115.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135824)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13130, by decide⟩ ⟨13131, by decide⟩ ⟨13132, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135824) = [(13130, 2), (13131, 2), (13132, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum113 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum114 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum115 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R065.datum113 (mem065 Elkies28.K28R065.datum113 hm0) ⟨13130, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R065.datum114 (mem065 Elkies28.K28R065.datum114 hm1) ⟨13131, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R065.datum115 (mem065 Elkies28.K28R065.datum115 hm2) ⟨13132, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135824

namespace Row135825
local instance : Fact (Nat.Prime 141041) := ⟨Elkies28.K28R065.datum117.prime⟩
noncomputable def split : SplitData 141041 where
  t0 := Elkies28.K28R065.datum117.translatedRoot
  t1 := Elkies28.K28R065.datum118.translatedRoot
  t2 := Elkies28.K28R065.datum119.translatedRoot
  exponent := Elkies28.K28R065.datum117.exponent
  root0 := Elkies28.K28R065.datum117.root
  root1 := Elkies28.K28R065.datum118.root
  root2 := Elkies28.K28R065.datum119.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135825)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13134, by decide⟩ ⟨13135, by decide⟩ ⟨13136, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135825) = [(13134, 2), (13135, 2), (13136, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum117 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum118 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum119 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R065.datum117 (mem065 Elkies28.K28R065.datum117 hm0) ⟨13134, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R065.datum118 (mem065 Elkies28.K28R065.datum118 hm1) ⟨13135, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R065.datum119 (mem065 Elkies28.K28R065.datum119 hm2) ⟨13136, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135825

namespace Row135826
local instance : Fact (Nat.Prime 141061) := ⟨Elkies28.K28R065.datum120.prime⟩
noncomputable def split : SplitData 141061 where
  t0 := Elkies28.K28R065.datum120.translatedRoot
  t1 := Elkies28.K28R065.datum121.translatedRoot
  t2 := Elkies28.K28R065.datum122.translatedRoot
  exponent := Elkies28.K28R065.datum120.exponent
  root0 := Elkies28.K28R065.datum120.root
  root1 := Elkies28.K28R065.datum121.root
  root2 := Elkies28.K28R065.datum122.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135826)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13137, by decide⟩ ⟨13138, by decide⟩ ⟨13139, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135826) = [(13137, 2), (13138, 2), (13139, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum120 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum121 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum122 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R065.datum120 (mem065 Elkies28.K28R065.datum120 hm0) ⟨13137, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R065.datum121 (mem065 Elkies28.K28R065.datum121 hm1) ⟨13138, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R065.datum122 (mem065 Elkies28.K28R065.datum122 hm2) ⟨13139, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135826

namespace Row135827
local instance : Fact (Nat.Prime 141079) := ⟨Elkies28.K28R065.datum123.prime⟩
noncomputable def split : SplitData 141079 where
  t0 := Elkies28.K28R065.datum123.translatedRoot
  t1 := Elkies28.K28R065.datum124.translatedRoot
  t2 := Elkies28.K28R065.datum125.translatedRoot
  exponent := Elkies28.K28R065.datum123.exponent
  root0 := Elkies28.K28R065.datum123.root
  root1 := Elkies28.K28R065.datum124.root
  root2 := Elkies28.K28R065.datum125.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135827)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13140, by decide⟩ ⟨13141, by decide⟩ ⟨13142, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135827) = [(13140, 2), (13141, 2), (13142, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum123 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum124 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum125 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R065.datum123 (mem065 Elkies28.K28R065.datum123 hm0) ⟨13140, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R065.datum124 (mem065 Elkies28.K28R065.datum124 hm1) ⟨13141, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R065.datum125 (mem065 Elkies28.K28R065.datum125 hm2) ⟨13142, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135827

namespace Row135828
local instance : Fact (Nat.Prime 141223) := ⟨Elkies28.K28R065.datum132.prime⟩
noncomputable def split : SplitData 141223 where
  t0 := Elkies28.K28R065.datum132.translatedRoot
  t1 := Elkies28.K28R065.datum133.translatedRoot
  t2 := Elkies28.K28R065.datum134.translatedRoot
  exponent := Elkies28.K28R065.datum132.exponent
  root0 := Elkies28.K28R065.datum132.root
  root1 := Elkies28.K28R065.datum133.root
  root2 := Elkies28.K28R065.datum134.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135828)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13149, by decide⟩ ⟨13150, by decide⟩ ⟨13151, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135828) = [(13149, 2), (13150, 2), (13151, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum132 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum133 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum134 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R065.datum132 (mem065 Elkies28.K28R065.datum132 hm0) ⟨13149, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R065.datum133 (mem065 Elkies28.K28R065.datum133 hm1) ⟨13150, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R065.datum134 (mem065 Elkies28.K28R065.datum134 hm2) ⟨13151, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135828

namespace Row135829
local instance : Fact (Nat.Prime 141359) := ⟨Elkies28.K28R065.datum141.prime⟩
noncomputable def split : SplitData 141359 where
  t0 := Elkies28.K28R065.datum141.translatedRoot
  t1 := Elkies28.K28R065.datum142.translatedRoot
  t2 := Elkies28.K28R065.datum143.translatedRoot
  exponent := Elkies28.K28R065.datum141.exponent
  root0 := Elkies28.K28R065.datum141.root
  root1 := Elkies28.K28R065.datum142.root
  root2 := Elkies28.K28R065.datum143.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135829)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13158, by decide⟩ ⟨13159, by decide⟩ ⟨13160, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135829) = [(13158, 2), (13159, 2), (13160, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum141 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum142 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum143 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R065.datum141 (mem065 Elkies28.K28R065.datum141 hm0) ⟨13158, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R065.datum142 (mem065 Elkies28.K28R065.datum142 hm1) ⟨13159, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R065.datum143 (mem065 Elkies28.K28R065.datum143 hm2) ⟨13160, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135829

namespace Row135830
local instance : Fact (Nat.Prime 141443) := ⟨Elkies28.K28R065.datum149.prime⟩
noncomputable def split : SplitData 141443 where
  t0 := Elkies28.K28R065.datum149.translatedRoot
  t1 := Elkies28.K28R065.datum150.translatedRoot
  t2 := Elkies28.K28R065.datum151.translatedRoot
  exponent := Elkies28.K28R065.datum149.exponent
  root0 := Elkies28.K28R065.datum149.root
  root1 := Elkies28.K28R065.datum150.root
  root2 := Elkies28.K28R065.datum151.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135830)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13166, by decide⟩ ⟨13167, by decide⟩ ⟨13168, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135830) = [(13166, 2), (13167, 2), (13168, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum149 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum150 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum151 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R065.datum149 (mem065 Elkies28.K28R065.datum149 hm0) ⟨13166, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R065.datum150 (mem065 Elkies28.K28R065.datum150 hm1) ⟨13167, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R065.datum151 (mem065 Elkies28.K28R065.datum151 hm2) ⟨13168, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135830

namespace Row135831
local instance : Fact (Nat.Prime 141587) := ⟨Elkies28.K28R065.datum155.prime⟩
noncomputable def split : SplitData 141587 where
  t0 := Elkies28.K28R065.datum155.translatedRoot
  t1 := Elkies28.K28R065.datum156.translatedRoot
  t2 := Elkies28.K28R065.datum157.translatedRoot
  exponent := Elkies28.K28R065.datum155.exponent
  root0 := Elkies28.K28R065.datum155.root
  root1 := Elkies28.K28R065.datum156.root
  root2 := Elkies28.K28R065.datum157.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135831)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13172, by decide⟩ ⟨13173, by decide⟩ ⟨13174, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135831) = [(13172, 2), (13173, 2), (13174, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum155 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum156 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum157 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R065.datum155 (mem065 Elkies28.K28R065.datum155 hm0) ⟨13172, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R065.datum156 (mem065 Elkies28.K28R065.datum156 hm1) ⟨13173, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R065.datum157 (mem065 Elkies28.K28R065.datum157 hm2) ⟨13174, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135831

namespace Row135832
local instance : Fact (Nat.Prime 141653) := ⟨Elkies28.K28R065.datum164.prime⟩
noncomputable def split : SplitData 141653 where
  t0 := Elkies28.K28R065.datum164.translatedRoot
  t1 := Elkies28.K28R065.datum165.translatedRoot
  t2 := Elkies28.K28R065.datum166.translatedRoot
  exponent := Elkies28.K28R065.datum164.exponent
  root0 := Elkies28.K28R065.datum164.root
  root1 := Elkies28.K28R065.datum165.root
  root2 := Elkies28.K28R065.datum166.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135832)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13181, by decide⟩ ⟨13182, by decide⟩ ⟨13183, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135832) = [(13181, 2), (13182, 2), (13183, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum164 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum165 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum166 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R065.datum164 (mem065 Elkies28.K28R065.datum164 hm0) ⟨13181, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R065.datum165 (mem065 Elkies28.K28R065.datum165 hm1) ⟨13182, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R065.datum166 (mem065 Elkies28.K28R065.datum166 hm2) ⟨13183, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135832

namespace Row135833
local instance : Fact (Nat.Prime 141689) := ⟨Elkies28.K28R065.datum171.prime⟩
noncomputable def split : SplitData 141689 where
  t0 := Elkies28.K28R065.datum171.translatedRoot
  t1 := Elkies28.K28R065.datum172.translatedRoot
  t2 := Elkies28.K28R065.datum173.translatedRoot
  exponent := Elkies28.K28R065.datum171.exponent
  root0 := Elkies28.K28R065.datum171.root
  root1 := Elkies28.K28R065.datum172.root
  root2 := Elkies28.K28R065.datum173.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135833)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13188, by decide⟩ ⟨13189, by decide⟩ ⟨13190, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135833) = [(13188, 2), (13189, 2), (13190, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum171 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum172 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum173 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R065.datum171 (mem065 Elkies28.K28R065.datum171 hm0) ⟨13188, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R065.datum172 (mem065 Elkies28.K28R065.datum172 hm1) ⟨13189, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R065.datum173 (mem065 Elkies28.K28R065.datum173 hm2) ⟨13190, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135833

namespace Row135834
local instance : Fact (Nat.Prime 141731) := ⟨Elkies28.K28R065.datum176.prime⟩
noncomputable def split : SplitData 141731 where
  t0 := Elkies28.K28R065.datum176.translatedRoot
  t1 := Elkies28.K28R065.datum177.translatedRoot
  t2 := Elkies28.K28R065.datum178.translatedRoot
  exponent := Elkies28.K28R065.datum176.exponent
  root0 := Elkies28.K28R065.datum176.root
  root1 := Elkies28.K28R065.datum177.root
  root2 := Elkies28.K28R065.datum178.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135834)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13193, by decide⟩ ⟨13194, by decide⟩ ⟨13195, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135834) = [(13193, 2), (13194, 2), (13195, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum176 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum177 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum178 ∈ Elkies28.K28C065.rawData := by simp [Elkies28.K28C065.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R065.datum176 (mem065 Elkies28.K28R065.datum176 hm0) ⟨13193, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R065.datum177 (mem065 Elkies28.K28R065.datum177 hm1) ⟨13194, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R065.datum178 (mem065 Elkies28.K28R065.datum178 hm2) ⟨13195, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135834

namespace Row135835
local instance : Fact (Nat.Prime 141851) := ⟨Elkies28.K28R065.datum184.prime⟩
noncomputable def split : SplitData 141851 where
  t0 := Elkies28.K28R065.datum184.translatedRoot
  t1 := Elkies28.K28R065.datum185.translatedRoot
  t2 := Elkies28.K28R065.datum186.translatedRoot
  exponent := Elkies28.K28R065.datum184.exponent
  root0 := Elkies28.K28R065.datum184.root
  root1 := Elkies28.K28R065.datum185.root
  root2 := Elkies28.K28R065.datum186.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135835)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13201, by decide⟩ ⟨13202, by decide⟩ ⟨13203, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135835) = [(13201, 2), (13202, 2), (13203, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum184 ∈ Elkies28.K28C066.rawData := by simp [Elkies28.K28C066.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum185 ∈ Elkies28.K28C066.rawData := by simp [Elkies28.K28C066.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum186 ∈ Elkies28.K28C066.rawData := by simp [Elkies28.K28C066.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R065.datum184 (mem066 Elkies28.K28R065.datum184 hm0) ⟨13201, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R065.datum185 (mem066 Elkies28.K28R065.datum185 hm1) ⟨13202, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R065.datum186 (mem066 Elkies28.K28R065.datum186 hm2) ⟨13203, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135835

namespace Row135836
local instance : Fact (Nat.Prime 141907) := ⟨Elkies28.K28R065.datum189.prime⟩
noncomputable def split : SplitData 141907 where
  t0 := Elkies28.K28R065.datum189.translatedRoot
  t1 := Elkies28.K28R065.datum190.translatedRoot
  t2 := Elkies28.K28R065.datum191.translatedRoot
  exponent := Elkies28.K28R065.datum189.exponent
  root0 := Elkies28.K28R065.datum189.root
  root1 := Elkies28.K28R065.datum190.root
  root2 := Elkies28.K28R065.datum191.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135836)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13206, by decide⟩ ⟨13207, by decide⟩ ⟨13208, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135836) = [(13206, 2), (13207, 2), (13208, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum189 ∈ Elkies28.K28C066.rawData := by simp [Elkies28.K28C066.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum190 ∈ Elkies28.K28C066.rawData := by simp [Elkies28.K28C066.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum191 ∈ Elkies28.K28C066.rawData := by simp [Elkies28.K28C066.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R065.datum189 (mem066 Elkies28.K28R065.datum189 hm0) ⟨13206, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R065.datum190 (mem066 Elkies28.K28R065.datum190 hm1) ⟨13207, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R065.datum191 (mem066 Elkies28.K28R065.datum191 hm2) ⟨13208, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135836

namespace Row135837
local instance : Fact (Nat.Prime 141959) := ⟨Elkies28.K28R065.datum195.prime⟩
noncomputable def split : SplitData 141959 where
  t0 := Elkies28.K28R065.datum195.translatedRoot
  t1 := Elkies28.K28R065.datum196.translatedRoot
  t2 := Elkies28.K28R065.datum197.translatedRoot
  exponent := Elkies28.K28R065.datum195.exponent
  root0 := Elkies28.K28R065.datum195.root
  root1 := Elkies28.K28R065.datum196.root
  root2 := Elkies28.K28R065.datum197.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135837)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13212, by decide⟩ ⟨13213, by decide⟩ ⟨13214, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135837) = [(13212, 2), (13213, 2), (13214, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum195 ∈ Elkies28.K28C066.rawData := by simp [Elkies28.K28C066.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum196 ∈ Elkies28.K28C066.rawData := by simp [Elkies28.K28C066.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R065.datum197 ∈ Elkies28.K28C066.rawData := by simp [Elkies28.K28C066.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R065.datum195 (mem066 Elkies28.K28R065.datum195 hm0) ⟨13212, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R065.datum196 (mem066 Elkies28.K28R065.datum196 hm1) ⟨13213, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R065.datum197 (mem066 Elkies28.K28R065.datum197 hm2) ⟨13214, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135837

namespace Row135838
local instance : Fact (Nat.Prime 142007) := ⟨Elkies28.K28R066.datum001.prime⟩
noncomputable def split : SplitData 142007 where
  t0 := Elkies28.K28R066.datum001.translatedRoot
  t1 := Elkies28.K28R066.datum002.translatedRoot
  t2 := Elkies28.K28R066.datum003.translatedRoot
  exponent := Elkies28.K28R066.datum001.exponent
  root0 := Elkies28.K28R066.datum001.root
  root1 := Elkies28.K28R066.datum002.root
  root2 := Elkies28.K28R066.datum003.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135838)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13218, by decide⟩ ⟨13219, by decide⟩ ⟨13220, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135838) = [(13218, 2), (13219, 2), (13220, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum001 ∈ Elkies28.K28C066.rawData := by simp [Elkies28.K28C066.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum002 ∈ Elkies28.K28C066.rawData := by simp [Elkies28.K28C066.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum003 ∈ Elkies28.K28C066.rawData := by simp [Elkies28.K28C066.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R066.datum001 (mem066 Elkies28.K28R066.datum001 hm0) ⟨13218, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R066.datum002 (mem066 Elkies28.K28R066.datum002 hm1) ⟨13219, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R066.datum003 (mem066 Elkies28.K28R066.datum003 hm2) ⟨13220, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135838

namespace Row135839
local instance : Fact (Nat.Prime 142039) := ⟨Elkies28.K28R066.datum006.prime⟩
noncomputable def split : SplitData 142039 where
  t0 := Elkies28.K28R066.datum006.translatedRoot
  t1 := Elkies28.K28R066.datum007.translatedRoot
  t2 := Elkies28.K28R066.datum008.translatedRoot
  exponent := Elkies28.K28R066.datum006.exponent
  root0 := Elkies28.K28R066.datum006.root
  root1 := Elkies28.K28R066.datum007.root
  root2 := Elkies28.K28R066.datum008.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135839)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13223, by decide⟩ ⟨13224, by decide⟩ ⟨13225, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135839) = [(13223, 2), (13224, 2), (13225, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum006 ∈ Elkies28.K28C066.rawData := by simp [Elkies28.K28C066.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum007 ∈ Elkies28.K28C066.rawData := by simp [Elkies28.K28C066.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum008 ∈ Elkies28.K28C066.rawData := by simp [Elkies28.K28C066.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R066.datum006 (mem066 Elkies28.K28R066.datum006 hm0) ⟨13223, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R066.datum007 (mem066 Elkies28.K28R066.datum007 hm1) ⟨13224, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R066.datum008 (mem066 Elkies28.K28R066.datum008 hm2) ⟨13225, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135839

namespace Row135840
local instance : Fact (Nat.Prime 142169) := ⟨Elkies28.K28R066.datum015.prime⟩
noncomputable def split : SplitData 142169 where
  t0 := Elkies28.K28R066.datum015.translatedRoot
  t1 := Elkies28.K28R066.datum016.translatedRoot
  t2 := Elkies28.K28R066.datum017.translatedRoot
  exponent := Elkies28.K28R066.datum015.exponent
  root0 := Elkies28.K28R066.datum015.root
  root1 := Elkies28.K28R066.datum016.root
  root2 := Elkies28.K28R066.datum017.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135840)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13232, by decide⟩ ⟨13233, by decide⟩ ⟨13234, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135840) = [(13232, 2), (13233, 2), (13234, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum015 ∈ Elkies28.K28C066.rawData := by simp [Elkies28.K28C066.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum016 ∈ Elkies28.K28C066.rawData := by simp [Elkies28.K28C066.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum017 ∈ Elkies28.K28C066.rawData := by simp [Elkies28.K28C066.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R066.datum015 (mem066 Elkies28.K28R066.datum015 hm0) ⟨13232, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R066.datum016 (mem066 Elkies28.K28R066.datum016 hm1) ⟨13233, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R066.datum017 (mem066 Elkies28.K28R066.datum017 hm2) ⟨13234, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135840

namespace Row135841
local instance : Fact (Nat.Prime 142529) := ⟨Elkies28.K28R066.datum034.prime⟩
noncomputable def split : SplitData 142529 where
  t0 := Elkies28.K28R066.datum034.translatedRoot
  t1 := Elkies28.K28R066.datum035.translatedRoot
  t2 := Elkies28.K28R066.datum036.translatedRoot
  exponent := Elkies28.K28R066.datum034.exponent
  root0 := Elkies28.K28R066.datum034.root
  root1 := Elkies28.K28R066.datum035.root
  root2 := Elkies28.K28R066.datum036.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135841)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13251, by decide⟩ ⟨13252, by decide⟩ ⟨13253, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135841) = [(13251, 2), (13252, 2), (13253, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum034 ∈ Elkies28.K28C066.rawData := by simp [Elkies28.K28C066.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum035 ∈ Elkies28.K28C066.rawData := by simp [Elkies28.K28C066.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum036 ∈ Elkies28.K28C066.rawData := by simp [Elkies28.K28C066.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R066.datum034 (mem066 Elkies28.K28R066.datum034 hm0) ⟨13251, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R066.datum035 (mem066 Elkies28.K28R066.datum035 hm1) ⟨13252, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R066.datum036 (mem066 Elkies28.K28R066.datum036 hm2) ⟨13253, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135841

namespace Row135842
local instance : Fact (Nat.Prime 142547) := ⟨Elkies28.K28R066.datum038.prime⟩
noncomputable def split : SplitData 142547 where
  t0 := Elkies28.K28R066.datum038.translatedRoot
  t1 := Elkies28.K28R066.datum039.translatedRoot
  t2 := Elkies28.K28R066.datum040.translatedRoot
  exponent := Elkies28.K28R066.datum038.exponent
  root0 := Elkies28.K28R066.datum038.root
  root1 := Elkies28.K28R066.datum039.root
  root2 := Elkies28.K28R066.datum040.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135842)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13255, by decide⟩ ⟨13256, by decide⟩ ⟨13257, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135842) = [(13255, 2), (13256, 2), (13257, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum038 ∈ Elkies28.K28C066.rawData := by simp [Elkies28.K28C066.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum039 ∈ Elkies28.K28C066.rawData := by simp [Elkies28.K28C066.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum040 ∈ Elkies28.K28C066.rawData := by simp [Elkies28.K28C066.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R066.datum038 (mem066 Elkies28.K28R066.datum038 hm0) ⟨13255, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R066.datum039 (mem066 Elkies28.K28R066.datum039 hm1) ⟨13256, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R066.datum040 (mem066 Elkies28.K28R066.datum040 hm2) ⟨13257, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135842

namespace Row135843
local instance : Fact (Nat.Prime 142559) := ⟨Elkies28.K28R066.datum042.prime⟩
noncomputable def split : SplitData 142559 where
  t0 := Elkies28.K28R066.datum042.translatedRoot
  t1 := Elkies28.K28R066.datum043.translatedRoot
  t2 := Elkies28.K28R066.datum044.translatedRoot
  exponent := Elkies28.K28R066.datum042.exponent
  root0 := Elkies28.K28R066.datum042.root
  root1 := Elkies28.K28R066.datum043.root
  root2 := Elkies28.K28R066.datum044.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135843)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13259, by decide⟩ ⟨13260, by decide⟩ ⟨13261, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135843) = [(13259, 2), (13260, 2), (13261, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum042 ∈ Elkies28.K28C066.rawData := by simp [Elkies28.K28C066.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum043 ∈ Elkies28.K28C066.rawData := by simp [Elkies28.K28C066.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum044 ∈ Elkies28.K28C066.rawData := by simp [Elkies28.K28C066.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R066.datum042 (mem066 Elkies28.K28R066.datum042 hm0) ⟨13259, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R066.datum043 (mem066 Elkies28.K28R066.datum043 hm1) ⟨13260, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R066.datum044 (mem066 Elkies28.K28R066.datum044 hm2) ⟨13261, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135843

namespace Row135844
local instance : Fact (Nat.Prime 142573) := ⟨Elkies28.K28R066.datum045.prime⟩
noncomputable def split : SplitData 142573 where
  t0 := Elkies28.K28R066.datum045.translatedRoot
  t1 := Elkies28.K28R066.datum046.translatedRoot
  t2 := Elkies28.K28R066.datum047.translatedRoot
  exponent := Elkies28.K28R066.datum045.exponent
  root0 := Elkies28.K28R066.datum045.root
  root1 := Elkies28.K28R066.datum046.root
  root2 := Elkies28.K28R066.datum047.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135844)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13262, by decide⟩ ⟨13263, by decide⟩ ⟨13264, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135844) = [(13262, 2), (13263, 2), (13264, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum045 ∈ Elkies28.K28C066.rawData := by simp [Elkies28.K28C066.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum046 ∈ Elkies28.K28C066.rawData := by simp [Elkies28.K28C066.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum047 ∈ Elkies28.K28C066.rawData := by simp [Elkies28.K28C066.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R066.datum045 (mem066 Elkies28.K28R066.datum045 hm0) ⟨13262, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R066.datum046 (mem066 Elkies28.K28R066.datum046 hm1) ⟨13263, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R066.datum047 (mem066 Elkies28.K28R066.datum047 hm2) ⟨13264, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135844

namespace Row135845
local instance : Fact (Nat.Prime 142867) := ⟨Elkies28.K28R066.datum063.prime⟩
noncomputable def split : SplitData 142867 where
  t0 := Elkies28.K28R066.datum063.translatedRoot
  t1 := Elkies28.K28R066.datum064.translatedRoot
  t2 := Elkies28.K28R066.datum065.translatedRoot
  exponent := Elkies28.K28R066.datum063.exponent
  root0 := Elkies28.K28R066.datum063.root
  root1 := Elkies28.K28R066.datum064.root
  root2 := Elkies28.K28R066.datum065.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135845)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13280, by decide⟩ ⟨13281, by decide⟩ ⟨13282, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135845) = [(13280, 2), (13281, 2), (13282, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum063 ∈ Elkies28.K28C066.rawData := by simp [Elkies28.K28C066.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum064 ∈ Elkies28.K28C066.rawData := by simp [Elkies28.K28C066.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum065 ∈ Elkies28.K28C066.rawData := by simp [Elkies28.K28C066.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R066.datum063 (mem066 Elkies28.K28R066.datum063 hm0) ⟨13280, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R066.datum064 (mem066 Elkies28.K28R066.datum064 hm1) ⟨13281, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R066.datum065 (mem066 Elkies28.K28R066.datum065 hm2) ⟨13282, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135845

namespace Row135846
local instance : Fact (Nat.Prime 142907) := ⟨Elkies28.K28R066.datum069.prime⟩
noncomputable def split : SplitData 142907 where
  t0 := Elkies28.K28R066.datum069.translatedRoot
  t1 := Elkies28.K28R066.datum070.translatedRoot
  t2 := Elkies28.K28R066.datum071.translatedRoot
  exponent := Elkies28.K28R066.datum069.exponent
  root0 := Elkies28.K28R066.datum069.root
  root1 := Elkies28.K28R066.datum070.root
  root2 := Elkies28.K28R066.datum071.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135846)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13286, by decide⟩ ⟨13287, by decide⟩ ⟨13288, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135846) = [(13286, 2), (13287, 2), (13288, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum069 ∈ Elkies28.K28C066.rawData := by simp [Elkies28.K28C066.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum070 ∈ Elkies28.K28C066.rawData := by simp [Elkies28.K28C066.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum071 ∈ Elkies28.K28C066.rawData := by simp [Elkies28.K28C066.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R066.datum069 (mem066 Elkies28.K28R066.datum069 hm0) ⟨13286, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R066.datum070 (mem066 Elkies28.K28R066.datum070 hm1) ⟨13287, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R066.datum071 (mem066 Elkies28.K28R066.datum071 hm2) ⟨13288, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135846

namespace Row135847
local instance : Fact (Nat.Prime 142979) := ⟨Elkies28.K28R066.datum075.prime⟩
noncomputable def split : SplitData 142979 where
  t0 := Elkies28.K28R066.datum075.translatedRoot
  t1 := Elkies28.K28R066.datum076.translatedRoot
  t2 := Elkies28.K28R066.datum077.translatedRoot
  exponent := Elkies28.K28R066.datum075.exponent
  root0 := Elkies28.K28R066.datum075.root
  root1 := Elkies28.K28R066.datum076.root
  root2 := Elkies28.K28R066.datum077.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135847)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13292, by decide⟩ ⟨13293, by decide⟩ ⟨13294, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135847) = [(13292, 2), (13293, 2), (13294, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum075 ∈ Elkies28.K28C066.rawData := by simp [Elkies28.K28C066.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum076 ∈ Elkies28.K28C066.rawData := by simp [Elkies28.K28C066.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum077 ∈ Elkies28.K28C066.rawData := by simp [Elkies28.K28C066.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R066.datum075 (mem066 Elkies28.K28R066.datum075 hm0) ⟨13292, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R066.datum076 (mem066 Elkies28.K28R066.datum076 hm1) ⟨13293, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R066.datum077 (mem066 Elkies28.K28R066.datum077 hm2) ⟨13294, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135847

def part000 : List (Fin 149155) := [rowFin 135748, rowFin 135749, rowFin 135750, rowFin 135751, rowFin 135752, rowFin 135753, rowFin 135754, rowFin 135755, rowFin 135756, rowFin 135757]

def part001 : List (Fin 149155) := [rowFin 135758, rowFin 135759, rowFin 135760, rowFin 135761, rowFin 135762, rowFin 135763, rowFin 135764, rowFin 135765, rowFin 135766, rowFin 135767]

def part002 : List (Fin 149155) := [rowFin 135768, rowFin 135769, rowFin 135770, rowFin 135771, rowFin 135772, rowFin 135773, rowFin 135774, rowFin 135775, rowFin 135776, rowFin 135777]

def part003 : List (Fin 149155) := [rowFin 135778, rowFin 135779, rowFin 135780, rowFin 135781, rowFin 135782, rowFin 135783, rowFin 135784, rowFin 135785, rowFin 135786, rowFin 135787]

def part004 : List (Fin 149155) := [rowFin 135788, rowFin 135789, rowFin 135790, rowFin 135791, rowFin 135792, rowFin 135793, rowFin 135794, rowFin 135795, rowFin 135796, rowFin 135797]

def part005 : List (Fin 149155) := [rowFin 135798, rowFin 135799, rowFin 135800, rowFin 135801, rowFin 135802, rowFin 135803, rowFin 135804, rowFin 135805, rowFin 135806, rowFin 135807]

def part006 : List (Fin 149155) := [rowFin 135808, rowFin 135809, rowFin 135810, rowFin 135811, rowFin 135812, rowFin 135813, rowFin 135814, rowFin 135815, rowFin 135816, rowFin 135817]

def part007 : List (Fin 149155) := [rowFin 135818, rowFin 135819, rowFin 135820, rowFin 135821, rowFin 135822, rowFin 135823, rowFin 135824, rowFin 135825, rowFin 135826, rowFin 135827]

def part008 : List (Fin 149155) := [rowFin 135828, rowFin 135829, rowFin 135830, rowFin 135831, rowFin 135832, rowFin 135833, rowFin 135834, rowFin 135835, rowFin 135836, rowFin 135837]

def part009 : List (Fin 149155) := [rowFin 135838, rowFin 135839, rowFin 135840, rowFin 135841, rowFin 135842, rowFin 135843, rowFin 135844, rowFin 135845, rowFin 135846, rowFin 135847]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135748.done (And.intro Row135749.done (And.intro Row135750.done (And.intro Row135751.done (And.intro Row135752.done (And.intro Row135753.done (And.intro Row135754.done (And.intro Row135755.done (And.intro Row135756.done (Row135757.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135758.done (And.intro Row135759.done (And.intro Row135760.done (And.intro Row135761.done (And.intro Row135762.done (And.intro Row135763.done (And.intro Row135764.done (And.intro Row135765.done (And.intro Row135766.done (Row135767.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135768.done (And.intro Row135769.done (And.intro Row135770.done (And.intro Row135771.done (And.intro Row135772.done (And.intro Row135773.done (And.intro Row135774.done (And.intro Row135775.done (And.intro Row135776.done (Row135777.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135778.done (And.intro Row135779.done (And.intro Row135780.done (And.intro Row135781.done (And.intro Row135782.done (And.intro Row135783.done (And.intro Row135784.done (And.intro Row135785.done (And.intro Row135786.done (Row135787.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135788.done (And.intro Row135789.done (And.intro Row135790.done (And.intro Row135791.done (And.intro Row135792.done (And.intro Row135793.done (And.intro Row135794.done (And.intro Row135795.done (And.intro Row135796.done (Row135797.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135798.done (And.intro Row135799.done (And.intro Row135800.done (And.intro Row135801.done (And.intro Row135802.done (And.intro Row135803.done (And.intro Row135804.done (And.intro Row135805.done (And.intro Row135806.done (Row135807.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135808.done (And.intro Row135809.done (And.intro Row135810.done (And.intro Row135811.done (And.intro Row135812.done (And.intro Row135813.done (And.intro Row135814.done (And.intro Row135815.done (And.intro Row135816.done (Row135817.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135818.done (And.intro Row135819.done (And.intro Row135820.done (And.intro Row135821.done (And.intro Row135822.done (And.intro Row135823.done (And.intro Row135824.done (And.intro Row135825.done (And.intro Row135826.done (Row135827.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135828.done (And.intro Row135829.done (And.intro Row135830.done (And.intro Row135831.done (And.intro Row135832.done (And.intro Row135833.done (And.intro Row135834.done (And.intro Row135835.done (And.intro Row135836.done (Row135837.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135838.done (And.intro Row135839.done (And.intro Row135840.done (And.intro Row135841.done (And.intro Row135842.done (And.intro Row135843.done (And.intro Row135844.done (And.intro Row135845.done (And.intro Row135846.done (Row135847.done)))))))))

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
end Elkies28.ScalarShards.G022
