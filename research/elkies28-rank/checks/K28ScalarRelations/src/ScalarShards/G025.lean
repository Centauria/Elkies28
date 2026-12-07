import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28R072
import roots.K28R073
import roots.K28R074
import roots.K28R075

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G025
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem072 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C072.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N001.rawData,
    Elkies28.K28T00N009.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))))))))))))))))))))

private lemma mem073 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C073.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N001.rawData,
    Elkies28.K28T00N009.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))))))))

private lemma mem074 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C074.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N001.rawData,
    Elkies28.K28T00N009.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))))))

private lemma mem075 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C075.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N001.rawData,
    Elkies28.K28T00N009.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))))))

namespace Row136048
local instance : Fact (Nat.Prime 157037) := ⟨Elkies28.K28R072.datum066.prime⟩
noncomputable def split : SplitData 157037 where
  t0 := Elkies28.K28R072.datum066.translatedRoot
  t1 := Elkies28.K28R072.datum067.translatedRoot
  t2 := Elkies28.K28R072.datum068.translatedRoot
  exponent := Elkies28.K28R072.datum066.exponent
  root0 := Elkies28.K28R072.datum066.root
  root1 := Elkies28.K28R072.datum067.root
  root2 := Elkies28.K28R072.datum068.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136048)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14483, by decide⟩ ⟨14484, by decide⟩ ⟨14485, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136048) = [(14483, 2), (14484, 2), (14485, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum066 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum067 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum068 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R072.datum066 (mem072 Elkies28.K28R072.datum066 hm0) ⟨14483, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R072.datum067 (mem072 Elkies28.K28R072.datum067 hm1) ⟨14484, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R072.datum068 (mem072 Elkies28.K28R072.datum068 hm2) ⟨14485, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136048

namespace Row136049
local instance : Fact (Nat.Prime 157109) := ⟨Elkies28.K28R072.datum073.prime⟩
noncomputable def split : SplitData 157109 where
  t0 := Elkies28.K28R072.datum073.translatedRoot
  t1 := Elkies28.K28R072.datum074.translatedRoot
  t2 := Elkies28.K28R072.datum075.translatedRoot
  exponent := Elkies28.K28R072.datum073.exponent
  root0 := Elkies28.K28R072.datum073.root
  root1 := Elkies28.K28R072.datum074.root
  root2 := Elkies28.K28R072.datum075.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136049)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14490, by decide⟩ ⟨14491, by decide⟩ ⟨14492, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136049) = [(14490, 2), (14491, 2), (14492, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum073 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum074 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum075 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R072.datum073 (mem072 Elkies28.K28R072.datum073 hm0) ⟨14490, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R072.datum074 (mem072 Elkies28.K28R072.datum074 hm1) ⟨14491, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R072.datum075 (mem072 Elkies28.K28R072.datum075 hm2) ⟨14492, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136049

namespace Row136050
local instance : Fact (Nat.Prime 157271) := ⟨Elkies28.K28R072.datum087.prime⟩
noncomputable def split : SplitData 157271 where
  t0 := Elkies28.K28R072.datum087.translatedRoot
  t1 := Elkies28.K28R072.datum088.translatedRoot
  t2 := Elkies28.K28R072.datum089.translatedRoot
  exponent := Elkies28.K28R072.datum087.exponent
  root0 := Elkies28.K28R072.datum087.root
  root1 := Elkies28.K28R072.datum088.root
  root2 := Elkies28.K28R072.datum089.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136050)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14504, by decide⟩ ⟨14505, by decide⟩ ⟨14506, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136050) = [(14504, 2), (14505, 2), (14506, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum087 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum088 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum089 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R072.datum087 (mem072 Elkies28.K28R072.datum087 hm0) ⟨14504, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R072.datum088 (mem072 Elkies28.K28R072.datum088 hm1) ⟨14505, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R072.datum089 (mem072 Elkies28.K28R072.datum089 hm2) ⟨14506, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136050

namespace Row136051
local instance : Fact (Nat.Prime 157363) := ⟨Elkies28.K28R072.datum095.prime⟩
noncomputable def split : SplitData 157363 where
  t0 := Elkies28.K28R072.datum095.translatedRoot
  t1 := Elkies28.K28R072.datum096.translatedRoot
  t2 := Elkies28.K28R072.datum097.translatedRoot
  exponent := Elkies28.K28R072.datum095.exponent
  root0 := Elkies28.K28R072.datum095.root
  root1 := Elkies28.K28R072.datum096.root
  root2 := Elkies28.K28R072.datum097.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136051)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14512, by decide⟩ ⟨14513, by decide⟩ ⟨14514, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136051) = [(14512, 2), (14513, 2), (14514, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum095 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum096 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum097 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R072.datum095 (mem072 Elkies28.K28R072.datum095 hm0) ⟨14512, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R072.datum096 (mem072 Elkies28.K28R072.datum096 hm1) ⟨14513, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R072.datum097 (mem072 Elkies28.K28R072.datum097 hm2) ⟨14514, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136051

namespace Row136052
local instance : Fact (Nat.Prime 157411) := ⟨Elkies28.K28R072.datum099.prime⟩
noncomputable def split : SplitData 157411 where
  t0 := Elkies28.K28R072.datum099.translatedRoot
  t1 := Elkies28.K28R072.datum100.translatedRoot
  t2 := Elkies28.K28R072.datum101.translatedRoot
  exponent := Elkies28.K28R072.datum099.exponent
  root0 := Elkies28.K28R072.datum099.root
  root1 := Elkies28.K28R072.datum100.root
  root2 := Elkies28.K28R072.datum101.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136052)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14516, by decide⟩ ⟨14517, by decide⟩ ⟨14518, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136052) = [(14516, 2), (14517, 2), (14518, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum099 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum100 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum101 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R072.datum099 (mem072 Elkies28.K28R072.datum099 hm0) ⟨14516, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R072.datum100 (mem072 Elkies28.K28R072.datum100 hm1) ⟨14517, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R072.datum101 (mem072 Elkies28.K28R072.datum101 hm2) ⟨14518, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136052

namespace Row136053
local instance : Fact (Nat.Prime 157637) := ⟨Elkies28.K28R072.datum109.prime⟩
noncomputable def split : SplitData 157637 where
  t0 := Elkies28.K28R072.datum109.translatedRoot
  t1 := Elkies28.K28R072.datum110.translatedRoot
  t2 := Elkies28.K28R072.datum111.translatedRoot
  exponent := Elkies28.K28R072.datum109.exponent
  root0 := Elkies28.K28R072.datum109.root
  root1 := Elkies28.K28R072.datum110.root
  root2 := Elkies28.K28R072.datum111.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136053)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14526, by decide⟩ ⟨14527, by decide⟩ ⟨14528, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136053) = [(14526, 2), (14527, 2), (14528, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum109 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum110 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum111 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R072.datum109 (mem072 Elkies28.K28R072.datum109 hm0) ⟨14526, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R072.datum110 (mem072 Elkies28.K28R072.datum110 hm1) ⟨14527, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R072.datum111 (mem072 Elkies28.K28R072.datum111 hm2) ⟨14528, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136053

namespace Row136054
local instance : Fact (Nat.Prime 157877) := ⟨Elkies28.K28R072.datum120.prime⟩
noncomputable def split : SplitData 157877 where
  t0 := Elkies28.K28R072.datum120.translatedRoot
  t1 := Elkies28.K28R072.datum121.translatedRoot
  t2 := Elkies28.K28R072.datum122.translatedRoot
  exponent := Elkies28.K28R072.datum120.exponent
  root0 := Elkies28.K28R072.datum120.root
  root1 := Elkies28.K28R072.datum121.root
  root2 := Elkies28.K28R072.datum122.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136054)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14537, by decide⟩ ⟨14538, by decide⟩ ⟨14539, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136054) = [(14537, 2), (14538, 2), (14539, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum120 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum121 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum122 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R072.datum120 (mem072 Elkies28.K28R072.datum120 hm0) ⟨14537, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R072.datum121 (mem072 Elkies28.K28R072.datum121 hm1) ⟨14538, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R072.datum122 (mem072 Elkies28.K28R072.datum122 hm2) ⟨14539, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136054

namespace Row136055
local instance : Fact (Nat.Prime 157951) := ⟨Elkies28.K28R072.datum126.prime⟩
noncomputable def split : SplitData 157951 where
  t0 := Elkies28.K28R072.datum126.translatedRoot
  t1 := Elkies28.K28R072.datum127.translatedRoot
  t2 := Elkies28.K28R072.datum128.translatedRoot
  exponent := Elkies28.K28R072.datum126.exponent
  root0 := Elkies28.K28R072.datum126.root
  root1 := Elkies28.K28R072.datum127.root
  root2 := Elkies28.K28R072.datum128.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136055)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14543, by decide⟩ ⟨14544, by decide⟩ ⟨14545, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136055) = [(14543, 2), (14544, 2), (14545, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum126 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum127 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum128 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R072.datum126 (mem072 Elkies28.K28R072.datum126 hm0) ⟨14543, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R072.datum127 (mem072 Elkies28.K28R072.datum127 hm1) ⟨14544, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R072.datum128 (mem072 Elkies28.K28R072.datum128 hm2) ⟨14545, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136055

namespace Row136056
local instance : Fact (Nat.Prime 158017) := ⟨Elkies28.K28R072.datum133.prime⟩
noncomputable def split : SplitData 158017 where
  t0 := Elkies28.K28R072.datum133.translatedRoot
  t1 := Elkies28.K28R072.datum134.translatedRoot
  t2 := Elkies28.K28R072.datum135.translatedRoot
  exponent := Elkies28.K28R072.datum133.exponent
  root0 := Elkies28.K28R072.datum133.root
  root1 := Elkies28.K28R072.datum134.root
  root2 := Elkies28.K28R072.datum135.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136056)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14550, by decide⟩ ⟨14551, by decide⟩ ⟨14552, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136056) = [(14550, 2), (14551, 2), (14552, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum133 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum134 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum135 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R072.datum133 (mem072 Elkies28.K28R072.datum133 hm0) ⟨14550, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R072.datum134 (mem072 Elkies28.K28R072.datum134 hm1) ⟨14551, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R072.datum135 (mem072 Elkies28.K28R072.datum135 hm2) ⟨14552, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136056

namespace Row136057
local instance : Fact (Nat.Prime 158047) := ⟨Elkies28.K28R072.datum136.prime⟩
noncomputable def split : SplitData 158047 where
  t0 := Elkies28.K28R072.datum136.translatedRoot
  t1 := Elkies28.K28R072.datum137.translatedRoot
  t2 := Elkies28.K28R072.datum138.translatedRoot
  exponent := Elkies28.K28R072.datum136.exponent
  root0 := Elkies28.K28R072.datum136.root
  root1 := Elkies28.K28R072.datum137.root
  root2 := Elkies28.K28R072.datum138.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136057)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14553, by decide⟩ ⟨14554, by decide⟩ ⟨14555, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136057) = [(14553, 2), (14554, 2), (14555, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum136 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum137 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum138 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R072.datum136 (mem072 Elkies28.K28R072.datum136 hm0) ⟨14553, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R072.datum137 (mem072 Elkies28.K28R072.datum137 hm1) ⟨14554, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R072.datum138 (mem072 Elkies28.K28R072.datum138 hm2) ⟨14555, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136057

namespace Row136058
local instance : Fact (Nat.Prime 158129) := ⟨Elkies28.K28R072.datum141.prime⟩
noncomputable def split : SplitData 158129 where
  t0 := Elkies28.K28R072.datum141.translatedRoot
  t1 := Elkies28.K28R072.datum142.translatedRoot
  t2 := Elkies28.K28R072.datum143.translatedRoot
  exponent := Elkies28.K28R072.datum141.exponent
  root0 := Elkies28.K28R072.datum141.root
  root1 := Elkies28.K28R072.datum142.root
  root2 := Elkies28.K28R072.datum143.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136058)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14558, by decide⟩ ⟨14559, by decide⟩ ⟨14560, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136058) = [(14558, 2), (14559, 2), (14560, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum141 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum142 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum143 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R072.datum141 (mem072 Elkies28.K28R072.datum141 hm0) ⟨14558, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R072.datum142 (mem072 Elkies28.K28R072.datum142 hm1) ⟨14559, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R072.datum143 (mem072 Elkies28.K28R072.datum143 hm2) ⟨14560, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136058

namespace Row136059
local instance : Fact (Nat.Prime 158201) := ⟨Elkies28.K28R072.datum147.prime⟩
noncomputable def split : SplitData 158201 where
  t0 := Elkies28.K28R072.datum147.translatedRoot
  t1 := Elkies28.K28R072.datum148.translatedRoot
  t2 := Elkies28.K28R072.datum149.translatedRoot
  exponent := Elkies28.K28R072.datum147.exponent
  root0 := Elkies28.K28R072.datum147.root
  root1 := Elkies28.K28R072.datum148.root
  root2 := Elkies28.K28R072.datum149.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136059)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14564, by decide⟩ ⟨14565, by decide⟩ ⟨14566, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136059) = [(14564, 2), (14565, 2), (14566, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum147 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum148 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum149 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R072.datum147 (mem072 Elkies28.K28R072.datum147 hm0) ⟨14564, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R072.datum148 (mem072 Elkies28.K28R072.datum148 hm1) ⟨14565, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R072.datum149 (mem072 Elkies28.K28R072.datum149 hm2) ⟨14566, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136059

namespace Row136060
local instance : Fact (Nat.Prime 158227) := ⟨Elkies28.K28R072.datum151.prime⟩
noncomputable def split : SplitData 158227 where
  t0 := Elkies28.K28R072.datum151.translatedRoot
  t1 := Elkies28.K28R072.datum152.translatedRoot
  t2 := Elkies28.K28R072.datum153.translatedRoot
  exponent := Elkies28.K28R072.datum151.exponent
  root0 := Elkies28.K28R072.datum151.root
  root1 := Elkies28.K28R072.datum152.root
  root2 := Elkies28.K28R072.datum153.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136060)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14568, by decide⟩ ⟨14569, by decide⟩ ⟨14570, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136060) = [(14568, 2), (14569, 2), (14570, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum151 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum152 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum153 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R072.datum151 (mem072 Elkies28.K28R072.datum151 hm0) ⟨14568, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R072.datum152 (mem072 Elkies28.K28R072.datum152 hm1) ⟨14569, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R072.datum153 (mem072 Elkies28.K28R072.datum153 hm2) ⟨14570, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136060

namespace Row136061
local instance : Fact (Nat.Prime 158269) := ⟨Elkies28.K28R072.datum157.prime⟩
noncomputable def split : SplitData 158269 where
  t0 := Elkies28.K28R072.datum157.translatedRoot
  t1 := Elkies28.K28R072.datum158.translatedRoot
  t2 := Elkies28.K28R072.datum159.translatedRoot
  exponent := Elkies28.K28R072.datum157.exponent
  root0 := Elkies28.K28R072.datum157.root
  root1 := Elkies28.K28R072.datum158.root
  root2 := Elkies28.K28R072.datum159.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136061)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14574, by decide⟩ ⟨14575, by decide⟩ ⟨14576, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136061) = [(14574, 2), (14575, 2), (14576, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum157 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum158 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum159 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R072.datum157 (mem072 Elkies28.K28R072.datum157 hm0) ⟨14574, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R072.datum158 (mem072 Elkies28.K28R072.datum158 hm1) ⟨14575, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R072.datum159 (mem072 Elkies28.K28R072.datum159 hm2) ⟨14576, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136061

namespace Row136062
local instance : Fact (Nat.Prime 158329) := ⟨Elkies28.K28R072.datum160.prime⟩
noncomputable def split : SplitData 158329 where
  t0 := Elkies28.K28R072.datum160.translatedRoot
  t1 := Elkies28.K28R072.datum161.translatedRoot
  t2 := Elkies28.K28R072.datum162.translatedRoot
  exponent := Elkies28.K28R072.datum160.exponent
  root0 := Elkies28.K28R072.datum160.root
  root1 := Elkies28.K28R072.datum161.root
  root2 := Elkies28.K28R072.datum162.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136062)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14577, by decide⟩ ⟨14578, by decide⟩ ⟨14579, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136062) = [(14577, 2), (14578, 2), (14579, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum160 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum161 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum162 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R072.datum160 (mem072 Elkies28.K28R072.datum160 hm0) ⟨14577, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R072.datum161 (mem072 Elkies28.K28R072.datum161 hm1) ⟨14578, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R072.datum162 (mem072 Elkies28.K28R072.datum162 hm2) ⟨14579, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136062

namespace Row136063
local instance : Fact (Nat.Prime 158351) := ⟨Elkies28.K28R072.datum164.prime⟩
noncomputable def split : SplitData 158351 where
  t0 := Elkies28.K28R072.datum164.translatedRoot
  t1 := Elkies28.K28R072.datum165.translatedRoot
  t2 := Elkies28.K28R072.datum166.translatedRoot
  exponent := Elkies28.K28R072.datum164.exponent
  root0 := Elkies28.K28R072.datum164.root
  root1 := Elkies28.K28R072.datum165.root
  root2 := Elkies28.K28R072.datum166.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136063)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14581, by decide⟩ ⟨14582, by decide⟩ ⟨14583, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136063) = [(14581, 2), (14582, 2), (14583, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum164 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum165 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum166 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R072.datum164 (mem072 Elkies28.K28R072.datum164 hm0) ⟨14581, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R072.datum165 (mem072 Elkies28.K28R072.datum165 hm1) ⟨14582, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R072.datum166 (mem072 Elkies28.K28R072.datum166 hm2) ⟨14583, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136063

namespace Row136064
local instance : Fact (Nat.Prime 158359) := ⟨Elkies28.K28R072.datum167.prime⟩
noncomputable def split : SplitData 158359 where
  t0 := Elkies28.K28R072.datum167.translatedRoot
  t1 := Elkies28.K28R072.datum168.translatedRoot
  t2 := Elkies28.K28R072.datum169.translatedRoot
  exponent := Elkies28.K28R072.datum167.exponent
  root0 := Elkies28.K28R072.datum167.root
  root1 := Elkies28.K28R072.datum168.root
  root2 := Elkies28.K28R072.datum169.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136064)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14584, by decide⟩ ⟨14585, by decide⟩ ⟨14586, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136064) = [(14584, 2), (14585, 2), (14586, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum167 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum168 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum169 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R072.datum167 (mem072 Elkies28.K28R072.datum167 hm0) ⟨14584, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R072.datum168 (mem072 Elkies28.K28R072.datum168 hm1) ⟨14585, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R072.datum169 (mem072 Elkies28.K28R072.datum169 hm2) ⟨14586, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136064

namespace Row136065
local instance : Fact (Nat.Prime 158419) := ⟨Elkies28.K28R072.datum171.prime⟩
noncomputable def split : SplitData 158419 where
  t0 := Elkies28.K28R072.datum171.translatedRoot
  t1 := Elkies28.K28R072.datum172.translatedRoot
  t2 := Elkies28.K28R072.datum173.translatedRoot
  exponent := Elkies28.K28R072.datum171.exponent
  root0 := Elkies28.K28R072.datum171.root
  root1 := Elkies28.K28R072.datum172.root
  root2 := Elkies28.K28R072.datum173.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136065)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14588, by decide⟩ ⟨14589, by decide⟩ ⟨14590, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136065) = [(14588, 2), (14589, 2), (14590, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum171 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum172 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum173 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R072.datum171 (mem072 Elkies28.K28R072.datum171 hm0) ⟨14588, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R072.datum172 (mem072 Elkies28.K28R072.datum172 hm1) ⟨14589, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R072.datum173 (mem072 Elkies28.K28R072.datum173 hm2) ⟨14590, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136065

namespace Row136066
local instance : Fact (Nat.Prime 158429) := ⟨Elkies28.K28R072.datum174.prime⟩
noncomputable def split : SplitData 158429 where
  t0 := Elkies28.K28R072.datum174.translatedRoot
  t1 := Elkies28.K28R072.datum175.translatedRoot
  t2 := Elkies28.K28R072.datum176.translatedRoot
  exponent := Elkies28.K28R072.datum174.exponent
  root0 := Elkies28.K28R072.datum174.root
  root1 := Elkies28.K28R072.datum175.root
  root2 := Elkies28.K28R072.datum176.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136066)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14591, by decide⟩ ⟨14592, by decide⟩ ⟨14593, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136066) = [(14591, 2), (14592, 2), (14593, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum174 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum175 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum176 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R072.datum174 (mem072 Elkies28.K28R072.datum174 hm0) ⟨14591, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R072.datum175 (mem072 Elkies28.K28R072.datum175 hm1) ⟨14592, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R072.datum176 (mem072 Elkies28.K28R072.datum176 hm2) ⟨14593, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136066

namespace Row136067
local instance : Fact (Nat.Prime 158507) := ⟨Elkies28.K28R072.datum180.prime⟩
noncomputable def split : SplitData 158507 where
  t0 := Elkies28.K28R072.datum180.translatedRoot
  t1 := Elkies28.K28R072.datum181.translatedRoot
  t2 := Elkies28.K28R072.datum182.translatedRoot
  exponent := Elkies28.K28R072.datum180.exponent
  root0 := Elkies28.K28R072.datum180.root
  root1 := Elkies28.K28R072.datum181.root
  root2 := Elkies28.K28R072.datum182.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136067)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14597, by decide⟩ ⟨14598, by decide⟩ ⟨14599, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136067) = [(14597, 2), (14598, 2), (14599, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum180 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum181 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum182 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R072.datum180 (mem072 Elkies28.K28R072.datum180 hm0) ⟨14597, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R072.datum181 (mem072 Elkies28.K28R072.datum181 hm1) ⟨14598, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R072.datum182 (mem072 Elkies28.K28R072.datum182 hm2) ⟨14599, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136067

namespace Row136068
local instance : Fact (Nat.Prime 158519) := ⟨Elkies28.K28R072.datum183.prime⟩
noncomputable def split : SplitData 158519 where
  t0 := Elkies28.K28R072.datum183.translatedRoot
  t1 := Elkies28.K28R072.datum184.translatedRoot
  t2 := Elkies28.K28R072.datum185.translatedRoot
  exponent := Elkies28.K28R072.datum183.exponent
  root0 := Elkies28.K28R072.datum183.root
  root1 := Elkies28.K28R072.datum184.root
  root2 := Elkies28.K28R072.datum185.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136068)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14600, by decide⟩ ⟨14601, by decide⟩ ⟨14602, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136068) = [(14600, 2), (14601, 2), (14602, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum183 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum184 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum185 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R072.datum183 (mem073 Elkies28.K28R072.datum183 hm0) ⟨14600, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R072.datum184 (mem073 Elkies28.K28R072.datum184 hm1) ⟨14601, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R072.datum185 (mem073 Elkies28.K28R072.datum185 hm2) ⟨14602, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136068

namespace Row136069
local instance : Fact (Nat.Prime 158527) := ⟨Elkies28.K28R072.datum186.prime⟩
noncomputable def split : SplitData 158527 where
  t0 := Elkies28.K28R072.datum186.translatedRoot
  t1 := Elkies28.K28R072.datum187.translatedRoot
  t2 := Elkies28.K28R072.datum188.translatedRoot
  exponent := Elkies28.K28R072.datum186.exponent
  root0 := Elkies28.K28R072.datum186.root
  root1 := Elkies28.K28R072.datum187.root
  root2 := Elkies28.K28R072.datum188.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136069)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14603, by decide⟩ ⟨14604, by decide⟩ ⟨14605, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136069) = [(14603, 2), (14604, 2), (14605, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum186 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum187 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum188 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R072.datum186 (mem073 Elkies28.K28R072.datum186 hm0) ⟨14603, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R072.datum187 (mem073 Elkies28.K28R072.datum187 hm1) ⟨14604, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R072.datum188 (mem073 Elkies28.K28R072.datum188 hm2) ⟨14605, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136069

namespace Row136070
local instance : Fact (Nat.Prime 158617) := ⟨Elkies28.K28R072.datum194.prime⟩
noncomputable def split : SplitData 158617 where
  t0 := Elkies28.K28R072.datum194.translatedRoot
  t1 := Elkies28.K28R072.datum195.translatedRoot
  t2 := Elkies28.K28R072.datum196.translatedRoot
  exponent := Elkies28.K28R072.datum194.exponent
  root0 := Elkies28.K28R072.datum194.root
  root1 := Elkies28.K28R072.datum195.root
  root2 := Elkies28.K28R072.datum196.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136070)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14611, by decide⟩ ⟨14612, by decide⟩ ⟨14613, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136070) = [(14611, 2), (14612, 2), (14613, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum194 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum195 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum196 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R072.datum194 (mem073 Elkies28.K28R072.datum194 hm0) ⟨14611, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R072.datum195 (mem073 Elkies28.K28R072.datum195 hm1) ⟨14612, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R072.datum196 (mem073 Elkies28.K28R072.datum196 hm2) ⟨14613, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136070

namespace Row136071
local instance : Fact (Nat.Prime 158663) := ⟨Elkies28.K28R072.datum199.prime⟩
noncomputable def split : SplitData 158663 where
  t0 := Elkies28.K28R072.datum199.translatedRoot
  t1 := Elkies28.K28R073.datum000.translatedRoot
  t2 := Elkies28.K28R073.datum001.translatedRoot
  exponent := Elkies28.K28R072.datum199.exponent
  root0 := Elkies28.K28R072.datum199.root
  root1 := Elkies28.K28R073.datum000.root
  root2 := Elkies28.K28R073.datum001.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136071)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14616, by decide⟩ ⟨14617, by decide⟩ ⟨14618, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136071) = [(14616, 2), (14617, 2), (14618, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum199 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum000 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum001 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R072.datum199 (mem073 Elkies28.K28R072.datum199 hm0) ⟨14616, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R073.datum000 (mem073 Elkies28.K28R073.datum000 hm1) ⟨14617, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R073.datum001 (mem073 Elkies28.K28R073.datum001 hm2) ⟨14618, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136071

namespace Row136072
local instance : Fact (Nat.Prime 158759) := ⟨Elkies28.K28R073.datum004.prime⟩
noncomputable def split : SplitData 158759 where
  t0 := Elkies28.K28R073.datum004.translatedRoot
  t1 := Elkies28.K28R073.datum005.translatedRoot
  t2 := Elkies28.K28R073.datum006.translatedRoot
  exponent := Elkies28.K28R073.datum004.exponent
  root0 := Elkies28.K28R073.datum004.root
  root1 := Elkies28.K28R073.datum005.root
  root2 := Elkies28.K28R073.datum006.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136072)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14621, by decide⟩ ⟨14622, by decide⟩ ⟨14623, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136072) = [(14621, 2), (14622, 2), (14623, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum004 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum005 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum006 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R073.datum004 (mem073 Elkies28.K28R073.datum004 hm0) ⟨14621, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R073.datum005 (mem073 Elkies28.K28R073.datum005 hm1) ⟨14622, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R073.datum006 (mem073 Elkies28.K28R073.datum006 hm2) ⟨14623, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136072

namespace Row136073
local instance : Fact (Nat.Prime 158771) := ⟨Elkies28.K28R073.datum008.prime⟩
noncomputable def split : SplitData 158771 where
  t0 := Elkies28.K28R073.datum008.translatedRoot
  t1 := Elkies28.K28R073.datum009.translatedRoot
  t2 := Elkies28.K28R073.datum010.translatedRoot
  exponent := Elkies28.K28R073.datum008.exponent
  root0 := Elkies28.K28R073.datum008.root
  root1 := Elkies28.K28R073.datum009.root
  root2 := Elkies28.K28R073.datum010.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136073)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14625, by decide⟩ ⟨14626, by decide⟩ ⟨14627, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136073) = [(14625, 2), (14626, 2), (14627, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum008 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum009 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum010 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R073.datum008 (mem073 Elkies28.K28R073.datum008 hm0) ⟨14625, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R073.datum009 (mem073 Elkies28.K28R073.datum009 hm1) ⟨14626, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R073.datum010 (mem073 Elkies28.K28R073.datum010 hm2) ⟨14627, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136073

namespace Row136074
local instance : Fact (Nat.Prime 158909) := ⟨Elkies28.K28R073.datum018.prime⟩
noncomputable def split : SplitData 158909 where
  t0 := Elkies28.K28R073.datum018.translatedRoot
  t1 := Elkies28.K28R073.datum019.translatedRoot
  t2 := Elkies28.K28R073.datum020.translatedRoot
  exponent := Elkies28.K28R073.datum018.exponent
  root0 := Elkies28.K28R073.datum018.root
  root1 := Elkies28.K28R073.datum019.root
  root2 := Elkies28.K28R073.datum020.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136074)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14635, by decide⟩ ⟨14636, by decide⟩ ⟨14637, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136074) = [(14635, 2), (14636, 2), (14637, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum018 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum019 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum020 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R073.datum018 (mem073 Elkies28.K28R073.datum018 hm0) ⟨14635, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R073.datum019 (mem073 Elkies28.K28R073.datum019 hm1) ⟨14636, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R073.datum020 (mem073 Elkies28.K28R073.datum020 hm2) ⟨14637, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136074

namespace Row136075
local instance : Fact (Nat.Prime 159097) := ⟨Elkies28.K28R073.datum028.prime⟩
noncomputable def split : SplitData 159097 where
  t0 := Elkies28.K28R073.datum028.translatedRoot
  t1 := Elkies28.K28R073.datum029.translatedRoot
  t2 := Elkies28.K28R073.datum030.translatedRoot
  exponent := Elkies28.K28R073.datum028.exponent
  root0 := Elkies28.K28R073.datum028.root
  root1 := Elkies28.K28R073.datum029.root
  root2 := Elkies28.K28R073.datum030.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136075)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14645, by decide⟩ ⟨14646, by decide⟩ ⟨14647, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136075) = [(14645, 2), (14646, 2), (14647, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum028 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum029 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum030 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R073.datum028 (mem073 Elkies28.K28R073.datum028 hm0) ⟨14645, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R073.datum029 (mem073 Elkies28.K28R073.datum029 hm1) ⟨14646, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R073.datum030 (mem073 Elkies28.K28R073.datum030 hm2) ⟨14647, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136075

namespace Row136076
local instance : Fact (Nat.Prime 159113) := ⟨Elkies28.K28R073.datum031.prime⟩
noncomputable def split : SplitData 159113 where
  t0 := Elkies28.K28R073.datum031.translatedRoot
  t1 := Elkies28.K28R073.datum032.translatedRoot
  t2 := Elkies28.K28R073.datum033.translatedRoot
  exponent := Elkies28.K28R073.datum031.exponent
  root0 := Elkies28.K28R073.datum031.root
  root1 := Elkies28.K28R073.datum032.root
  root2 := Elkies28.K28R073.datum033.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136076)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14648, by decide⟩ ⟨14649, by decide⟩ ⟨14650, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136076) = [(14648, 2), (14649, 2), (14650, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum031 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum032 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum033 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R073.datum031 (mem073 Elkies28.K28R073.datum031 hm0) ⟨14648, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R073.datum032 (mem073 Elkies28.K28R073.datum032 hm1) ⟨14649, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R073.datum033 (mem073 Elkies28.K28R073.datum033 hm2) ⟨14650, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136076

namespace Row136077
local instance : Fact (Nat.Prime 159119) := ⟨Elkies28.K28R073.datum034.prime⟩
noncomputable def split : SplitData 159119 where
  t0 := Elkies28.K28R073.datum034.translatedRoot
  t1 := Elkies28.K28R073.datum035.translatedRoot
  t2 := Elkies28.K28R073.datum036.translatedRoot
  exponent := Elkies28.K28R073.datum034.exponent
  root0 := Elkies28.K28R073.datum034.root
  root1 := Elkies28.K28R073.datum035.root
  root2 := Elkies28.K28R073.datum036.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136077)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14651, by decide⟩ ⟨14652, by decide⟩ ⟨14653, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136077) = [(14651, 2), (14652, 2), (14653, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum034 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum035 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum036 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R073.datum034 (mem073 Elkies28.K28R073.datum034 hm0) ⟨14651, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R073.datum035 (mem073 Elkies28.K28R073.datum035 hm1) ⟨14652, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R073.datum036 (mem073 Elkies28.K28R073.datum036 hm2) ⟨14653, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136077

namespace Row136078
local instance : Fact (Nat.Prime 159179) := ⟨Elkies28.K28R073.datum040.prime⟩
noncomputable def split : SplitData 159179 where
  t0 := Elkies28.K28R073.datum040.translatedRoot
  t1 := Elkies28.K28R073.datum041.translatedRoot
  t2 := Elkies28.K28R073.datum042.translatedRoot
  exponent := Elkies28.K28R073.datum040.exponent
  root0 := Elkies28.K28R073.datum040.root
  root1 := Elkies28.K28R073.datum041.root
  root2 := Elkies28.K28R073.datum042.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136078)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14657, by decide⟩ ⟨14658, by decide⟩ ⟨14659, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136078) = [(14657, 2), (14658, 2), (14659, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum040 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum041 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum042 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R073.datum040 (mem073 Elkies28.K28R073.datum040 hm0) ⟨14657, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R073.datum041 (mem073 Elkies28.K28R073.datum041 hm1) ⟨14658, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R073.datum042 (mem073 Elkies28.K28R073.datum042 hm2) ⟨14659, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136078

namespace Row136079
local instance : Fact (Nat.Prime 159199) := ⟨Elkies28.K28R073.datum044.prime⟩
noncomputable def split : SplitData 159199 where
  t0 := Elkies28.K28R073.datum044.translatedRoot
  t1 := Elkies28.K28R073.datum045.translatedRoot
  t2 := Elkies28.K28R073.datum046.translatedRoot
  exponent := Elkies28.K28R073.datum044.exponent
  root0 := Elkies28.K28R073.datum044.root
  root1 := Elkies28.K28R073.datum045.root
  root2 := Elkies28.K28R073.datum046.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136079)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14661, by decide⟩ ⟨14662, by decide⟩ ⟨14663, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136079) = [(14661, 2), (14662, 2), (14663, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum044 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum045 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum046 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R073.datum044 (mem073 Elkies28.K28R073.datum044 hm0) ⟨14661, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R073.datum045 (mem073 Elkies28.K28R073.datum045 hm1) ⟨14662, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R073.datum046 (mem073 Elkies28.K28R073.datum046 hm2) ⟨14663, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136079

namespace Row136080
local instance : Fact (Nat.Prime 159403) := ⟨Elkies28.K28R073.datum057.prime⟩
noncomputable def split : SplitData 159403 where
  t0 := Elkies28.K28R073.datum057.translatedRoot
  t1 := Elkies28.K28R073.datum058.translatedRoot
  t2 := Elkies28.K28R073.datum059.translatedRoot
  exponent := Elkies28.K28R073.datum057.exponent
  root0 := Elkies28.K28R073.datum057.root
  root1 := Elkies28.K28R073.datum058.root
  root2 := Elkies28.K28R073.datum059.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136080)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14674, by decide⟩ ⟨14675, by decide⟩ ⟨14676, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136080) = [(14674, 2), (14675, 2), (14676, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum057 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum058 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum059 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R073.datum057 (mem073 Elkies28.K28R073.datum057 hm0) ⟨14674, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R073.datum058 (mem073 Elkies28.K28R073.datum058 hm1) ⟨14675, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R073.datum059 (mem073 Elkies28.K28R073.datum059 hm2) ⟨14676, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136080

namespace Row136081
local instance : Fact (Nat.Prime 159431) := ⟨Elkies28.K28R073.datum062.prime⟩
noncomputable def split : SplitData 159431 where
  t0 := Elkies28.K28R073.datum062.translatedRoot
  t1 := Elkies28.K28R073.datum063.translatedRoot
  t2 := Elkies28.K28R073.datum064.translatedRoot
  exponent := Elkies28.K28R073.datum062.exponent
  root0 := Elkies28.K28R073.datum062.root
  root1 := Elkies28.K28R073.datum063.root
  root2 := Elkies28.K28R073.datum064.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136081)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14679, by decide⟩ ⟨14680, by decide⟩ ⟨14681, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136081) = [(14679, 2), (14680, 2), (14681, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum062 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum063 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum064 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R073.datum062 (mem073 Elkies28.K28R073.datum062 hm0) ⟨14679, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R073.datum063 (mem073 Elkies28.K28R073.datum063 hm1) ⟨14680, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R073.datum064 (mem073 Elkies28.K28R073.datum064 hm2) ⟨14681, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136081

namespace Row136082
local instance : Fact (Nat.Prime 159541) := ⟨Elkies28.K28R073.datum069.prime⟩
noncomputable def split : SplitData 159541 where
  t0 := Elkies28.K28R073.datum069.translatedRoot
  t1 := Elkies28.K28R073.datum070.translatedRoot
  t2 := Elkies28.K28R073.datum071.translatedRoot
  exponent := Elkies28.K28R073.datum069.exponent
  root0 := Elkies28.K28R073.datum069.root
  root1 := Elkies28.K28R073.datum070.root
  root2 := Elkies28.K28R073.datum071.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136082)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14686, by decide⟩ ⟨14687, by decide⟩ ⟨14688, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136082) = [(14686, 2), (14687, 2), (14688, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum069 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum070 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum071 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R073.datum069 (mem073 Elkies28.K28R073.datum069 hm0) ⟨14686, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R073.datum070 (mem073 Elkies28.K28R073.datum070 hm1) ⟨14687, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R073.datum071 (mem073 Elkies28.K28R073.datum071 hm2) ⟨14688, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136082

namespace Row136083
local instance : Fact (Nat.Prime 159563) := ⟨Elkies28.K28R073.datum073.prime⟩
noncomputable def split : SplitData 159563 where
  t0 := Elkies28.K28R073.datum073.translatedRoot
  t1 := Elkies28.K28R073.datum074.translatedRoot
  t2 := Elkies28.K28R073.datum075.translatedRoot
  exponent := Elkies28.K28R073.datum073.exponent
  root0 := Elkies28.K28R073.datum073.root
  root1 := Elkies28.K28R073.datum074.root
  root2 := Elkies28.K28R073.datum075.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136083)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14690, by decide⟩ ⟨14691, by decide⟩ ⟨14692, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136083) = [(14690, 2), (14691, 2), (14692, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum073 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum074 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum075 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R073.datum073 (mem073 Elkies28.K28R073.datum073 hm0) ⟨14690, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R073.datum074 (mem073 Elkies28.K28R073.datum074 hm1) ⟨14691, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R073.datum075 (mem073 Elkies28.K28R073.datum075 hm2) ⟨14692, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136083

namespace Row136084
local instance : Fact (Nat.Prime 159683) := ⟨Elkies28.K28R073.datum082.prime⟩
noncomputable def split : SplitData 159683 where
  t0 := Elkies28.K28R073.datum082.translatedRoot
  t1 := Elkies28.K28R073.datum083.translatedRoot
  t2 := Elkies28.K28R073.datum084.translatedRoot
  exponent := Elkies28.K28R073.datum082.exponent
  root0 := Elkies28.K28R073.datum082.root
  root1 := Elkies28.K28R073.datum083.root
  root2 := Elkies28.K28R073.datum084.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136084)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14699, by decide⟩ ⟨14700, by decide⟩ ⟨14701, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136084) = [(14699, 2), (14700, 2), (14701, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum082 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum083 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum084 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R073.datum082 (mem073 Elkies28.K28R073.datum082 hm0) ⟨14699, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R073.datum083 (mem073 Elkies28.K28R073.datum083 hm1) ⟨14700, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R073.datum084 (mem073 Elkies28.K28R073.datum084 hm2) ⟨14701, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136084

namespace Row136085
local instance : Fact (Nat.Prime 159721) := ⟨Elkies28.K28R073.datum086.prime⟩
noncomputable def split : SplitData 159721 where
  t0 := Elkies28.K28R073.datum086.translatedRoot
  t1 := Elkies28.K28R073.datum087.translatedRoot
  t2 := Elkies28.K28R073.datum088.translatedRoot
  exponent := Elkies28.K28R073.datum086.exponent
  root0 := Elkies28.K28R073.datum086.root
  root1 := Elkies28.K28R073.datum087.root
  root2 := Elkies28.K28R073.datum088.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136085)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14703, by decide⟩ ⟨14704, by decide⟩ ⟨14705, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136085) = [(14703, 2), (14704, 2), (14705, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum086 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum087 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum088 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R073.datum086 (mem073 Elkies28.K28R073.datum086 hm0) ⟨14703, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R073.datum087 (mem073 Elkies28.K28R073.datum087 hm1) ⟨14704, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R073.datum088 (mem073 Elkies28.K28R073.datum088 hm2) ⟨14705, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136085

namespace Row136086
local instance : Fact (Nat.Prime 159779) := ⟨Elkies28.K28R073.datum092.prime⟩
noncomputable def split : SplitData 159779 where
  t0 := Elkies28.K28R073.datum092.translatedRoot
  t1 := Elkies28.K28R073.datum093.translatedRoot
  t2 := Elkies28.K28R073.datum094.translatedRoot
  exponent := Elkies28.K28R073.datum092.exponent
  root0 := Elkies28.K28R073.datum092.root
  root1 := Elkies28.K28R073.datum093.root
  root2 := Elkies28.K28R073.datum094.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136086)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14709, by decide⟩ ⟨14710, by decide⟩ ⟨14711, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136086) = [(14709, 2), (14710, 2), (14711, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum092 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum093 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum094 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R073.datum092 (mem073 Elkies28.K28R073.datum092 hm0) ⟨14709, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R073.datum093 (mem073 Elkies28.K28R073.datum093 hm1) ⟨14710, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R073.datum094 (mem073 Elkies28.K28R073.datum094 hm2) ⟨14711, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136086

namespace Row136087
local instance : Fact (Nat.Prime 159911) := ⟨Elkies28.K28R073.datum099.prime⟩
noncomputable def split : SplitData 159911 where
  t0 := Elkies28.K28R073.datum099.translatedRoot
  t1 := Elkies28.K28R073.datum100.translatedRoot
  t2 := Elkies28.K28R073.datum101.translatedRoot
  exponent := Elkies28.K28R073.datum099.exponent
  root0 := Elkies28.K28R073.datum099.root
  root1 := Elkies28.K28R073.datum100.root
  root2 := Elkies28.K28R073.datum101.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136087)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14716, by decide⟩ ⟨14717, by decide⟩ ⟨14718, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136087) = [(14716, 2), (14717, 2), (14718, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum099 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum100 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum101 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R073.datum099 (mem073 Elkies28.K28R073.datum099 hm0) ⟨14716, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R073.datum100 (mem073 Elkies28.K28R073.datum100 hm1) ⟨14717, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R073.datum101 (mem073 Elkies28.K28R073.datum101 hm2) ⟨14718, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136087

namespace Row136088
local instance : Fact (Nat.Prime 159979) := ⟨Elkies28.K28R073.datum104.prime⟩
noncomputable def split : SplitData 159979 where
  t0 := Elkies28.K28R073.datum104.translatedRoot
  t1 := Elkies28.K28R073.datum105.translatedRoot
  t2 := Elkies28.K28R073.datum106.translatedRoot
  exponent := Elkies28.K28R073.datum104.exponent
  root0 := Elkies28.K28R073.datum104.root
  root1 := Elkies28.K28R073.datum105.root
  root2 := Elkies28.K28R073.datum106.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136088)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14721, by decide⟩ ⟨14722, by decide⟩ ⟨14723, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136088) = [(14721, 2), (14722, 2), (14723, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum104 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum105 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum106 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R073.datum104 (mem073 Elkies28.K28R073.datum104 hm0) ⟨14721, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R073.datum105 (mem073 Elkies28.K28R073.datum105 hm1) ⟨14722, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R073.datum106 (mem073 Elkies28.K28R073.datum106 hm2) ⟨14723, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136088

namespace Row136089
local instance : Fact (Nat.Prime 160001) := ⟨Elkies28.K28R073.datum107.prime⟩
noncomputable def split : SplitData 160001 where
  t0 := Elkies28.K28R073.datum107.translatedRoot
  t1 := Elkies28.K28R073.datum108.translatedRoot
  t2 := Elkies28.K28R073.datum109.translatedRoot
  exponent := Elkies28.K28R073.datum107.exponent
  root0 := Elkies28.K28R073.datum107.root
  root1 := Elkies28.K28R073.datum108.root
  root2 := Elkies28.K28R073.datum109.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136089)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14724, by decide⟩ ⟨14725, by decide⟩ ⟨14726, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136089) = [(14724, 2), (14725, 2), (14726, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum107 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum108 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum109 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R073.datum107 (mem073 Elkies28.K28R073.datum107 hm0) ⟨14724, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R073.datum108 (mem073 Elkies28.K28R073.datum108 hm1) ⟨14725, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R073.datum109 (mem073 Elkies28.K28R073.datum109 hm2) ⟨14726, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136089

namespace Row136090
local instance : Fact (Nat.Prime 160079) := ⟨Elkies28.K28R073.datum116.prime⟩
noncomputable def split : SplitData 160079 where
  t0 := Elkies28.K28R073.datum116.translatedRoot
  t1 := Elkies28.K28R073.datum117.translatedRoot
  t2 := Elkies28.K28R073.datum118.translatedRoot
  exponent := Elkies28.K28R073.datum116.exponent
  root0 := Elkies28.K28R073.datum116.root
  root1 := Elkies28.K28R073.datum117.root
  root2 := Elkies28.K28R073.datum118.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136090)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14733, by decide⟩ ⟨14734, by decide⟩ ⟨14735, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136090) = [(14733, 2), (14734, 2), (14735, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum116 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum117 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum118 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R073.datum116 (mem073 Elkies28.K28R073.datum116 hm0) ⟨14733, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R073.datum117 (mem073 Elkies28.K28R073.datum117 hm1) ⟨14734, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R073.datum118 (mem073 Elkies28.K28R073.datum118 hm2) ⟨14735, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136090

namespace Row136091
local instance : Fact (Nat.Prime 160183) := ⟨Elkies28.K28R073.datum122.prime⟩
noncomputable def split : SplitData 160183 where
  t0 := Elkies28.K28R073.datum122.translatedRoot
  t1 := Elkies28.K28R073.datum123.translatedRoot
  t2 := Elkies28.K28R073.datum124.translatedRoot
  exponent := Elkies28.K28R073.datum122.exponent
  root0 := Elkies28.K28R073.datum122.root
  root1 := Elkies28.K28R073.datum123.root
  root2 := Elkies28.K28R073.datum124.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136091)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14739, by decide⟩ ⟨14740, by decide⟩ ⟨14741, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136091) = [(14739, 2), (14740, 2), (14741, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum122 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum123 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum124 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R073.datum122 (mem073 Elkies28.K28R073.datum122 hm0) ⟨14739, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R073.datum123 (mem073 Elkies28.K28R073.datum123 hm1) ⟨14740, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R073.datum124 (mem073 Elkies28.K28R073.datum124 hm2) ⟨14741, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136091

namespace Row136092
local instance : Fact (Nat.Prime 160309) := ⟨Elkies28.K28R073.datum128.prime⟩
noncomputable def split : SplitData 160309 where
  t0 := Elkies28.K28R073.datum128.translatedRoot
  t1 := Elkies28.K28R073.datum129.translatedRoot
  t2 := Elkies28.K28R073.datum130.translatedRoot
  exponent := Elkies28.K28R073.datum128.exponent
  root0 := Elkies28.K28R073.datum128.root
  root1 := Elkies28.K28R073.datum129.root
  root2 := Elkies28.K28R073.datum130.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136092)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14745, by decide⟩ ⟨14746, by decide⟩ ⟨14747, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136092) = [(14745, 2), (14746, 2), (14747, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum128 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum129 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum130 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R073.datum128 (mem073 Elkies28.K28R073.datum128 hm0) ⟨14745, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R073.datum129 (mem073 Elkies28.K28R073.datum129 hm1) ⟨14746, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R073.datum130 (mem073 Elkies28.K28R073.datum130 hm2) ⟨14747, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136092

namespace Row136093
local instance : Fact (Nat.Prime 160367) := ⟨Elkies28.K28R073.datum134.prime⟩
noncomputable def split : SplitData 160367 where
  t0 := Elkies28.K28R073.datum134.translatedRoot
  t1 := Elkies28.K28R073.datum135.translatedRoot
  t2 := Elkies28.K28R073.datum136.translatedRoot
  exponent := Elkies28.K28R073.datum134.exponent
  root0 := Elkies28.K28R073.datum134.root
  root1 := Elkies28.K28R073.datum135.root
  root2 := Elkies28.K28R073.datum136.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136093)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14751, by decide⟩ ⟨14752, by decide⟩ ⟨14753, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136093) = [(14751, 2), (14752, 2), (14753, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum134 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum135 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum136 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R073.datum134 (mem073 Elkies28.K28R073.datum134 hm0) ⟨14751, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R073.datum135 (mem073 Elkies28.K28R073.datum135 hm1) ⟨14752, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R073.datum136 (mem073 Elkies28.K28R073.datum136 hm2) ⟨14753, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136093

namespace Row136094
local instance : Fact (Nat.Prime 160481) := ⟨Elkies28.K28R073.datum142.prime⟩
noncomputable def split : SplitData 160481 where
  t0 := Elkies28.K28R073.datum142.translatedRoot
  t1 := Elkies28.K28R073.datum143.translatedRoot
  t2 := Elkies28.K28R073.datum144.translatedRoot
  exponent := Elkies28.K28R073.datum142.exponent
  root0 := Elkies28.K28R073.datum142.root
  root1 := Elkies28.K28R073.datum143.root
  root2 := Elkies28.K28R073.datum144.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136094)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14759, by decide⟩ ⟨14760, by decide⟩ ⟨14761, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136094) = [(14759, 2), (14760, 2), (14761, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum142 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum143 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum144 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R073.datum142 (mem073 Elkies28.K28R073.datum142 hm0) ⟨14759, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R073.datum143 (mem073 Elkies28.K28R073.datum143 hm1) ⟨14760, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R073.datum144 (mem073 Elkies28.K28R073.datum144 hm2) ⟨14761, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136094

namespace Row136095
local instance : Fact (Nat.Prime 160499) := ⟨Elkies28.K28R073.datum146.prime⟩
noncomputable def split : SplitData 160499 where
  t0 := Elkies28.K28R073.datum146.translatedRoot
  t1 := Elkies28.K28R073.datum147.translatedRoot
  t2 := Elkies28.K28R073.datum148.translatedRoot
  exponent := Elkies28.K28R073.datum146.exponent
  root0 := Elkies28.K28R073.datum146.root
  root1 := Elkies28.K28R073.datum147.root
  root2 := Elkies28.K28R073.datum148.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136095)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14763, by decide⟩ ⟨14764, by decide⟩ ⟨14765, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136095) = [(14763, 2), (14764, 2), (14765, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum146 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum147 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum148 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R073.datum146 (mem073 Elkies28.K28R073.datum146 hm0) ⟨14763, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R073.datum147 (mem073 Elkies28.K28R073.datum147 hm1) ⟨14764, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R073.datum148 (mem073 Elkies28.K28R073.datum148 hm2) ⟨14765, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136095

namespace Row136096
local instance : Fact (Nat.Prime 160541) := ⟨Elkies28.K28R073.datum150.prime⟩
noncomputable def split : SplitData 160541 where
  t0 := Elkies28.K28R073.datum150.translatedRoot
  t1 := Elkies28.K28R073.datum151.translatedRoot
  t2 := Elkies28.K28R073.datum152.translatedRoot
  exponent := Elkies28.K28R073.datum150.exponent
  root0 := Elkies28.K28R073.datum150.root
  root1 := Elkies28.K28R073.datum151.root
  root2 := Elkies28.K28R073.datum152.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136096)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14767, by decide⟩ ⟨14768, by decide⟩ ⟨14769, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136096) = [(14767, 2), (14768, 2), (14769, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum150 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum151 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum152 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R073.datum150 (mem073 Elkies28.K28R073.datum150 hm0) ⟨14767, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R073.datum151 (mem073 Elkies28.K28R073.datum151 hm1) ⟨14768, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R073.datum152 (mem073 Elkies28.K28R073.datum152 hm2) ⟨14769, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136096

namespace Row136097
local instance : Fact (Nat.Prime 160603) := ⟨Elkies28.K28R073.datum154.prime⟩
noncomputable def split : SplitData 160603 where
  t0 := Elkies28.K28R073.datum154.translatedRoot
  t1 := Elkies28.K28R073.datum155.translatedRoot
  t2 := Elkies28.K28R073.datum156.translatedRoot
  exponent := Elkies28.K28R073.datum154.exponent
  root0 := Elkies28.K28R073.datum154.root
  root1 := Elkies28.K28R073.datum155.root
  root2 := Elkies28.K28R073.datum156.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136097)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14771, by decide⟩ ⟨14772, by decide⟩ ⟨14773, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136097) = [(14771, 2), (14772, 2), (14773, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum154 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum155 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum156 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R073.datum154 (mem073 Elkies28.K28R073.datum154 hm0) ⟨14771, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R073.datum155 (mem073 Elkies28.K28R073.datum155 hm1) ⟨14772, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R073.datum156 (mem073 Elkies28.K28R073.datum156 hm2) ⟨14773, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136097

namespace Row136098
local instance : Fact (Nat.Prime 160669) := ⟨Elkies28.K28R073.datum158.prime⟩
noncomputable def split : SplitData 160669 where
  t0 := Elkies28.K28R073.datum158.translatedRoot
  t1 := Elkies28.K28R073.datum159.translatedRoot
  t2 := Elkies28.K28R073.datum160.translatedRoot
  exponent := Elkies28.K28R073.datum158.exponent
  root0 := Elkies28.K28R073.datum158.root
  root1 := Elkies28.K28R073.datum159.root
  root2 := Elkies28.K28R073.datum160.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136098)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14775, by decide⟩ ⟨14776, by decide⟩ ⟨14777, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136098) = [(14775, 2), (14776, 2), (14777, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum158 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum159 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum160 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R073.datum158 (mem073 Elkies28.K28R073.datum158 hm0) ⟨14775, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R073.datum159 (mem073 Elkies28.K28R073.datum159 hm1) ⟨14776, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R073.datum160 (mem073 Elkies28.K28R073.datum160 hm2) ⟨14777, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136098

namespace Row136099
local instance : Fact (Nat.Prime 160697) := ⟨Elkies28.K28R073.datum162.prime⟩
noncomputable def split : SplitData 160697 where
  t0 := Elkies28.K28R073.datum162.translatedRoot
  t1 := Elkies28.K28R073.datum163.translatedRoot
  t2 := Elkies28.K28R073.datum164.translatedRoot
  exponent := Elkies28.K28R073.datum162.exponent
  root0 := Elkies28.K28R073.datum162.root
  root1 := Elkies28.K28R073.datum163.root
  root2 := Elkies28.K28R073.datum164.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136099)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14779, by decide⟩ ⟨14780, by decide⟩ ⟨14781, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136099) = [(14779, 2), (14780, 2), (14781, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum162 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum163 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum164 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R073.datum162 (mem073 Elkies28.K28R073.datum162 hm0) ⟨14779, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R073.datum163 (mem073 Elkies28.K28R073.datum163 hm1) ⟨14780, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R073.datum164 (mem073 Elkies28.K28R073.datum164 hm2) ⟨14781, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136099

namespace Row136100
local instance : Fact (Nat.Prime 160861) := ⟨Elkies28.K28R073.datum172.prime⟩
noncomputable def split : SplitData 160861 where
  t0 := Elkies28.K28R073.datum172.translatedRoot
  t1 := Elkies28.K28R073.datum173.translatedRoot
  t2 := Elkies28.K28R073.datum174.translatedRoot
  exponent := Elkies28.K28R073.datum172.exponent
  root0 := Elkies28.K28R073.datum172.root
  root1 := Elkies28.K28R073.datum173.root
  root2 := Elkies28.K28R073.datum174.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136100)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14789, by decide⟩ ⟨14790, by decide⟩ ⟨14791, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136100) = [(14789, 2), (14790, 2), (14791, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum172 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum173 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum174 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R073.datum172 (mem073 Elkies28.K28R073.datum172 hm0) ⟨14789, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R073.datum173 (mem073 Elkies28.K28R073.datum173 hm1) ⟨14790, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R073.datum174 (mem073 Elkies28.K28R073.datum174 hm2) ⟨14791, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136100

namespace Row136101
local instance : Fact (Nat.Prime 160879) := ⟨Elkies28.K28R073.datum176.prime⟩
noncomputable def split : SplitData 160879 where
  t0 := Elkies28.K28R073.datum176.translatedRoot
  t1 := Elkies28.K28R073.datum177.translatedRoot
  t2 := Elkies28.K28R073.datum178.translatedRoot
  exponent := Elkies28.K28R073.datum176.exponent
  root0 := Elkies28.K28R073.datum176.root
  root1 := Elkies28.K28R073.datum177.root
  root2 := Elkies28.K28R073.datum178.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136101)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14793, by decide⟩ ⟨14794, by decide⟩ ⟨14795, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136101) = [(14793, 2), (14794, 2), (14795, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum176 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum177 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum178 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R073.datum176 (mem073 Elkies28.K28R073.datum176 hm0) ⟨14793, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R073.datum177 (mem073 Elkies28.K28R073.datum177 hm1) ⟨14794, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R073.datum178 (mem073 Elkies28.K28R073.datum178 hm2) ⟨14795, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136101

namespace Row136102
local instance : Fact (Nat.Prime 160907) := ⟨Elkies28.K28R073.datum180.prime⟩
noncomputable def split : SplitData 160907 where
  t0 := Elkies28.K28R073.datum180.translatedRoot
  t1 := Elkies28.K28R073.datum181.translatedRoot
  t2 := Elkies28.K28R073.datum182.translatedRoot
  exponent := Elkies28.K28R073.datum180.exponent
  root0 := Elkies28.K28R073.datum180.root
  root1 := Elkies28.K28R073.datum181.root
  root2 := Elkies28.K28R073.datum182.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136102)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14797, by decide⟩ ⟨14798, by decide⟩ ⟨14799, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136102) = [(14797, 2), (14798, 2), (14799, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum180 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum181 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum182 ∈ Elkies28.K28C073.rawData := by simp [Elkies28.K28C073.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R073.datum180 (mem073 Elkies28.K28R073.datum180 hm0) ⟨14797, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R073.datum181 (mem073 Elkies28.K28R073.datum181 hm1) ⟨14798, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R073.datum182 (mem073 Elkies28.K28R073.datum182 hm2) ⟨14799, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136102

namespace Row136103
local instance : Fact (Nat.Prime 161017) := ⟨Elkies28.K28R073.datum188.prime⟩
noncomputable def split : SplitData 161017 where
  t0 := Elkies28.K28R073.datum188.translatedRoot
  t1 := Elkies28.K28R073.datum189.translatedRoot
  t2 := Elkies28.K28R073.datum190.translatedRoot
  exponent := Elkies28.K28R073.datum188.exponent
  root0 := Elkies28.K28R073.datum188.root
  root1 := Elkies28.K28R073.datum189.root
  root2 := Elkies28.K28R073.datum190.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136103)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14805, by decide⟩ ⟨14806, by decide⟩ ⟨14807, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136103) = [(14805, 2), (14806, 2), (14807, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum188 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum189 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum190 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R073.datum188 (mem074 Elkies28.K28R073.datum188 hm0) ⟨14805, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R073.datum189 (mem074 Elkies28.K28R073.datum189 hm1) ⟨14806, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R073.datum190 (mem074 Elkies28.K28R073.datum190 hm2) ⟨14807, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136103

namespace Row136104
local instance : Fact (Nat.Prime 161149) := ⟨Elkies28.K28R073.datum199.prime⟩
noncomputable def split : SplitData 161149 where
  t0 := Elkies28.K28R073.datum199.translatedRoot
  t1 := Elkies28.K28R074.datum000.translatedRoot
  t2 := Elkies28.K28R074.datum001.translatedRoot
  exponent := Elkies28.K28R073.datum199.exponent
  root0 := Elkies28.K28R073.datum199.root
  root1 := Elkies28.K28R074.datum000.root
  root2 := Elkies28.K28R074.datum001.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136104)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14816, by decide⟩ ⟨14817, by decide⟩ ⟨14818, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136104) = [(14816, 2), (14817, 2), (14818, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum199 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum000 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum001 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R073.datum199 (mem074 Elkies28.K28R073.datum199 hm0) ⟨14816, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R074.datum000 (mem074 Elkies28.K28R074.datum000 hm1) ⟨14817, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R074.datum001 (mem074 Elkies28.K28R074.datum001 hm2) ⟨14818, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136104

namespace Row136105
local instance : Fact (Nat.Prime 161233) := ⟨Elkies28.K28R074.datum004.prime⟩
noncomputable def split : SplitData 161233 where
  t0 := Elkies28.K28R074.datum004.translatedRoot
  t1 := Elkies28.K28R074.datum005.translatedRoot
  t2 := Elkies28.K28R074.datum006.translatedRoot
  exponent := Elkies28.K28R074.datum004.exponent
  root0 := Elkies28.K28R074.datum004.root
  root1 := Elkies28.K28R074.datum005.root
  root2 := Elkies28.K28R074.datum006.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136105)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14821, by decide⟩ ⟨14822, by decide⟩ ⟨14823, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136105) = [(14821, 2), (14822, 2), (14823, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum004 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum005 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum006 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R074.datum004 (mem074 Elkies28.K28R074.datum004 hm0) ⟨14821, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R074.datum005 (mem074 Elkies28.K28R074.datum005 hm1) ⟨14822, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R074.datum006 (mem074 Elkies28.K28R074.datum006 hm2) ⟨14823, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136105

namespace Row136106
local instance : Fact (Nat.Prime 161323) := ⟨Elkies28.K28R074.datum011.prime⟩
noncomputable def split : SplitData 161323 where
  t0 := Elkies28.K28R074.datum011.translatedRoot
  t1 := Elkies28.K28R074.datum012.translatedRoot
  t2 := Elkies28.K28R074.datum013.translatedRoot
  exponent := Elkies28.K28R074.datum011.exponent
  root0 := Elkies28.K28R074.datum011.root
  root1 := Elkies28.K28R074.datum012.root
  root2 := Elkies28.K28R074.datum013.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136106)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14828, by decide⟩ ⟨14829, by decide⟩ ⟨14830, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136106) = [(14828, 2), (14829, 2), (14830, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum011 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum012 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum013 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R074.datum011 (mem074 Elkies28.K28R074.datum011 hm0) ⟨14828, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R074.datum012 (mem074 Elkies28.K28R074.datum012 hm1) ⟨14829, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R074.datum013 (mem074 Elkies28.K28R074.datum013 hm2) ⟨14830, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136106

namespace Row136107
local instance : Fact (Nat.Prime 161387) := ⟨Elkies28.K28R074.datum019.prime⟩
noncomputable def split : SplitData 161387 where
  t0 := Elkies28.K28R074.datum019.translatedRoot
  t1 := Elkies28.K28R074.datum020.translatedRoot
  t2 := Elkies28.K28R074.datum021.translatedRoot
  exponent := Elkies28.K28R074.datum019.exponent
  root0 := Elkies28.K28R074.datum019.root
  root1 := Elkies28.K28R074.datum020.root
  root2 := Elkies28.K28R074.datum021.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136107)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14836, by decide⟩ ⟨14837, by decide⟩ ⟨14838, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136107) = [(14836, 2), (14837, 2), (14838, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum019 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum020 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum021 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R074.datum019 (mem074 Elkies28.K28R074.datum019 hm0) ⟨14836, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R074.datum020 (mem074 Elkies28.K28R074.datum020 hm1) ⟨14837, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R074.datum021 (mem074 Elkies28.K28R074.datum021 hm2) ⟨14838, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136107

namespace Row136108
local instance : Fact (Nat.Prime 161507) := ⟨Elkies28.K28R074.datum026.prime⟩
noncomputable def split : SplitData 161507 where
  t0 := Elkies28.K28R074.datum026.translatedRoot
  t1 := Elkies28.K28R074.datum027.translatedRoot
  t2 := Elkies28.K28R074.datum028.translatedRoot
  exponent := Elkies28.K28R074.datum026.exponent
  root0 := Elkies28.K28R074.datum026.root
  root1 := Elkies28.K28R074.datum027.root
  root2 := Elkies28.K28R074.datum028.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136108)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14843, by decide⟩ ⟨14844, by decide⟩ ⟨14845, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136108) = [(14843, 2), (14844, 2), (14845, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum026 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum027 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum028 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R074.datum026 (mem074 Elkies28.K28R074.datum026 hm0) ⟨14843, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R074.datum027 (mem074 Elkies28.K28R074.datum027 hm1) ⟨14844, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R074.datum028 (mem074 Elkies28.K28R074.datum028 hm2) ⟨14845, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136108

namespace Row136109
local instance : Fact (Nat.Prime 161561) := ⟨Elkies28.K28R074.datum031.prime⟩
noncomputable def split : SplitData 161561 where
  t0 := Elkies28.K28R074.datum031.translatedRoot
  t1 := Elkies28.K28R074.datum032.translatedRoot
  t2 := Elkies28.K28R074.datum033.translatedRoot
  exponent := Elkies28.K28R074.datum031.exponent
  root0 := Elkies28.K28R074.datum031.root
  root1 := Elkies28.K28R074.datum032.root
  root2 := Elkies28.K28R074.datum033.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136109)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14848, by decide⟩ ⟨14849, by decide⟩ ⟨14850, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136109) = [(14848, 2), (14849, 2), (14850, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum031 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum032 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum033 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R074.datum031 (mem074 Elkies28.K28R074.datum031 hm0) ⟨14848, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R074.datum032 (mem074 Elkies28.K28R074.datum032 hm1) ⟨14849, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R074.datum033 (mem074 Elkies28.K28R074.datum033 hm2) ⟨14850, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136109

namespace Row136110
local instance : Fact (Nat.Prime 161627) := ⟨Elkies28.K28R074.datum038.prime⟩
noncomputable def split : SplitData 161627 where
  t0 := Elkies28.K28R074.datum038.translatedRoot
  t1 := Elkies28.K28R074.datum039.translatedRoot
  t2 := Elkies28.K28R074.datum040.translatedRoot
  exponent := Elkies28.K28R074.datum038.exponent
  root0 := Elkies28.K28R074.datum038.root
  root1 := Elkies28.K28R074.datum039.root
  root2 := Elkies28.K28R074.datum040.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136110)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14855, by decide⟩ ⟨14856, by decide⟩ ⟨14857, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136110) = [(14855, 2), (14856, 2), (14857, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum038 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum039 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum040 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R074.datum038 (mem074 Elkies28.K28R074.datum038 hm0) ⟨14855, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R074.datum039 (mem074 Elkies28.K28R074.datum039 hm1) ⟨14856, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R074.datum040 (mem074 Elkies28.K28R074.datum040 hm2) ⟨14857, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136110

namespace Row136111
local instance : Fact (Nat.Prime 161659) := ⟨Elkies28.K28R074.datum041.prime⟩
noncomputable def split : SplitData 161659 where
  t0 := Elkies28.K28R074.datum041.translatedRoot
  t1 := Elkies28.K28R074.datum042.translatedRoot
  t2 := Elkies28.K28R074.datum043.translatedRoot
  exponent := Elkies28.K28R074.datum041.exponent
  root0 := Elkies28.K28R074.datum041.root
  root1 := Elkies28.K28R074.datum042.root
  root2 := Elkies28.K28R074.datum043.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136111)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14858, by decide⟩ ⟨14859, by decide⟩ ⟨14860, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136111) = [(14858, 2), (14859, 2), (14860, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum041 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum042 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum043 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R074.datum041 (mem074 Elkies28.K28R074.datum041 hm0) ⟨14858, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R074.datum042 (mem074 Elkies28.K28R074.datum042 hm1) ⟨14859, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R074.datum043 (mem074 Elkies28.K28R074.datum043 hm2) ⟨14860, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136111

namespace Row136112
local instance : Fact (Nat.Prime 161741) := ⟨Elkies28.K28R074.datum047.prime⟩
noncomputable def split : SplitData 161741 where
  t0 := Elkies28.K28R074.datum047.translatedRoot
  t1 := Elkies28.K28R074.datum048.translatedRoot
  t2 := Elkies28.K28R074.datum049.translatedRoot
  exponent := Elkies28.K28R074.datum047.exponent
  root0 := Elkies28.K28R074.datum047.root
  root1 := Elkies28.K28R074.datum048.root
  root2 := Elkies28.K28R074.datum049.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136112)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14864, by decide⟩ ⟨14865, by decide⟩ ⟨14866, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136112) = [(14864, 2), (14865, 2), (14866, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum047 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum048 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum049 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R074.datum047 (mem074 Elkies28.K28R074.datum047 hm0) ⟨14864, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R074.datum048 (mem074 Elkies28.K28R074.datum048 hm1) ⟨14865, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R074.datum049 (mem074 Elkies28.K28R074.datum049 hm2) ⟨14866, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136112

namespace Row136113
local instance : Fact (Nat.Prime 161969) := ⟨Elkies28.K28R074.datum061.prime⟩
noncomputable def split : SplitData 161969 where
  t0 := Elkies28.K28R074.datum061.translatedRoot
  t1 := Elkies28.K28R074.datum062.translatedRoot
  t2 := Elkies28.K28R074.datum063.translatedRoot
  exponent := Elkies28.K28R074.datum061.exponent
  root0 := Elkies28.K28R074.datum061.root
  root1 := Elkies28.K28R074.datum062.root
  root2 := Elkies28.K28R074.datum063.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136113)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14878, by decide⟩ ⟨14879, by decide⟩ ⟨14880, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136113) = [(14878, 2), (14879, 2), (14880, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum061 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum062 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum063 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R074.datum061 (mem074 Elkies28.K28R074.datum061 hm0) ⟨14878, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R074.datum062 (mem074 Elkies28.K28R074.datum062 hm1) ⟨14879, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R074.datum063 (mem074 Elkies28.K28R074.datum063 hm2) ⟨14880, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136113

namespace Row136114
local instance : Fact (Nat.Prime 162109) := ⟨Elkies28.K28R074.datum067.prime⟩
noncomputable def split : SplitData 162109 where
  t0 := Elkies28.K28R074.datum067.translatedRoot
  t1 := Elkies28.K28R074.datum068.translatedRoot
  t2 := Elkies28.K28R074.datum069.translatedRoot
  exponent := Elkies28.K28R074.datum067.exponent
  root0 := Elkies28.K28R074.datum067.root
  root1 := Elkies28.K28R074.datum068.root
  root2 := Elkies28.K28R074.datum069.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136114)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14884, by decide⟩ ⟨14885, by decide⟩ ⟨14886, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136114) = [(14884, 2), (14885, 2), (14886, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum067 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum068 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum069 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R074.datum067 (mem074 Elkies28.K28R074.datum067 hm0) ⟨14884, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R074.datum068 (mem074 Elkies28.K28R074.datum068 hm1) ⟨14885, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R074.datum069 (mem074 Elkies28.K28R074.datum069 hm2) ⟨14886, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136114

namespace Row136115
local instance : Fact (Nat.Prime 162277) := ⟨Elkies28.K28R074.datum075.prime⟩
noncomputable def split : SplitData 162277 where
  t0 := Elkies28.K28R074.datum075.translatedRoot
  t1 := Elkies28.K28R074.datum076.translatedRoot
  t2 := Elkies28.K28R074.datum077.translatedRoot
  exponent := Elkies28.K28R074.datum075.exponent
  root0 := Elkies28.K28R074.datum075.root
  root1 := Elkies28.K28R074.datum076.root
  root2 := Elkies28.K28R074.datum077.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136115)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14892, by decide⟩ ⟨14893, by decide⟩ ⟨14894, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136115) = [(14892, 2), (14893, 2), (14894, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum075 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum076 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum077 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R074.datum075 (mem074 Elkies28.K28R074.datum075 hm0) ⟨14892, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R074.datum076 (mem074 Elkies28.K28R074.datum076 hm1) ⟨14893, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R074.datum077 (mem074 Elkies28.K28R074.datum077 hm2) ⟨14894, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136115

namespace Row136116
local instance : Fact (Nat.Prime 162391) := ⟨Elkies28.K28R074.datum080.prime⟩
noncomputable def split : SplitData 162391 where
  t0 := Elkies28.K28R074.datum080.translatedRoot
  t1 := Elkies28.K28R074.datum081.translatedRoot
  t2 := Elkies28.K28R074.datum082.translatedRoot
  exponent := Elkies28.K28R074.datum080.exponent
  root0 := Elkies28.K28R074.datum080.root
  root1 := Elkies28.K28R074.datum081.root
  root2 := Elkies28.K28R074.datum082.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136116)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14897, by decide⟩ ⟨14898, by decide⟩ ⟨14899, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136116) = [(14897, 2), (14898, 2), (14899, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum080 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum081 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum082 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R074.datum080 (mem074 Elkies28.K28R074.datum080 hm0) ⟨14897, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R074.datum081 (mem074 Elkies28.K28R074.datum081 hm1) ⟨14898, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R074.datum082 (mem074 Elkies28.K28R074.datum082 hm2) ⟨14899, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136116

namespace Row136117
local instance : Fact (Nat.Prime 162493) := ⟨Elkies28.K28R074.datum085.prime⟩
noncomputable def split : SplitData 162493 where
  t0 := Elkies28.K28R074.datum085.translatedRoot
  t1 := Elkies28.K28R074.datum086.translatedRoot
  t2 := Elkies28.K28R074.datum087.translatedRoot
  exponent := Elkies28.K28R074.datum085.exponent
  root0 := Elkies28.K28R074.datum085.root
  root1 := Elkies28.K28R074.datum086.root
  root2 := Elkies28.K28R074.datum087.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136117)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14902, by decide⟩ ⟨14903, by decide⟩ ⟨14904, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136117) = [(14902, 2), (14903, 2), (14904, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum085 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum086 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum087 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R074.datum085 (mem074 Elkies28.K28R074.datum085 hm0) ⟨14902, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R074.datum086 (mem074 Elkies28.K28R074.datum086 hm1) ⟨14903, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R074.datum087 (mem074 Elkies28.K28R074.datum087 hm2) ⟨14904, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136117

namespace Row136118
local instance : Fact (Nat.Prime 162523) := ⟨Elkies28.K28R074.datum090.prime⟩
noncomputable def split : SplitData 162523 where
  t0 := Elkies28.K28R074.datum090.translatedRoot
  t1 := Elkies28.K28R074.datum091.translatedRoot
  t2 := Elkies28.K28R074.datum092.translatedRoot
  exponent := Elkies28.K28R074.datum090.exponent
  root0 := Elkies28.K28R074.datum090.root
  root1 := Elkies28.K28R074.datum091.root
  root2 := Elkies28.K28R074.datum092.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136118)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14907, by decide⟩ ⟨14908, by decide⟩ ⟨14909, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136118) = [(14907, 2), (14908, 2), (14909, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum090 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum091 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum092 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R074.datum090 (mem074 Elkies28.K28R074.datum090 hm0) ⟨14907, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R074.datum091 (mem074 Elkies28.K28R074.datum091 hm1) ⟨14908, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R074.datum092 (mem074 Elkies28.K28R074.datum092 hm2) ⟨14909, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136118

namespace Row136119
local instance : Fact (Nat.Prime 162563) := ⟨Elkies28.K28R074.datum096.prime⟩
noncomputable def split : SplitData 162563 where
  t0 := Elkies28.K28R074.datum096.translatedRoot
  t1 := Elkies28.K28R074.datum097.translatedRoot
  t2 := Elkies28.K28R074.datum098.translatedRoot
  exponent := Elkies28.K28R074.datum096.exponent
  root0 := Elkies28.K28R074.datum096.root
  root1 := Elkies28.K28R074.datum097.root
  root2 := Elkies28.K28R074.datum098.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136119)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14913, by decide⟩ ⟨14914, by decide⟩ ⟨14915, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136119) = [(14913, 2), (14914, 2), (14915, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum096 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum097 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum098 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R074.datum096 (mem074 Elkies28.K28R074.datum096 hm0) ⟨14913, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R074.datum097 (mem074 Elkies28.K28R074.datum097 hm1) ⟨14914, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R074.datum098 (mem074 Elkies28.K28R074.datum098 hm2) ⟨14915, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136119

namespace Row136120
local instance : Fact (Nat.Prime 162611) := ⟨Elkies28.K28R074.datum101.prime⟩
noncomputable def split : SplitData 162611 where
  t0 := Elkies28.K28R074.datum101.translatedRoot
  t1 := Elkies28.K28R074.datum102.translatedRoot
  t2 := Elkies28.K28R074.datum103.translatedRoot
  exponent := Elkies28.K28R074.datum101.exponent
  root0 := Elkies28.K28R074.datum101.root
  root1 := Elkies28.K28R074.datum102.root
  root2 := Elkies28.K28R074.datum103.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136120)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14918, by decide⟩ ⟨14919, by decide⟩ ⟨14920, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136120) = [(14918, 2), (14919, 2), (14920, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum101 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum102 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum103 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R074.datum101 (mem074 Elkies28.K28R074.datum101 hm0) ⟨14918, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R074.datum102 (mem074 Elkies28.K28R074.datum102 hm1) ⟨14919, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R074.datum103 (mem074 Elkies28.K28R074.datum103 hm2) ⟨14920, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136120

namespace Row136121
local instance : Fact (Nat.Prime 162691) := ⟨Elkies28.K28R074.datum109.prime⟩
noncomputable def split : SplitData 162691 where
  t0 := Elkies28.K28R074.datum109.translatedRoot
  t1 := Elkies28.K28R074.datum110.translatedRoot
  t2 := Elkies28.K28R074.datum111.translatedRoot
  exponent := Elkies28.K28R074.datum109.exponent
  root0 := Elkies28.K28R074.datum109.root
  root1 := Elkies28.K28R074.datum110.root
  root2 := Elkies28.K28R074.datum111.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136121)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14926, by decide⟩ ⟨14927, by decide⟩ ⟨14928, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136121) = [(14926, 2), (14927, 2), (14928, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum109 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum110 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum111 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R074.datum109 (mem074 Elkies28.K28R074.datum109 hm0) ⟨14926, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R074.datum110 (mem074 Elkies28.K28R074.datum110 hm1) ⟨14927, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R074.datum111 (mem074 Elkies28.K28R074.datum111 hm2) ⟨14928, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136121

namespace Row136122
local instance : Fact (Nat.Prime 162751) := ⟨Elkies28.K28R074.datum117.prime⟩
noncomputable def split : SplitData 162751 where
  t0 := Elkies28.K28R074.datum117.translatedRoot
  t1 := Elkies28.K28R074.datum118.translatedRoot
  t2 := Elkies28.K28R074.datum119.translatedRoot
  exponent := Elkies28.K28R074.datum117.exponent
  root0 := Elkies28.K28R074.datum117.root
  root1 := Elkies28.K28R074.datum118.root
  root2 := Elkies28.K28R074.datum119.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136122)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14934, by decide⟩ ⟨14935, by decide⟩ ⟨14936, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136122) = [(14934, 2), (14935, 2), (14936, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum117 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum118 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum119 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R074.datum117 (mem074 Elkies28.K28R074.datum117 hm0) ⟨14934, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R074.datum118 (mem074 Elkies28.K28R074.datum118 hm1) ⟨14935, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R074.datum119 (mem074 Elkies28.K28R074.datum119 hm2) ⟨14936, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136122

namespace Row136123
local instance : Fact (Nat.Prime 162901) := ⟨Elkies28.K28R074.datum127.prime⟩
noncomputable def split : SplitData 162901 where
  t0 := Elkies28.K28R074.datum127.translatedRoot
  t1 := Elkies28.K28R074.datum128.translatedRoot
  t2 := Elkies28.K28R074.datum129.translatedRoot
  exponent := Elkies28.K28R074.datum127.exponent
  root0 := Elkies28.K28R074.datum127.root
  root1 := Elkies28.K28R074.datum128.root
  root2 := Elkies28.K28R074.datum129.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136123)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14944, by decide⟩ ⟨14945, by decide⟩ ⟨14946, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136123) = [(14944, 2), (14945, 2), (14946, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum127 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum128 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum129 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R074.datum127 (mem074 Elkies28.K28R074.datum127 hm0) ⟨14944, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R074.datum128 (mem074 Elkies28.K28R074.datum128 hm1) ⟨14945, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R074.datum129 (mem074 Elkies28.K28R074.datum129 hm2) ⟨14946, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136123

namespace Row136124
local instance : Fact (Nat.Prime 162917) := ⟨Elkies28.K28R074.datum130.prime⟩
noncomputable def split : SplitData 162917 where
  t0 := Elkies28.K28R074.datum130.translatedRoot
  t1 := Elkies28.K28R074.datum131.translatedRoot
  t2 := Elkies28.K28R074.datum132.translatedRoot
  exponent := Elkies28.K28R074.datum130.exponent
  root0 := Elkies28.K28R074.datum130.root
  root1 := Elkies28.K28R074.datum131.root
  root2 := Elkies28.K28R074.datum132.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136124)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14947, by decide⟩ ⟨14948, by decide⟩ ⟨14949, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136124) = [(14947, 2), (14948, 2), (14949, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum130 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum131 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum132 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R074.datum130 (mem074 Elkies28.K28R074.datum130 hm0) ⟨14947, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R074.datum131 (mem074 Elkies28.K28R074.datum131 hm1) ⟨14948, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R074.datum132 (mem074 Elkies28.K28R074.datum132 hm2) ⟨14949, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136124

namespace Row136125
local instance : Fact (Nat.Prime 162947) := ⟨Elkies28.K28R074.datum133.prime⟩
noncomputable def split : SplitData 162947 where
  t0 := Elkies28.K28R074.datum133.translatedRoot
  t1 := Elkies28.K28R074.datum134.translatedRoot
  t2 := Elkies28.K28R074.datum135.translatedRoot
  exponent := Elkies28.K28R074.datum133.exponent
  root0 := Elkies28.K28R074.datum133.root
  root1 := Elkies28.K28R074.datum134.root
  root2 := Elkies28.K28R074.datum135.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136125)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14950, by decide⟩ ⟨14951, by decide⟩ ⟨14952, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136125) = [(14950, 2), (14951, 2), (14952, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum133 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum134 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum135 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R074.datum133 (mem074 Elkies28.K28R074.datum133 hm0) ⟨14950, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R074.datum134 (mem074 Elkies28.K28R074.datum134 hm1) ⟨14951, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R074.datum135 (mem074 Elkies28.K28R074.datum135 hm2) ⟨14952, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136125

namespace Row136126
local instance : Fact (Nat.Prime 162973) := ⟨Elkies28.K28R074.datum137.prime⟩
noncomputable def split : SplitData 162973 where
  t0 := Elkies28.K28R074.datum137.translatedRoot
  t1 := Elkies28.K28R074.datum138.translatedRoot
  t2 := Elkies28.K28R074.datum139.translatedRoot
  exponent := Elkies28.K28R074.datum137.exponent
  root0 := Elkies28.K28R074.datum137.root
  root1 := Elkies28.K28R074.datum138.root
  root2 := Elkies28.K28R074.datum139.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136126)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14954, by decide⟩ ⟨14955, by decide⟩ ⟨14956, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136126) = [(14954, 2), (14955, 2), (14956, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum137 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum138 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum139 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R074.datum137 (mem074 Elkies28.K28R074.datum137 hm0) ⟨14954, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R074.datum138 (mem074 Elkies28.K28R074.datum138 hm1) ⟨14955, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R074.datum139 (mem074 Elkies28.K28R074.datum139 hm2) ⟨14956, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136126

namespace Row136127
local instance : Fact (Nat.Prime 162989) := ⟨Elkies28.K28R074.datum140.prime⟩
noncomputable def split : SplitData 162989 where
  t0 := Elkies28.K28R074.datum140.translatedRoot
  t1 := Elkies28.K28R074.datum141.translatedRoot
  t2 := Elkies28.K28R074.datum142.translatedRoot
  exponent := Elkies28.K28R074.datum140.exponent
  root0 := Elkies28.K28R074.datum140.root
  root1 := Elkies28.K28R074.datum141.root
  root2 := Elkies28.K28R074.datum142.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136127)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14957, by decide⟩ ⟨14958, by decide⟩ ⟨14959, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136127) = [(14957, 2), (14958, 2), (14959, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum140 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum141 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum142 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R074.datum140 (mem074 Elkies28.K28R074.datum140 hm0) ⟨14957, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R074.datum141 (mem074 Elkies28.K28R074.datum141 hm1) ⟨14958, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R074.datum142 (mem074 Elkies28.K28R074.datum142 hm2) ⟨14959, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136127

namespace Row136128
local instance : Fact (Nat.Prime 163019) := ⟨Elkies28.K28R074.datum144.prime⟩
noncomputable def split : SplitData 163019 where
  t0 := Elkies28.K28R074.datum144.translatedRoot
  t1 := Elkies28.K28R074.datum145.translatedRoot
  t2 := Elkies28.K28R074.datum146.translatedRoot
  exponent := Elkies28.K28R074.datum144.exponent
  root0 := Elkies28.K28R074.datum144.root
  root1 := Elkies28.K28R074.datum145.root
  root2 := Elkies28.K28R074.datum146.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136128)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14961, by decide⟩ ⟨14962, by decide⟩ ⟨14963, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136128) = [(14961, 2), (14962, 2), (14963, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum144 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum145 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum146 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R074.datum144 (mem074 Elkies28.K28R074.datum144 hm0) ⟨14961, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R074.datum145 (mem074 Elkies28.K28R074.datum145 hm1) ⟨14962, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R074.datum146 (mem074 Elkies28.K28R074.datum146 hm2) ⟨14963, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136128

namespace Row136129
local instance : Fact (Nat.Prime 163109) := ⟨Elkies28.K28R074.datum149.prime⟩
noncomputable def split : SplitData 163109 where
  t0 := Elkies28.K28R074.datum149.translatedRoot
  t1 := Elkies28.K28R074.datum150.translatedRoot
  t2 := Elkies28.K28R074.datum151.translatedRoot
  exponent := Elkies28.K28R074.datum149.exponent
  root0 := Elkies28.K28R074.datum149.root
  root1 := Elkies28.K28R074.datum150.root
  root2 := Elkies28.K28R074.datum151.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136129)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14966, by decide⟩ ⟨14967, by decide⟩ ⟨14968, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136129) = [(14966, 2), (14967, 2), (14968, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum149 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum150 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum151 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R074.datum149 (mem074 Elkies28.K28R074.datum149 hm0) ⟨14966, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R074.datum150 (mem074 Elkies28.K28R074.datum150 hm1) ⟨14967, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R074.datum151 (mem074 Elkies28.K28R074.datum151 hm2) ⟨14968, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136129

namespace Row136130
local instance : Fact (Nat.Prime 163169) := ⟨Elkies28.K28R074.datum157.prime⟩
noncomputable def split : SplitData 163169 where
  t0 := Elkies28.K28R074.datum157.translatedRoot
  t1 := Elkies28.K28R074.datum158.translatedRoot
  t2 := Elkies28.K28R074.datum159.translatedRoot
  exponent := Elkies28.K28R074.datum157.exponent
  root0 := Elkies28.K28R074.datum157.root
  root1 := Elkies28.K28R074.datum158.root
  root2 := Elkies28.K28R074.datum159.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136130)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14974, by decide⟩ ⟨14975, by decide⟩ ⟨14976, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136130) = [(14974, 2), (14975, 2), (14976, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum157 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum158 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum159 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R074.datum157 (mem074 Elkies28.K28R074.datum157 hm0) ⟨14974, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R074.datum158 (mem074 Elkies28.K28R074.datum158 hm1) ⟨14975, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R074.datum159 (mem074 Elkies28.K28R074.datum159 hm2) ⟨14976, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136130

namespace Row136131
local instance : Fact (Nat.Prime 163249) := ⟨Elkies28.K28R074.datum164.prime⟩
noncomputable def split : SplitData 163249 where
  t0 := Elkies28.K28R074.datum164.translatedRoot
  t1 := Elkies28.K28R074.datum165.translatedRoot
  t2 := Elkies28.K28R074.datum166.translatedRoot
  exponent := Elkies28.K28R074.datum164.exponent
  root0 := Elkies28.K28R074.datum164.root
  root1 := Elkies28.K28R074.datum165.root
  root2 := Elkies28.K28R074.datum166.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136131)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14981, by decide⟩ ⟨14982, by decide⟩ ⟨14983, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136131) = [(14981, 2), (14982, 2), (14983, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum164 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum165 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum166 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R074.datum164 (mem074 Elkies28.K28R074.datum164 hm0) ⟨14981, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R074.datum165 (mem074 Elkies28.K28R074.datum165 hm1) ⟨14982, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R074.datum166 (mem074 Elkies28.K28R074.datum166 hm2) ⟨14983, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136131

namespace Row136132
local instance : Fact (Nat.Prime 163409) := ⟨Elkies28.K28R074.datum171.prime⟩
noncomputable def split : SplitData 163409 where
  t0 := Elkies28.K28R074.datum171.translatedRoot
  t1 := Elkies28.K28R074.datum172.translatedRoot
  t2 := Elkies28.K28R074.datum173.translatedRoot
  exponent := Elkies28.K28R074.datum171.exponent
  root0 := Elkies28.K28R074.datum171.root
  root1 := Elkies28.K28R074.datum172.root
  root2 := Elkies28.K28R074.datum173.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136132)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14988, by decide⟩ ⟨14989, by decide⟩ ⟨14990, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136132) = [(14988, 2), (14989, 2), (14990, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum171 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum172 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum173 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R074.datum171 (mem074 Elkies28.K28R074.datum171 hm0) ⟨14988, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R074.datum172 (mem074 Elkies28.K28R074.datum172 hm1) ⟨14989, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R074.datum173 (mem074 Elkies28.K28R074.datum173 hm2) ⟨14990, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136132

namespace Row136133
local instance : Fact (Nat.Prime 163469) := ⟨Elkies28.K28R074.datum177.prime⟩
noncomputable def split : SplitData 163469 where
  t0 := Elkies28.K28R074.datum177.translatedRoot
  t1 := Elkies28.K28R074.datum178.translatedRoot
  t2 := Elkies28.K28R074.datum179.translatedRoot
  exponent := Elkies28.K28R074.datum177.exponent
  root0 := Elkies28.K28R074.datum177.root
  root1 := Elkies28.K28R074.datum178.root
  root2 := Elkies28.K28R074.datum179.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136133)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14994, by decide⟩ ⟨14995, by decide⟩ ⟨14996, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136133) = [(14994, 2), (14995, 2), (14996, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum177 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum178 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum179 ∈ Elkies28.K28C074.rawData := by simp [Elkies28.K28C074.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R074.datum177 (mem074 Elkies28.K28R074.datum177 hm0) ⟨14994, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R074.datum178 (mem074 Elkies28.K28R074.datum178 hm1) ⟨14995, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R074.datum179 (mem074 Elkies28.K28R074.datum179 hm2) ⟨14996, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136133

namespace Row136134
local instance : Fact (Nat.Prime 163567) := ⟨Elkies28.K28R074.datum183.prime⟩
noncomputable def split : SplitData 163567 where
  t0 := Elkies28.K28R074.datum183.translatedRoot
  t1 := Elkies28.K28R074.datum184.translatedRoot
  t2 := Elkies28.K28R074.datum185.translatedRoot
  exponent := Elkies28.K28R074.datum183.exponent
  root0 := Elkies28.K28R074.datum183.root
  root1 := Elkies28.K28R074.datum184.root
  root2 := Elkies28.K28R074.datum185.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136134)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15000, by decide⟩ ⟨15001, by decide⟩ ⟨15002, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136134) = [(15000, 2), (15001, 2), (15002, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum183 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum184 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum185 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R074.datum183 (mem075 Elkies28.K28R074.datum183 hm0) ⟨15000, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R074.datum184 (mem075 Elkies28.K28R074.datum184 hm1) ⟨15001, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R074.datum185 (mem075 Elkies28.K28R074.datum185 hm2) ⟨15002, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136134

namespace Row136135
local instance : Fact (Nat.Prime 163661) := ⟨Elkies28.K28R074.datum190.prime⟩
noncomputable def split : SplitData 163661 where
  t0 := Elkies28.K28R074.datum190.translatedRoot
  t1 := Elkies28.K28R074.datum191.translatedRoot
  t2 := Elkies28.K28R074.datum192.translatedRoot
  exponent := Elkies28.K28R074.datum190.exponent
  root0 := Elkies28.K28R074.datum190.root
  root1 := Elkies28.K28R074.datum191.root
  root2 := Elkies28.K28R074.datum192.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136135)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15007, by decide⟩ ⟨15008, by decide⟩ ⟨15009, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136135) = [(15007, 2), (15008, 2), (15009, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum190 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum191 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum192 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R074.datum190 (mem075 Elkies28.K28R074.datum190 hm0) ⟨15007, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R074.datum191 (mem075 Elkies28.K28R074.datum191 hm1) ⟨15008, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R074.datum192 (mem075 Elkies28.K28R074.datum192 hm2) ⟨15009, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136135

namespace Row136136
local instance : Fact (Nat.Prime 163673) := ⟨Elkies28.K28R074.datum193.prime⟩
noncomputable def split : SplitData 163673 where
  t0 := Elkies28.K28R074.datum193.translatedRoot
  t1 := Elkies28.K28R074.datum194.translatedRoot
  t2 := Elkies28.K28R074.datum195.translatedRoot
  exponent := Elkies28.K28R074.datum193.exponent
  root0 := Elkies28.K28R074.datum193.root
  root1 := Elkies28.K28R074.datum194.root
  root2 := Elkies28.K28R074.datum195.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136136)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15010, by decide⟩ ⟨15011, by decide⟩ ⟨15012, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136136) = [(15010, 2), (15011, 2), (15012, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum193 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum194 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum195 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R074.datum193 (mem075 Elkies28.K28R074.datum193 hm0) ⟨15010, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R074.datum194 (mem075 Elkies28.K28R074.datum194 hm1) ⟨15011, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R074.datum195 (mem075 Elkies28.K28R074.datum195 hm2) ⟨15012, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136136

namespace Row136137
local instance : Fact (Nat.Prime 163729) := ⟨Elkies28.K28R074.datum198.prime⟩
noncomputable def split : SplitData 163729 where
  t0 := Elkies28.K28R074.datum198.translatedRoot
  t1 := Elkies28.K28R074.datum199.translatedRoot
  t2 := Elkies28.K28R075.datum000.translatedRoot
  exponent := Elkies28.K28R074.datum198.exponent
  root0 := Elkies28.K28R074.datum198.root
  root1 := Elkies28.K28R074.datum199.root
  root2 := Elkies28.K28R075.datum000.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136137)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15015, by decide⟩ ⟨15016, by decide⟩ ⟨15017, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136137) = [(15015, 2), (15016, 2), (15017, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum198 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R074.datum199 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum000 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R074.datum198 (mem075 Elkies28.K28R074.datum198 hm0) ⟨15015, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R074.datum199 (mem075 Elkies28.K28R074.datum199 hm1) ⟨15016, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R075.datum000 (mem075 Elkies28.K28R075.datum000 hm2) ⟨15017, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136137

namespace Row136138
local instance : Fact (Nat.Prime 163733) := ⟨Elkies28.K28R075.datum001.prime⟩
noncomputable def split : SplitData 163733 where
  t0 := Elkies28.K28R075.datum001.translatedRoot
  t1 := Elkies28.K28R075.datum002.translatedRoot
  t2 := Elkies28.K28R075.datum003.translatedRoot
  exponent := Elkies28.K28R075.datum001.exponent
  root0 := Elkies28.K28R075.datum001.root
  root1 := Elkies28.K28R075.datum002.root
  root2 := Elkies28.K28R075.datum003.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136138)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15018, by decide⟩ ⟨15019, by decide⟩ ⟨15020, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136138) = [(15018, 2), (15019, 2), (15020, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum001 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum002 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum003 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R075.datum001 (mem075 Elkies28.K28R075.datum001 hm0) ⟨15018, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R075.datum002 (mem075 Elkies28.K28R075.datum002 hm1) ⟨15019, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R075.datum003 (mem075 Elkies28.K28R075.datum003 hm2) ⟨15020, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136138

namespace Row136139
local instance : Fact (Nat.Prime 163741) := ⟨Elkies28.K28R075.datum004.prime⟩
noncomputable def split : SplitData 163741 where
  t0 := Elkies28.K28R075.datum004.translatedRoot
  t1 := Elkies28.K28R075.datum005.translatedRoot
  t2 := Elkies28.K28R075.datum006.translatedRoot
  exponent := Elkies28.K28R075.datum004.exponent
  root0 := Elkies28.K28R075.datum004.root
  root1 := Elkies28.K28R075.datum005.root
  root2 := Elkies28.K28R075.datum006.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136139)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15021, by decide⟩ ⟨15022, by decide⟩ ⟨15023, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136139) = [(15021, 2), (15022, 2), (15023, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum004 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum005 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum006 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R075.datum004 (mem075 Elkies28.K28R075.datum004 hm0) ⟨15021, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R075.datum005 (mem075 Elkies28.K28R075.datum005 hm1) ⟨15022, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R075.datum006 (mem075 Elkies28.K28R075.datum006 hm2) ⟨15023, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136139

namespace Row136140
local instance : Fact (Nat.Prime 163771) := ⟨Elkies28.K28R075.datum007.prime⟩
noncomputable def split : SplitData 163771 where
  t0 := Elkies28.K28R075.datum007.translatedRoot
  t1 := Elkies28.K28R075.datum008.translatedRoot
  t2 := Elkies28.K28R075.datum009.translatedRoot
  exponent := Elkies28.K28R075.datum007.exponent
  root0 := Elkies28.K28R075.datum007.root
  root1 := Elkies28.K28R075.datum008.root
  root2 := Elkies28.K28R075.datum009.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136140)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15024, by decide⟩ ⟨15025, by decide⟩ ⟨15026, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136140) = [(15024, 2), (15025, 2), (15026, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum007 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum008 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum009 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R075.datum007 (mem075 Elkies28.K28R075.datum007 hm0) ⟨15024, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R075.datum008 (mem075 Elkies28.K28R075.datum008 hm1) ⟨15025, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R075.datum009 (mem075 Elkies28.K28R075.datum009 hm2) ⟨15026, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136140

namespace Row136141
local instance : Fact (Nat.Prime 163781) := ⟨Elkies28.K28R075.datum010.prime⟩
noncomputable def split : SplitData 163781 where
  t0 := Elkies28.K28R075.datum010.translatedRoot
  t1 := Elkies28.K28R075.datum011.translatedRoot
  t2 := Elkies28.K28R075.datum012.translatedRoot
  exponent := Elkies28.K28R075.datum010.exponent
  root0 := Elkies28.K28R075.datum010.root
  root1 := Elkies28.K28R075.datum011.root
  root2 := Elkies28.K28R075.datum012.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136141)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15027, by decide⟩ ⟨15028, by decide⟩ ⟨15029, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136141) = [(15027, 2), (15028, 2), (15029, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum010 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum011 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum012 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R075.datum010 (mem075 Elkies28.K28R075.datum010 hm0) ⟨15027, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R075.datum011 (mem075 Elkies28.K28R075.datum011 hm1) ⟨15028, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R075.datum012 (mem075 Elkies28.K28R075.datum012 hm2) ⟨15029, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136141

namespace Row136142
local instance : Fact (Nat.Prime 163811) := ⟨Elkies28.K28R075.datum014.prime⟩
noncomputable def split : SplitData 163811 where
  t0 := Elkies28.K28R075.datum014.translatedRoot
  t1 := Elkies28.K28R075.datum015.translatedRoot
  t2 := Elkies28.K28R075.datum016.translatedRoot
  exponent := Elkies28.K28R075.datum014.exponent
  root0 := Elkies28.K28R075.datum014.root
  root1 := Elkies28.K28R075.datum015.root
  root2 := Elkies28.K28R075.datum016.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136142)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15031, by decide⟩ ⟨15032, by decide⟩ ⟨15033, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136142) = [(15031, 2), (15032, 2), (15033, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum014 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum015 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum016 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R075.datum014 (mem075 Elkies28.K28R075.datum014 hm0) ⟨15031, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R075.datum015 (mem075 Elkies28.K28R075.datum015 hm1) ⟨15032, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R075.datum016 (mem075 Elkies28.K28R075.datum016 hm2) ⟨15033, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136142

namespace Row136143
local instance : Fact (Nat.Prime 163861) := ⟨Elkies28.K28R075.datum020.prime⟩
noncomputable def split : SplitData 163861 where
  t0 := Elkies28.K28R075.datum020.translatedRoot
  t1 := Elkies28.K28R075.datum021.translatedRoot
  t2 := Elkies28.K28R075.datum022.translatedRoot
  exponent := Elkies28.K28R075.datum020.exponent
  root0 := Elkies28.K28R075.datum020.root
  root1 := Elkies28.K28R075.datum021.root
  root2 := Elkies28.K28R075.datum022.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136143)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15037, by decide⟩ ⟨15038, by decide⟩ ⟨15039, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136143) = [(15037, 2), (15038, 2), (15039, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum020 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum021 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum022 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R075.datum020 (mem075 Elkies28.K28R075.datum020 hm0) ⟨15037, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R075.datum021 (mem075 Elkies28.K28R075.datum021 hm1) ⟨15038, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R075.datum022 (mem075 Elkies28.K28R075.datum022 hm2) ⟨15039, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136143

namespace Row136144
local instance : Fact (Nat.Prime 163979) := ⟨Elkies28.K28R075.datum028.prime⟩
noncomputable def split : SplitData 163979 where
  t0 := Elkies28.K28R075.datum028.translatedRoot
  t1 := Elkies28.K28R075.datum029.translatedRoot
  t2 := Elkies28.K28R075.datum030.translatedRoot
  exponent := Elkies28.K28R075.datum028.exponent
  root0 := Elkies28.K28R075.datum028.root
  root1 := Elkies28.K28R075.datum029.root
  root2 := Elkies28.K28R075.datum030.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136144)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15045, by decide⟩ ⟨15046, by decide⟩ ⟨15047, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136144) = [(15045, 2), (15046, 2), (15047, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum028 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum029 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum030 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R075.datum028 (mem075 Elkies28.K28R075.datum028 hm0) ⟨15045, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R075.datum029 (mem075 Elkies28.K28R075.datum029 hm1) ⟨15046, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R075.datum030 (mem075 Elkies28.K28R075.datum030 hm2) ⟨15047, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136144

namespace Row136145
local instance : Fact (Nat.Prime 163981) := ⟨Elkies28.K28R075.datum031.prime⟩
noncomputable def split : SplitData 163981 where
  t0 := Elkies28.K28R075.datum031.translatedRoot
  t1 := Elkies28.K28R075.datum032.translatedRoot
  t2 := Elkies28.K28R075.datum033.translatedRoot
  exponent := Elkies28.K28R075.datum031.exponent
  root0 := Elkies28.K28R075.datum031.root
  root1 := Elkies28.K28R075.datum032.root
  root2 := Elkies28.K28R075.datum033.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136145)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15048, by decide⟩ ⟨15049, by decide⟩ ⟨15050, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136145) = [(15048, 2), (15049, 2), (15050, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum031 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum032 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum033 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R075.datum031 (mem075 Elkies28.K28R075.datum031 hm0) ⟨15048, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R075.datum032 (mem075 Elkies28.K28R075.datum032 hm1) ⟨15049, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R075.datum033 (mem075 Elkies28.K28R075.datum033 hm2) ⟨15050, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136145

namespace Row136146
local instance : Fact (Nat.Prime 164089) := ⟨Elkies28.K28R075.datum040.prime⟩
noncomputable def split : SplitData 164089 where
  t0 := Elkies28.K28R075.datum040.translatedRoot
  t1 := Elkies28.K28R075.datum041.translatedRoot
  t2 := Elkies28.K28R075.datum042.translatedRoot
  exponent := Elkies28.K28R075.datum040.exponent
  root0 := Elkies28.K28R075.datum040.root
  root1 := Elkies28.K28R075.datum041.root
  root2 := Elkies28.K28R075.datum042.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136146)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15057, by decide⟩ ⟨15058, by decide⟩ ⟨15059, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136146) = [(15057, 2), (15058, 2), (15059, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum040 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum041 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum042 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R075.datum040 (mem075 Elkies28.K28R075.datum040 hm0) ⟨15057, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R075.datum041 (mem075 Elkies28.K28R075.datum041 hm1) ⟨15058, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R075.datum042 (mem075 Elkies28.K28R075.datum042 hm2) ⟨15059, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136146

namespace Row136147
local instance : Fact (Nat.Prime 164093) := ⟨Elkies28.K28R075.datum043.prime⟩
noncomputable def split : SplitData 164093 where
  t0 := Elkies28.K28R075.datum043.translatedRoot
  t1 := Elkies28.K28R075.datum044.translatedRoot
  t2 := Elkies28.K28R075.datum045.translatedRoot
  exponent := Elkies28.K28R075.datum043.exponent
  root0 := Elkies28.K28R075.datum043.root
  root1 := Elkies28.K28R075.datum044.root
  root2 := Elkies28.K28R075.datum045.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136147)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15060, by decide⟩ ⟨15061, by decide⟩ ⟨15062, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136147) = [(15060, 2), (15061, 2), (15062, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum043 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum044 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum045 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R075.datum043 (mem075 Elkies28.K28R075.datum043 hm0) ⟨15060, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R075.datum044 (mem075 Elkies28.K28R075.datum044 hm1) ⟨15061, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R075.datum045 (mem075 Elkies28.K28R075.datum045 hm2) ⟨15062, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136147

def part000 : List (Fin 149155) := [rowFin 136048, rowFin 136049, rowFin 136050, rowFin 136051, rowFin 136052, rowFin 136053, rowFin 136054, rowFin 136055, rowFin 136056, rowFin 136057]

def part001 : List (Fin 149155) := [rowFin 136058, rowFin 136059, rowFin 136060, rowFin 136061, rowFin 136062, rowFin 136063, rowFin 136064, rowFin 136065, rowFin 136066, rowFin 136067]

def part002 : List (Fin 149155) := [rowFin 136068, rowFin 136069, rowFin 136070, rowFin 136071, rowFin 136072, rowFin 136073, rowFin 136074, rowFin 136075, rowFin 136076, rowFin 136077]

def part003 : List (Fin 149155) := [rowFin 136078, rowFin 136079, rowFin 136080, rowFin 136081, rowFin 136082, rowFin 136083, rowFin 136084, rowFin 136085, rowFin 136086, rowFin 136087]

def part004 : List (Fin 149155) := [rowFin 136088, rowFin 136089, rowFin 136090, rowFin 136091, rowFin 136092, rowFin 136093, rowFin 136094, rowFin 136095, rowFin 136096, rowFin 136097]

def part005 : List (Fin 149155) := [rowFin 136098, rowFin 136099, rowFin 136100, rowFin 136101, rowFin 136102, rowFin 136103, rowFin 136104, rowFin 136105, rowFin 136106, rowFin 136107]

def part006 : List (Fin 149155) := [rowFin 136108, rowFin 136109, rowFin 136110, rowFin 136111, rowFin 136112, rowFin 136113, rowFin 136114, rowFin 136115, rowFin 136116, rowFin 136117]

def part007 : List (Fin 149155) := [rowFin 136118, rowFin 136119, rowFin 136120, rowFin 136121, rowFin 136122, rowFin 136123, rowFin 136124, rowFin 136125, rowFin 136126, rowFin 136127]

def part008 : List (Fin 149155) := [rowFin 136128, rowFin 136129, rowFin 136130, rowFin 136131, rowFin 136132, rowFin 136133, rowFin 136134, rowFin 136135, rowFin 136136, rowFin 136137]

def part009 : List (Fin 149155) := [rowFin 136138, rowFin 136139, rowFin 136140, rowFin 136141, rowFin 136142, rowFin 136143, rowFin 136144, rowFin 136145, rowFin 136146, rowFin 136147]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136048.done (And.intro Row136049.done (And.intro Row136050.done (And.intro Row136051.done (And.intro Row136052.done (And.intro Row136053.done (And.intro Row136054.done (And.intro Row136055.done (And.intro Row136056.done (Row136057.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136058.done (And.intro Row136059.done (And.intro Row136060.done (And.intro Row136061.done (And.intro Row136062.done (And.intro Row136063.done (And.intro Row136064.done (And.intro Row136065.done (And.intro Row136066.done (Row136067.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136068.done (And.intro Row136069.done (And.intro Row136070.done (And.intro Row136071.done (And.intro Row136072.done (And.intro Row136073.done (And.intro Row136074.done (And.intro Row136075.done (And.intro Row136076.done (Row136077.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136078.done (And.intro Row136079.done (And.intro Row136080.done (And.intro Row136081.done (And.intro Row136082.done (And.intro Row136083.done (And.intro Row136084.done (And.intro Row136085.done (And.intro Row136086.done (Row136087.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136088.done (And.intro Row136089.done (And.intro Row136090.done (And.intro Row136091.done (And.intro Row136092.done (And.intro Row136093.done (And.intro Row136094.done (And.intro Row136095.done (And.intro Row136096.done (Row136097.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136098.done (And.intro Row136099.done (And.intro Row136100.done (And.intro Row136101.done (And.intro Row136102.done (And.intro Row136103.done (And.intro Row136104.done (And.intro Row136105.done (And.intro Row136106.done (Row136107.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136108.done (And.intro Row136109.done (And.intro Row136110.done (And.intro Row136111.done (And.intro Row136112.done (And.intro Row136113.done (And.intro Row136114.done (And.intro Row136115.done (And.intro Row136116.done (Row136117.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136118.done (And.intro Row136119.done (And.intro Row136120.done (And.intro Row136121.done (And.intro Row136122.done (And.intro Row136123.done (And.intro Row136124.done (And.intro Row136125.done (And.intro Row136126.done (Row136127.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136128.done (And.intro Row136129.done (And.intro Row136130.done (And.intro Row136131.done (And.intro Row136132.done (And.intro Row136133.done (And.intro Row136134.done (And.intro Row136135.done (And.intro Row136136.done (Row136137.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136138.done (And.intro Row136139.done (And.intro Row136140.done (And.intro Row136141.done (And.intro Row136142.done (And.intro Row136143.done (And.intro Row136144.done (And.intro Row136145.done (And.intro Row136146.done (Row136147.done)))))))))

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
end Elkies28.ScalarShards.G025
