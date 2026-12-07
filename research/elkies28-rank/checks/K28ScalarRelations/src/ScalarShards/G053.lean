import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Q034
import roots.K28Q035
import roots.K28Q036

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G053
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem156 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C156.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N002.rawData,
    Elkies28.K28T00N019.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))

private lemma mem157 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C157.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N002.rawData,
    Elkies28.K28T00N019.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))

private lemma mem158 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C158.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N002.rawData,
    Elkies28.K28T00N019.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr h))))))))))))))))

private lemma mem159 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C159.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N002.rawData,
    Elkies28.K28T00N019.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr h)))))))))))))))

namespace Row138848
local instance : Fact (Nat.Prime 366917) := ⟨Elkies28.K28Q034.datum246.prime⟩
noncomputable def split : SplitData 366917 where
  t0 := Elkies28.K28Q034.datum246.translatedRoot
  t1 := Elkies28.K28Q034.datum247.translatedRoot
  t2 := Elkies28.K28Q034.datum248.translatedRoot
  exponent := Elkies28.K28Q034.datum246.exponent
  root0 := Elkies28.K28Q034.datum246.root
  root1 := Elkies28.K28Q034.datum247.root
  root2 := Elkies28.K28Q034.datum248.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138848)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31263, by decide⟩ ⟨31264, by decide⟩ ⟨31265, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138848) = [(31263, 2), (31264, 2), (31265, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum246 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum247 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum248 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q034.datum246 (mem156 Elkies28.K28Q034.datum246 hm0) ⟨31263, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum247 (mem156 Elkies28.K28Q034.datum247 hm1) ⟨31264, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum248 (mem156 Elkies28.K28Q034.datum248 hm2) ⟨31265, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138848

namespace Row138849
local instance : Fact (Nat.Prime 366941) := ⟨Elkies28.K28Q034.datum250.prime⟩
noncomputable def split : SplitData 366941 where
  t0 := Elkies28.K28Q034.datum250.translatedRoot
  t1 := Elkies28.K28Q034.datum251.translatedRoot
  t2 := Elkies28.K28Q034.datum252.translatedRoot
  exponent := Elkies28.K28Q034.datum250.exponent
  root0 := Elkies28.K28Q034.datum250.root
  root1 := Elkies28.K28Q034.datum251.root
  root2 := Elkies28.K28Q034.datum252.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138849)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31267, by decide⟩ ⟨31268, by decide⟩ ⟨31269, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138849) = [(31267, 2), (31268, 2), (31269, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum250 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum251 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum252 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q034.datum250 (mem156 Elkies28.K28Q034.datum250 hm0) ⟨31267, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum251 (mem156 Elkies28.K28Q034.datum251 hm1) ⟨31268, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum252 (mem156 Elkies28.K28Q034.datum252 hm2) ⟨31269, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138849

namespace Row138850
local instance : Fact (Nat.Prime 366967) := ⟨Elkies28.K28Q034.datum253.prime⟩
noncomputable def split : SplitData 366967 where
  t0 := Elkies28.K28Q034.datum253.translatedRoot
  t1 := Elkies28.K28Q034.datum254.translatedRoot
  t2 := Elkies28.K28Q034.datum255.translatedRoot
  exponent := Elkies28.K28Q034.datum253.exponent
  root0 := Elkies28.K28Q034.datum253.root
  root1 := Elkies28.K28Q034.datum254.root
  root2 := Elkies28.K28Q034.datum255.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138850)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31270, by decide⟩ ⟨31271, by decide⟩ ⟨31272, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138850) = [(31270, 2), (31271, 2), (31272, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum253 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum254 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum255 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q034.datum253 (mem156 Elkies28.K28Q034.datum253 hm0) ⟨31270, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum254 (mem156 Elkies28.K28Q034.datum254 hm1) ⟨31271, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum255 (mem156 Elkies28.K28Q034.datum255 hm2) ⟨31272, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138850

namespace Row138851
local instance : Fact (Nat.Prime 367021) := ⟨Elkies28.K28Q034.datum260.prime⟩
noncomputable def split : SplitData 367021 where
  t0 := Elkies28.K28Q034.datum260.translatedRoot
  t1 := Elkies28.K28Q034.datum261.translatedRoot
  t2 := Elkies28.K28Q034.datum262.translatedRoot
  exponent := Elkies28.K28Q034.datum260.exponent
  root0 := Elkies28.K28Q034.datum260.root
  root1 := Elkies28.K28Q034.datum261.root
  root2 := Elkies28.K28Q034.datum262.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138851)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31277, by decide⟩ ⟨31278, by decide⟩ ⟨31279, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138851) = [(31277, 2), (31278, 2), (31279, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum260 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum261 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum262 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q034.datum260 (mem156 Elkies28.K28Q034.datum260 hm0) ⟨31277, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum261 (mem156 Elkies28.K28Q034.datum261 hm1) ⟨31278, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum262 (mem156 Elkies28.K28Q034.datum262 hm2) ⟨31279, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138851

namespace Row138852
local instance : Fact (Nat.Prime 367033) := ⟨Elkies28.K28Q034.datum264.prime⟩
noncomputable def split : SplitData 367033 where
  t0 := Elkies28.K28Q034.datum264.translatedRoot
  t1 := Elkies28.K28Q034.datum265.translatedRoot
  t2 := Elkies28.K28Q034.datum266.translatedRoot
  exponent := Elkies28.K28Q034.datum264.exponent
  root0 := Elkies28.K28Q034.datum264.root
  root1 := Elkies28.K28Q034.datum265.root
  root2 := Elkies28.K28Q034.datum266.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138852)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31281, by decide⟩ ⟨31282, by decide⟩ ⟨31283, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138852) = [(31281, 2), (31282, 2), (31283, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum264 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum265 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum266 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q034.datum264 (mem156 Elkies28.K28Q034.datum264 hm0) ⟨31281, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum265 (mem156 Elkies28.K28Q034.datum265 hm1) ⟨31282, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum266 (mem156 Elkies28.K28Q034.datum266 hm2) ⟨31283, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138852

namespace Row138853
local instance : Fact (Nat.Prime 367069) := ⟨Elkies28.K28Q034.datum267.prime⟩
noncomputable def split : SplitData 367069 where
  t0 := Elkies28.K28Q034.datum267.translatedRoot
  t1 := Elkies28.K28Q034.datum268.translatedRoot
  t2 := Elkies28.K28Q034.datum269.translatedRoot
  exponent := Elkies28.K28Q034.datum267.exponent
  root0 := Elkies28.K28Q034.datum267.root
  root1 := Elkies28.K28Q034.datum268.root
  root2 := Elkies28.K28Q034.datum269.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138853)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31284, by decide⟩ ⟨31285, by decide⟩ ⟨31286, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138853) = [(31284, 2), (31285, 2), (31286, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum267 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum268 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum269 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q034.datum267 (mem156 Elkies28.K28Q034.datum267 hm0) ⟨31284, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum268 (mem156 Elkies28.K28Q034.datum268 hm1) ⟨31285, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum269 (mem156 Elkies28.K28Q034.datum269 hm2) ⟨31286, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138853

namespace Row138854
local instance : Fact (Nat.Prime 367139) := ⟨Elkies28.K28Q034.datum272.prime⟩
noncomputable def split : SplitData 367139 where
  t0 := Elkies28.K28Q034.datum272.translatedRoot
  t1 := Elkies28.K28Q034.datum273.translatedRoot
  t2 := Elkies28.K28Q034.datum274.translatedRoot
  exponent := Elkies28.K28Q034.datum272.exponent
  root0 := Elkies28.K28Q034.datum272.root
  root1 := Elkies28.K28Q034.datum273.root
  root2 := Elkies28.K28Q034.datum274.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138854)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31289, by decide⟩ ⟨31290, by decide⟩ ⟨31291, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138854) = [(31289, 2), (31290, 2), (31291, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum272 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum273 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum274 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q034.datum272 (mem156 Elkies28.K28Q034.datum272 hm0) ⟨31289, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum273 (mem156 Elkies28.K28Q034.datum273 hm1) ⟨31290, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum274 (mem156 Elkies28.K28Q034.datum274 hm2) ⟨31291, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138854

namespace Row138855
local instance : Fact (Nat.Prime 367163) := ⟨Elkies28.K28Q034.datum275.prime⟩
noncomputable def split : SplitData 367163 where
  t0 := Elkies28.K28Q034.datum275.translatedRoot
  t1 := Elkies28.K28Q034.datum276.translatedRoot
  t2 := Elkies28.K28Q034.datum277.translatedRoot
  exponent := Elkies28.K28Q034.datum275.exponent
  root0 := Elkies28.K28Q034.datum275.root
  root1 := Elkies28.K28Q034.datum276.root
  root2 := Elkies28.K28Q034.datum277.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138855)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31292, by decide⟩ ⟨31293, by decide⟩ ⟨31294, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138855) = [(31292, 2), (31293, 2), (31294, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum275 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum276 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum277 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q034.datum275 (mem156 Elkies28.K28Q034.datum275 hm0) ⟨31292, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum276 (mem156 Elkies28.K28Q034.datum276 hm1) ⟨31293, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum277 (mem156 Elkies28.K28Q034.datum277 hm2) ⟨31294, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138855

namespace Row138856
local instance : Fact (Nat.Prime 367207) := ⟨Elkies28.K28Q034.datum279.prime⟩
noncomputable def split : SplitData 367207 where
  t0 := Elkies28.K28Q034.datum279.translatedRoot
  t1 := Elkies28.K28Q034.datum280.translatedRoot
  t2 := Elkies28.K28Q034.datum281.translatedRoot
  exponent := Elkies28.K28Q034.datum279.exponent
  root0 := Elkies28.K28Q034.datum279.root
  root1 := Elkies28.K28Q034.datum280.root
  root2 := Elkies28.K28Q034.datum281.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138856)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31296, by decide⟩ ⟨31297, by decide⟩ ⟨31298, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138856) = [(31296, 2), (31297, 2), (31298, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum279 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum280 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum281 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q034.datum279 (mem156 Elkies28.K28Q034.datum279 hm0) ⟨31296, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum280 (mem156 Elkies28.K28Q034.datum280 hm1) ⟨31297, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum281 (mem156 Elkies28.K28Q034.datum281 hm2) ⟨31298, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138856

namespace Row138857
local instance : Fact (Nat.Prime 367261) := ⟨Elkies28.K28Q034.datum284.prime⟩
noncomputable def split : SplitData 367261 where
  t0 := Elkies28.K28Q034.datum284.translatedRoot
  t1 := Elkies28.K28Q034.datum285.translatedRoot
  t2 := Elkies28.K28Q034.datum286.translatedRoot
  exponent := Elkies28.K28Q034.datum284.exponent
  root0 := Elkies28.K28Q034.datum284.root
  root1 := Elkies28.K28Q034.datum285.root
  root2 := Elkies28.K28Q034.datum286.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138857)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31301, by decide⟩ ⟨31302, by decide⟩ ⟨31303, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138857) = [(31301, 2), (31302, 2), (31303, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum284 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum285 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum286 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q034.datum284 (mem156 Elkies28.K28Q034.datum284 hm0) ⟨31301, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum285 (mem156 Elkies28.K28Q034.datum285 hm1) ⟨31302, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum286 (mem156 Elkies28.K28Q034.datum286 hm2) ⟨31303, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138857

namespace Row138858
local instance : Fact (Nat.Prime 367357) := ⟨Elkies28.K28Q034.datum290.prime⟩
noncomputable def split : SplitData 367357 where
  t0 := Elkies28.K28Q034.datum290.translatedRoot
  t1 := Elkies28.K28Q034.datum291.translatedRoot
  t2 := Elkies28.K28Q034.datum292.translatedRoot
  exponent := Elkies28.K28Q034.datum290.exponent
  root0 := Elkies28.K28Q034.datum290.root
  root1 := Elkies28.K28Q034.datum291.root
  root2 := Elkies28.K28Q034.datum292.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138858)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31307, by decide⟩ ⟨31308, by decide⟩ ⟨31309, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138858) = [(31307, 2), (31308, 2), (31309, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum290 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum291 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum292 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q034.datum290 (mem156 Elkies28.K28Q034.datum290 hm0) ⟨31307, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum291 (mem156 Elkies28.K28Q034.datum291 hm1) ⟨31308, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum292 (mem156 Elkies28.K28Q034.datum292 hm2) ⟨31309, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138858

namespace Row138859
local instance : Fact (Nat.Prime 367369) := ⟨Elkies28.K28Q034.datum293.prime⟩
noncomputable def split : SplitData 367369 where
  t0 := Elkies28.K28Q034.datum293.translatedRoot
  t1 := Elkies28.K28Q034.datum294.translatedRoot
  t2 := Elkies28.K28Q034.datum295.translatedRoot
  exponent := Elkies28.K28Q034.datum293.exponent
  root0 := Elkies28.K28Q034.datum293.root
  root1 := Elkies28.K28Q034.datum294.root
  root2 := Elkies28.K28Q034.datum295.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138859)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31310, by decide⟩ ⟨31311, by decide⟩ ⟨31312, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138859) = [(31310, 2), (31311, 2), (31312, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum293 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum294 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum295 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q034.datum293 (mem156 Elkies28.K28Q034.datum293 hm0) ⟨31310, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum294 (mem156 Elkies28.K28Q034.datum294 hm1) ⟨31311, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum295 (mem156 Elkies28.K28Q034.datum295 hm2) ⟨31312, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138859

namespace Row138860
local instance : Fact (Nat.Prime 367541) := ⟨Elkies28.K28Q034.datum302.prime⟩
noncomputable def split : SplitData 367541 where
  t0 := Elkies28.K28Q034.datum302.translatedRoot
  t1 := Elkies28.K28Q034.datum303.translatedRoot
  t2 := Elkies28.K28Q034.datum304.translatedRoot
  exponent := Elkies28.K28Q034.datum302.exponent
  root0 := Elkies28.K28Q034.datum302.root
  root1 := Elkies28.K28Q034.datum303.root
  root2 := Elkies28.K28Q034.datum304.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138860)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31319, by decide⟩ ⟨31320, by decide⟩ ⟨31321, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138860) = [(31319, 2), (31320, 2), (31321, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum302 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum303 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum304 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q034.datum302 (mem156 Elkies28.K28Q034.datum302 hm0) ⟨31319, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum303 (mem156 Elkies28.K28Q034.datum303 hm1) ⟨31320, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum304 (mem156 Elkies28.K28Q034.datum304 hm2) ⟨31321, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138860

namespace Row138861
local instance : Fact (Nat.Prime 367613) := ⟨Elkies28.K28Q034.datum309.prime⟩
noncomputable def split : SplitData 367613 where
  t0 := Elkies28.K28Q034.datum309.translatedRoot
  t1 := Elkies28.K28Q034.datum310.translatedRoot
  t2 := Elkies28.K28Q034.datum311.translatedRoot
  exponent := Elkies28.K28Q034.datum309.exponent
  root0 := Elkies28.K28Q034.datum309.root
  root1 := Elkies28.K28Q034.datum310.root
  root2 := Elkies28.K28Q034.datum311.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138861)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31326, by decide⟩ ⟨31327, by decide⟩ ⟨31328, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138861) = [(31326, 2), (31327, 2), (31328, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum309 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum310 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum311 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q034.datum309 (mem156 Elkies28.K28Q034.datum309 hm0) ⟨31326, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum310 (mem156 Elkies28.K28Q034.datum310 hm1) ⟨31327, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum311 (mem156 Elkies28.K28Q034.datum311 hm2) ⟨31328, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138861

namespace Row138862
local instance : Fact (Nat.Prime 367687) := ⟨Elkies28.K28Q034.datum315.prime⟩
noncomputable def split : SplitData 367687 where
  t0 := Elkies28.K28Q034.datum315.translatedRoot
  t1 := Elkies28.K28Q034.datum316.translatedRoot
  t2 := Elkies28.K28Q034.datum317.translatedRoot
  exponent := Elkies28.K28Q034.datum315.exponent
  root0 := Elkies28.K28Q034.datum315.root
  root1 := Elkies28.K28Q034.datum316.root
  root2 := Elkies28.K28Q034.datum317.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138862)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31332, by decide⟩ ⟨31333, by decide⟩ ⟨31334, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138862) = [(31332, 2), (31333, 2), (31334, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum315 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum316 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum317 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q034.datum315 (mem156 Elkies28.K28Q034.datum315 hm0) ⟨31332, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum316 (mem156 Elkies28.K28Q034.datum316 hm1) ⟨31333, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum317 (mem156 Elkies28.K28Q034.datum317 hm2) ⟨31334, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138862

namespace Row138863
local instance : Fact (Nat.Prime 367789) := ⟨Elkies28.K28Q034.datum320.prime⟩
noncomputable def split : SplitData 367789 where
  t0 := Elkies28.K28Q034.datum320.translatedRoot
  t1 := Elkies28.K28Q034.datum321.translatedRoot
  t2 := Elkies28.K28Q034.datum322.translatedRoot
  exponent := Elkies28.K28Q034.datum320.exponent
  root0 := Elkies28.K28Q034.datum320.root
  root1 := Elkies28.K28Q034.datum321.root
  root2 := Elkies28.K28Q034.datum322.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138863)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31337, by decide⟩ ⟨31338, by decide⟩ ⟨31339, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138863) = [(31337, 2), (31338, 2), (31339, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum320 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum321 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum322 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q034.datum320 (mem156 Elkies28.K28Q034.datum320 hm0) ⟨31337, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum321 (mem156 Elkies28.K28Q034.datum321 hm1) ⟨31338, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum322 (mem156 Elkies28.K28Q034.datum322 hm2) ⟨31339, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138863

namespace Row138864
local instance : Fact (Nat.Prime 367819) := ⟨Elkies28.K28Q034.datum323.prime⟩
noncomputable def split : SplitData 367819 where
  t0 := Elkies28.K28Q034.datum323.translatedRoot
  t1 := Elkies28.K28Q034.datum324.translatedRoot
  t2 := Elkies28.K28Q034.datum325.translatedRoot
  exponent := Elkies28.K28Q034.datum323.exponent
  root0 := Elkies28.K28Q034.datum323.root
  root1 := Elkies28.K28Q034.datum324.root
  root2 := Elkies28.K28Q034.datum325.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138864)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31340, by decide⟩ ⟨31341, by decide⟩ ⟨31342, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138864) = [(31340, 2), (31341, 2), (31342, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum323 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum324 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum325 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q034.datum323 (mem156 Elkies28.K28Q034.datum323 hm0) ⟨31340, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum324 (mem156 Elkies28.K28Q034.datum324 hm1) ⟨31341, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum325 (mem156 Elkies28.K28Q034.datum325 hm2) ⟨31342, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138864

namespace Row138865
local instance : Fact (Nat.Prime 367849) := ⟨Elkies28.K28Q034.datum329.prime⟩
noncomputable def split : SplitData 367849 where
  t0 := Elkies28.K28Q034.datum329.translatedRoot
  t1 := Elkies28.K28Q034.datum330.translatedRoot
  t2 := Elkies28.K28Q034.datum331.translatedRoot
  exponent := Elkies28.K28Q034.datum329.exponent
  root0 := Elkies28.K28Q034.datum329.root
  root1 := Elkies28.K28Q034.datum330.root
  root2 := Elkies28.K28Q034.datum331.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138865)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31346, by decide⟩ ⟨31347, by decide⟩ ⟨31348, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138865) = [(31346, 2), (31347, 2), (31348, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum329 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum330 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum331 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q034.datum329 (mem156 Elkies28.K28Q034.datum329 hm0) ⟨31346, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum330 (mem156 Elkies28.K28Q034.datum330 hm1) ⟨31347, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum331 (mem156 Elkies28.K28Q034.datum331 hm2) ⟨31348, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138865

namespace Row138866
local instance : Fact (Nat.Prime 367883) := ⟨Elkies28.K28Q034.datum335.prime⟩
noncomputable def split : SplitData 367883 where
  t0 := Elkies28.K28Q034.datum335.translatedRoot
  t1 := Elkies28.K28Q034.datum336.translatedRoot
  t2 := Elkies28.K28Q034.datum337.translatedRoot
  exponent := Elkies28.K28Q034.datum335.exponent
  root0 := Elkies28.K28Q034.datum335.root
  root1 := Elkies28.K28Q034.datum336.root
  root2 := Elkies28.K28Q034.datum337.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138866)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31352, by decide⟩ ⟨31353, by decide⟩ ⟨31354, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138866) = [(31352, 2), (31353, 2), (31354, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum335 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum336 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum337 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q034.datum335 (mem156 Elkies28.K28Q034.datum335 hm0) ⟨31352, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum336 (mem156 Elkies28.K28Q034.datum336 hm1) ⟨31353, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum337 (mem156 Elkies28.K28Q034.datum337 hm2) ⟨31354, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138866

namespace Row138867
local instance : Fact (Nat.Prime 368021) := ⟨Elkies28.K28Q034.datum340.prime⟩
noncomputable def split : SplitData 368021 where
  t0 := Elkies28.K28Q034.datum340.translatedRoot
  t1 := Elkies28.K28Q034.datum341.translatedRoot
  t2 := Elkies28.K28Q034.datum342.translatedRoot
  exponent := Elkies28.K28Q034.datum340.exponent
  root0 := Elkies28.K28Q034.datum340.root
  root1 := Elkies28.K28Q034.datum341.root
  root2 := Elkies28.K28Q034.datum342.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138867)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31357, by decide⟩ ⟨31358, by decide⟩ ⟨31359, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138867) = [(31357, 2), (31358, 2), (31359, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum340 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum341 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum342 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q034.datum340 (mem156 Elkies28.K28Q034.datum340 hm0) ⟨31357, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum341 (mem156 Elkies28.K28Q034.datum341 hm1) ⟨31358, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum342 (mem156 Elkies28.K28Q034.datum342 hm2) ⟨31359, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138867

namespace Row138868
local instance : Fact (Nat.Prime 368077) := ⟨Elkies28.K28Q034.datum346.prime⟩
noncomputable def split : SplitData 368077 where
  t0 := Elkies28.K28Q034.datum346.translatedRoot
  t1 := Elkies28.K28Q034.datum347.translatedRoot
  t2 := Elkies28.K28Q034.datum348.translatedRoot
  exponent := Elkies28.K28Q034.datum346.exponent
  root0 := Elkies28.K28Q034.datum346.root
  root1 := Elkies28.K28Q034.datum347.root
  root2 := Elkies28.K28Q034.datum348.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138868)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31363, by decide⟩ ⟨31364, by decide⟩ ⟨31365, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138868) = [(31363, 2), (31364, 2), (31365, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum346 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum347 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum348 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q034.datum346 (mem156 Elkies28.K28Q034.datum346 hm0) ⟨31363, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum347 (mem156 Elkies28.K28Q034.datum347 hm1) ⟨31364, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum348 (mem156 Elkies28.K28Q034.datum348 hm2) ⟨31365, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138868

namespace Row138869
local instance : Fact (Nat.Prime 368089) := ⟨Elkies28.K28Q034.datum350.prime⟩
noncomputable def split : SplitData 368089 where
  t0 := Elkies28.K28Q034.datum350.translatedRoot
  t1 := Elkies28.K28Q034.datum351.translatedRoot
  t2 := Elkies28.K28Q034.datum352.translatedRoot
  exponent := Elkies28.K28Q034.datum350.exponent
  root0 := Elkies28.K28Q034.datum350.root
  root1 := Elkies28.K28Q034.datum351.root
  root2 := Elkies28.K28Q034.datum352.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138869)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31367, by decide⟩ ⟨31368, by decide⟩ ⟨31369, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138869) = [(31367, 2), (31368, 2), (31369, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum350 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum351 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum352 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q034.datum350 (mem156 Elkies28.K28Q034.datum350 hm0) ⟨31367, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum351 (mem156 Elkies28.K28Q034.datum351 hm1) ⟨31368, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum352 (mem156 Elkies28.K28Q034.datum352 hm2) ⟨31369, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138869

namespace Row138870
local instance : Fact (Nat.Prime 368149) := ⟨Elkies28.K28Q034.datum357.prime⟩
noncomputable def split : SplitData 368149 where
  t0 := Elkies28.K28Q034.datum357.translatedRoot
  t1 := Elkies28.K28Q034.datum358.translatedRoot
  t2 := Elkies28.K28Q034.datum359.translatedRoot
  exponent := Elkies28.K28Q034.datum357.exponent
  root0 := Elkies28.K28Q034.datum357.root
  root1 := Elkies28.K28Q034.datum358.root
  root2 := Elkies28.K28Q034.datum359.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138870)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31374, by decide⟩ ⟨31375, by decide⟩ ⟨31376, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138870) = [(31374, 2), (31375, 2), (31376, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum357 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum358 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum359 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q034.datum357 (mem156 Elkies28.K28Q034.datum357 hm0) ⟨31374, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum358 (mem156 Elkies28.K28Q034.datum358 hm1) ⟨31375, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum359 (mem156 Elkies28.K28Q034.datum359 hm2) ⟨31376, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138870

namespace Row138871
local instance : Fact (Nat.Prime 368279) := ⟨Elkies28.K28Q034.datum367.prime⟩
noncomputable def split : SplitData 368279 where
  t0 := Elkies28.K28Q034.datum367.translatedRoot
  t1 := Elkies28.K28Q034.datum368.translatedRoot
  t2 := Elkies28.K28Q034.datum369.translatedRoot
  exponent := Elkies28.K28Q034.datum367.exponent
  root0 := Elkies28.K28Q034.datum367.root
  root1 := Elkies28.K28Q034.datum368.root
  root2 := Elkies28.K28Q034.datum369.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138871)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31384, by decide⟩ ⟨31385, by decide⟩ ⟨31386, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138871) = [(31384, 2), (31385, 2), (31386, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum367 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum368 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum369 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q034.datum367 (mem156 Elkies28.K28Q034.datum367 hm0) ⟨31384, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum368 (mem156 Elkies28.K28Q034.datum368 hm1) ⟨31385, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum369 (mem156 Elkies28.K28Q034.datum369 hm2) ⟨31386, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138871

namespace Row138872
local instance : Fact (Nat.Prime 368453) := ⟨Elkies28.K28Q034.datum377.prime⟩
noncomputable def split : SplitData 368453 where
  t0 := Elkies28.K28Q034.datum377.translatedRoot
  t1 := Elkies28.K28Q034.datum378.translatedRoot
  t2 := Elkies28.K28Q034.datum379.translatedRoot
  exponent := Elkies28.K28Q034.datum377.exponent
  root0 := Elkies28.K28Q034.datum377.root
  root1 := Elkies28.K28Q034.datum378.root
  root2 := Elkies28.K28Q034.datum379.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138872)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31394, by decide⟩ ⟨31395, by decide⟩ ⟨31396, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138872) = [(31394, 2), (31395, 2), (31396, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum377 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum378 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum379 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q034.datum377 (mem156 Elkies28.K28Q034.datum377 hm0) ⟨31394, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum378 (mem156 Elkies28.K28Q034.datum378 hm1) ⟨31395, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum379 (mem156 Elkies28.K28Q034.datum379 hm2) ⟨31396, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138872

namespace Row138873
local instance : Fact (Nat.Prime 368507) := ⟨Elkies28.K28Q034.datum382.prime⟩
noncomputable def split : SplitData 368507 where
  t0 := Elkies28.K28Q034.datum382.translatedRoot
  t1 := Elkies28.K28Q034.datum383.translatedRoot
  t2 := Elkies28.K28Q034.datum384.translatedRoot
  exponent := Elkies28.K28Q034.datum382.exponent
  root0 := Elkies28.K28Q034.datum382.root
  root1 := Elkies28.K28Q034.datum383.root
  root2 := Elkies28.K28Q034.datum384.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138873)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31399, by decide⟩ ⟨31400, by decide⟩ ⟨31401, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138873) = [(31399, 2), (31400, 2), (31401, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum382 ∈ Elkies28.K28C156.rawData := by simp [Elkies28.K28C156.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum383 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum384 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q034.datum382 (mem156 Elkies28.K28Q034.datum382 hm0) ⟨31399, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum383 (mem157 Elkies28.K28Q034.datum383 hm1) ⟨31400, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum384 (mem157 Elkies28.K28Q034.datum384 hm2) ⟨31401, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138873

namespace Row138874
local instance : Fact (Nat.Prime 368737) := ⟨Elkies28.K28Q034.datum392.prime⟩
noncomputable def split : SplitData 368737 where
  t0 := Elkies28.K28Q034.datum392.translatedRoot
  t1 := Elkies28.K28Q034.datum393.translatedRoot
  t2 := Elkies28.K28Q034.datum394.translatedRoot
  exponent := Elkies28.K28Q034.datum392.exponent
  root0 := Elkies28.K28Q034.datum392.root
  root1 := Elkies28.K28Q034.datum393.root
  root2 := Elkies28.K28Q034.datum394.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138874)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31409, by decide⟩ ⟨31410, by decide⟩ ⟨31411, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138874) = [(31409, 2), (31410, 2), (31411, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum392 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum393 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum394 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q034.datum392 (mem157 Elkies28.K28Q034.datum392 hm0) ⟨31409, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum393 (mem157 Elkies28.K28Q034.datum393 hm1) ⟨31410, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum394 (mem157 Elkies28.K28Q034.datum394 hm2) ⟨31411, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138874

namespace Row138875
local instance : Fact (Nat.Prime 368833) := ⟨Elkies28.K28Q034.datum397.prime⟩
noncomputable def split : SplitData 368833 where
  t0 := Elkies28.K28Q034.datum397.translatedRoot
  t1 := Elkies28.K28Q034.datum398.translatedRoot
  t2 := Elkies28.K28Q034.datum399.translatedRoot
  exponent := Elkies28.K28Q034.datum397.exponent
  root0 := Elkies28.K28Q034.datum397.root
  root1 := Elkies28.K28Q034.datum398.root
  root2 := Elkies28.K28Q034.datum399.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138875)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31414, by decide⟩ ⟨31415, by decide⟩ ⟨31416, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138875) = [(31414, 2), (31415, 2), (31416, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum397 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum398 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum399 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q034.datum397 (mem157 Elkies28.K28Q034.datum397 hm0) ⟨31414, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum398 (mem157 Elkies28.K28Q034.datum398 hm1) ⟨31415, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q034.datum399 (mem157 Elkies28.K28Q034.datum399 hm2) ⟨31416, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138875

namespace Row138876
local instance : Fact (Nat.Prime 369007) := ⟨Elkies28.K28Q035.datum003.prime⟩
noncomputable def split : SplitData 369007 where
  t0 := Elkies28.K28Q035.datum003.translatedRoot
  t1 := Elkies28.K28Q035.datum004.translatedRoot
  t2 := Elkies28.K28Q035.datum005.translatedRoot
  exponent := Elkies28.K28Q035.datum003.exponent
  root0 := Elkies28.K28Q035.datum003.root
  root1 := Elkies28.K28Q035.datum004.root
  root2 := Elkies28.K28Q035.datum005.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138876)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31420, by decide⟩ ⟨31421, by decide⟩ ⟨31422, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138876) = [(31420, 2), (31421, 2), (31422, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum003 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum004 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum005 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q035.datum003 (mem157 Elkies28.K28Q035.datum003 hm0) ⟨31420, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum004 (mem157 Elkies28.K28Q035.datum004 hm1) ⟨31421, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum005 (mem157 Elkies28.K28Q035.datum005 hm2) ⟨31422, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138876

namespace Row138877
local instance : Fact (Nat.Prime 369071) := ⟨Elkies28.K28Q035.datum009.prime⟩
noncomputable def split : SplitData 369071 where
  t0 := Elkies28.K28Q035.datum009.translatedRoot
  t1 := Elkies28.K28Q035.datum010.translatedRoot
  t2 := Elkies28.K28Q035.datum011.translatedRoot
  exponent := Elkies28.K28Q035.datum009.exponent
  root0 := Elkies28.K28Q035.datum009.root
  root1 := Elkies28.K28Q035.datum010.root
  root2 := Elkies28.K28Q035.datum011.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138877)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31426, by decide⟩ ⟨31427, by decide⟩ ⟨31428, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138877) = [(31426, 2), (31427, 2), (31428, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum009 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum010 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum011 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q035.datum009 (mem157 Elkies28.K28Q035.datum009 hm0) ⟨31426, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum010 (mem157 Elkies28.K28Q035.datum010 hm1) ⟨31427, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum011 (mem157 Elkies28.K28Q035.datum011 hm2) ⟨31428, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138877

namespace Row138878
local instance : Fact (Nat.Prime 369077) := ⟨Elkies28.K28Q035.datum012.prime⟩
noncomputable def split : SplitData 369077 where
  t0 := Elkies28.K28Q035.datum012.translatedRoot
  t1 := Elkies28.K28Q035.datum013.translatedRoot
  t2 := Elkies28.K28Q035.datum014.translatedRoot
  exponent := Elkies28.K28Q035.datum012.exponent
  root0 := Elkies28.K28Q035.datum012.root
  root1 := Elkies28.K28Q035.datum013.root
  root2 := Elkies28.K28Q035.datum014.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138878)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31429, by decide⟩ ⟨31430, by decide⟩ ⟨31431, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138878) = [(31429, 2), (31430, 2), (31431, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum012 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum013 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum014 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q035.datum012 (mem157 Elkies28.K28Q035.datum012 hm0) ⟨31429, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum013 (mem157 Elkies28.K28Q035.datum013 hm1) ⟨31430, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum014 (mem157 Elkies28.K28Q035.datum014 hm2) ⟨31431, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138878

namespace Row138879
local instance : Fact (Nat.Prime 369293) := ⟨Elkies28.K28Q035.datum023.prime⟩
noncomputable def split : SplitData 369293 where
  t0 := Elkies28.K28Q035.datum023.translatedRoot
  t1 := Elkies28.K28Q035.datum024.translatedRoot
  t2 := Elkies28.K28Q035.datum025.translatedRoot
  exponent := Elkies28.K28Q035.datum023.exponent
  root0 := Elkies28.K28Q035.datum023.root
  root1 := Elkies28.K28Q035.datum024.root
  root2 := Elkies28.K28Q035.datum025.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138879)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31440, by decide⟩ ⟨31441, by decide⟩ ⟨31442, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138879) = [(31440, 2), (31441, 2), (31442, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum023 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum024 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum025 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q035.datum023 (mem157 Elkies28.K28Q035.datum023 hm0) ⟨31440, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum024 (mem157 Elkies28.K28Q035.datum024 hm1) ⟨31441, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum025 (mem157 Elkies28.K28Q035.datum025 hm2) ⟨31442, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138879

namespace Row138880
local instance : Fact (Nat.Prime 369487) := ⟨Elkies28.K28Q035.datum033.prime⟩
noncomputable def split : SplitData 369487 where
  t0 := Elkies28.K28Q035.datum033.translatedRoot
  t1 := Elkies28.K28Q035.datum034.translatedRoot
  t2 := Elkies28.K28Q035.datum035.translatedRoot
  exponent := Elkies28.K28Q035.datum033.exponent
  root0 := Elkies28.K28Q035.datum033.root
  root1 := Elkies28.K28Q035.datum034.root
  root2 := Elkies28.K28Q035.datum035.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138880)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31450, by decide⟩ ⟨31451, by decide⟩ ⟨31452, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138880) = [(31450, 2), (31451, 2), (31452, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum033 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum034 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum035 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q035.datum033 (mem157 Elkies28.K28Q035.datum033 hm0) ⟨31450, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum034 (mem157 Elkies28.K28Q035.datum034 hm1) ⟨31451, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum035 (mem157 Elkies28.K28Q035.datum035 hm2) ⟨31452, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138880

namespace Row138881
local instance : Fact (Nat.Prime 369581) := ⟨Elkies28.K28Q035.datum038.prime⟩
noncomputable def split : SplitData 369581 where
  t0 := Elkies28.K28Q035.datum038.translatedRoot
  t1 := Elkies28.K28Q035.datum039.translatedRoot
  t2 := Elkies28.K28Q035.datum040.translatedRoot
  exponent := Elkies28.K28Q035.datum038.exponent
  root0 := Elkies28.K28Q035.datum038.root
  root1 := Elkies28.K28Q035.datum039.root
  root2 := Elkies28.K28Q035.datum040.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138881)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31455, by decide⟩ ⟨31456, by decide⟩ ⟨31457, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138881) = [(31455, 2), (31456, 2), (31457, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum038 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum039 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum040 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q035.datum038 (mem157 Elkies28.K28Q035.datum038 hm0) ⟨31455, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum039 (mem157 Elkies28.K28Q035.datum039 hm1) ⟨31456, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum040 (mem157 Elkies28.K28Q035.datum040 hm2) ⟨31457, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138881

namespace Row138882
local instance : Fact (Nat.Prime 369709) := ⟨Elkies28.K28Q035.datum044.prime⟩
noncomputable def split : SplitData 369709 where
  t0 := Elkies28.K28Q035.datum044.translatedRoot
  t1 := Elkies28.K28Q035.datum045.translatedRoot
  t2 := Elkies28.K28Q035.datum046.translatedRoot
  exponent := Elkies28.K28Q035.datum044.exponent
  root0 := Elkies28.K28Q035.datum044.root
  root1 := Elkies28.K28Q035.datum045.root
  root2 := Elkies28.K28Q035.datum046.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138882)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31461, by decide⟩ ⟨31462, by decide⟩ ⟨31463, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138882) = [(31461, 2), (31462, 2), (31463, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum044 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum045 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum046 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q035.datum044 (mem157 Elkies28.K28Q035.datum044 hm0) ⟨31461, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum045 (mem157 Elkies28.K28Q035.datum045 hm1) ⟨31462, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum046 (mem157 Elkies28.K28Q035.datum046 hm2) ⟨31463, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138882

namespace Row138883
local instance : Fact (Nat.Prime 369731) := ⟨Elkies28.K28Q035.datum047.prime⟩
noncomputable def split : SplitData 369731 where
  t0 := Elkies28.K28Q035.datum047.translatedRoot
  t1 := Elkies28.K28Q035.datum048.translatedRoot
  t2 := Elkies28.K28Q035.datum049.translatedRoot
  exponent := Elkies28.K28Q035.datum047.exponent
  root0 := Elkies28.K28Q035.datum047.root
  root1 := Elkies28.K28Q035.datum048.root
  root2 := Elkies28.K28Q035.datum049.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138883)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31464, by decide⟩ ⟨31465, by decide⟩ ⟨31466, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138883) = [(31464, 2), (31465, 2), (31466, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum047 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum048 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum049 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q035.datum047 (mem157 Elkies28.K28Q035.datum047 hm0) ⟨31464, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum048 (mem157 Elkies28.K28Q035.datum048 hm1) ⟨31465, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum049 (mem157 Elkies28.K28Q035.datum049 hm2) ⟨31466, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138883

namespace Row138884
local instance : Fact (Nat.Prime 369851) := ⟨Elkies28.K28Q035.datum054.prime⟩
noncomputable def split : SplitData 369851 where
  t0 := Elkies28.K28Q035.datum054.translatedRoot
  t1 := Elkies28.K28Q035.datum055.translatedRoot
  t2 := Elkies28.K28Q035.datum056.translatedRoot
  exponent := Elkies28.K28Q035.datum054.exponent
  root0 := Elkies28.K28Q035.datum054.root
  root1 := Elkies28.K28Q035.datum055.root
  root2 := Elkies28.K28Q035.datum056.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138884)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31471, by decide⟩ ⟨31472, by decide⟩ ⟨31473, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138884) = [(31471, 2), (31472, 2), (31473, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum054 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum055 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum056 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q035.datum054 (mem157 Elkies28.K28Q035.datum054 hm0) ⟨31471, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum055 (mem157 Elkies28.K28Q035.datum055 hm1) ⟨31472, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum056 (mem157 Elkies28.K28Q035.datum056 hm2) ⟨31473, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138884

namespace Row138885
local instance : Fact (Nat.Prime 369877) := ⟨Elkies28.K28Q035.datum057.prime⟩
noncomputable def split : SplitData 369877 where
  t0 := Elkies28.K28Q035.datum057.translatedRoot
  t1 := Elkies28.K28Q035.datum058.translatedRoot
  t2 := Elkies28.K28Q035.datum059.translatedRoot
  exponent := Elkies28.K28Q035.datum057.exponent
  root0 := Elkies28.K28Q035.datum057.root
  root1 := Elkies28.K28Q035.datum058.root
  root2 := Elkies28.K28Q035.datum059.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138885)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31474, by decide⟩ ⟨31475, by decide⟩ ⟨31476, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138885) = [(31474, 2), (31475, 2), (31476, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum057 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum058 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum059 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q035.datum057 (mem157 Elkies28.K28Q035.datum057 hm0) ⟨31474, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum058 (mem157 Elkies28.K28Q035.datum058 hm1) ⟨31475, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum059 (mem157 Elkies28.K28Q035.datum059 hm2) ⟨31476, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138885

namespace Row138886
local instance : Fact (Nat.Prime 369947) := ⟨Elkies28.K28Q035.datum061.prime⟩
noncomputable def split : SplitData 369947 where
  t0 := Elkies28.K28Q035.datum061.translatedRoot
  t1 := Elkies28.K28Q035.datum062.translatedRoot
  t2 := Elkies28.K28Q035.datum063.translatedRoot
  exponent := Elkies28.K28Q035.datum061.exponent
  root0 := Elkies28.K28Q035.datum061.root
  root1 := Elkies28.K28Q035.datum062.root
  root2 := Elkies28.K28Q035.datum063.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138886)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31478, by decide⟩ ⟨31479, by decide⟩ ⟨31480, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138886) = [(31478, 2), (31479, 2), (31480, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum061 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum062 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum063 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q035.datum061 (mem157 Elkies28.K28Q035.datum061 hm0) ⟨31478, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum062 (mem157 Elkies28.K28Q035.datum062 hm1) ⟨31479, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum063 (mem157 Elkies28.K28Q035.datum063 hm2) ⟨31480, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138886

namespace Row138887
local instance : Fact (Nat.Prime 369991) := ⟨Elkies28.K28Q035.datum068.prime⟩
noncomputable def split : SplitData 369991 where
  t0 := Elkies28.K28Q035.datum068.translatedRoot
  t1 := Elkies28.K28Q035.datum069.translatedRoot
  t2 := Elkies28.K28Q035.datum070.translatedRoot
  exponent := Elkies28.K28Q035.datum068.exponent
  root0 := Elkies28.K28Q035.datum068.root
  root1 := Elkies28.K28Q035.datum069.root
  root2 := Elkies28.K28Q035.datum070.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138887)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31485, by decide⟩ ⟨31486, by decide⟩ ⟨31487, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138887) = [(31485, 2), (31486, 2), (31487, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum068 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum069 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum070 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q035.datum068 (mem157 Elkies28.K28Q035.datum068 hm0) ⟨31485, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum069 (mem157 Elkies28.K28Q035.datum069 hm1) ⟨31486, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum070 (mem157 Elkies28.K28Q035.datum070 hm2) ⟨31487, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138887

namespace Row138888
local instance : Fact (Nat.Prime 370169) := ⟨Elkies28.K28Q035.datum083.prime⟩
noncomputable def split : SplitData 370169 where
  t0 := Elkies28.K28Q035.datum083.translatedRoot
  t1 := Elkies28.K28Q035.datum084.translatedRoot
  t2 := Elkies28.K28Q035.datum085.translatedRoot
  exponent := Elkies28.K28Q035.datum083.exponent
  root0 := Elkies28.K28Q035.datum083.root
  root1 := Elkies28.K28Q035.datum084.root
  root2 := Elkies28.K28Q035.datum085.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138888)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31500, by decide⟩ ⟨31501, by decide⟩ ⟨31502, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138888) = [(31500, 2), (31501, 2), (31502, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum083 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum084 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum085 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q035.datum083 (mem157 Elkies28.K28Q035.datum083 hm0) ⟨31500, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum084 (mem157 Elkies28.K28Q035.datum084 hm1) ⟨31501, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum085 (mem157 Elkies28.K28Q035.datum085 hm2) ⟨31502, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138888

namespace Row138889
local instance : Fact (Nat.Prime 370241) := ⟨Elkies28.K28Q035.datum088.prime⟩
noncomputable def split : SplitData 370241 where
  t0 := Elkies28.K28Q035.datum088.translatedRoot
  t1 := Elkies28.K28Q035.datum089.translatedRoot
  t2 := Elkies28.K28Q035.datum090.translatedRoot
  exponent := Elkies28.K28Q035.datum088.exponent
  root0 := Elkies28.K28Q035.datum088.root
  root1 := Elkies28.K28Q035.datum089.root
  root2 := Elkies28.K28Q035.datum090.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138889)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31505, by decide⟩ ⟨31506, by decide⟩ ⟨31507, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138889) = [(31505, 2), (31506, 2), (31507, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum088 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum089 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum090 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q035.datum088 (mem157 Elkies28.K28Q035.datum088 hm0) ⟨31505, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum089 (mem157 Elkies28.K28Q035.datum089 hm1) ⟨31506, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum090 (mem157 Elkies28.K28Q035.datum090 hm2) ⟨31507, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138889

namespace Row138890
local instance : Fact (Nat.Prime 370451) := ⟨Elkies28.K28Q035.datum100.prime⟩
noncomputable def split : SplitData 370451 where
  t0 := Elkies28.K28Q035.datum100.translatedRoot
  t1 := Elkies28.K28Q035.datum101.translatedRoot
  t2 := Elkies28.K28Q035.datum102.translatedRoot
  exponent := Elkies28.K28Q035.datum100.exponent
  root0 := Elkies28.K28Q035.datum100.root
  root1 := Elkies28.K28Q035.datum101.root
  root2 := Elkies28.K28Q035.datum102.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138890)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31517, by decide⟩ ⟨31518, by decide⟩ ⟨31519, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138890) = [(31517, 2), (31518, 2), (31519, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum100 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum101 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum102 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q035.datum100 (mem157 Elkies28.K28Q035.datum100 hm0) ⟨31517, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum101 (mem157 Elkies28.K28Q035.datum101 hm1) ⟨31518, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum102 (mem157 Elkies28.K28Q035.datum102 hm2) ⟨31519, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138890

namespace Row138891
local instance : Fact (Nat.Prime 370463) := ⟨Elkies28.K28Q035.datum103.prime⟩
noncomputable def split : SplitData 370463 where
  t0 := Elkies28.K28Q035.datum103.translatedRoot
  t1 := Elkies28.K28Q035.datum104.translatedRoot
  t2 := Elkies28.K28Q035.datum105.translatedRoot
  exponent := Elkies28.K28Q035.datum103.exponent
  root0 := Elkies28.K28Q035.datum103.root
  root1 := Elkies28.K28Q035.datum104.root
  root2 := Elkies28.K28Q035.datum105.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138891)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31520, by decide⟩ ⟨31521, by decide⟩ ⟨31522, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138891) = [(31520, 2), (31521, 2), (31522, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum103 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum104 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum105 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q035.datum103 (mem157 Elkies28.K28Q035.datum103 hm0) ⟨31520, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum104 (mem157 Elkies28.K28Q035.datum104 hm1) ⟨31521, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum105 (mem157 Elkies28.K28Q035.datum105 hm2) ⟨31522, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138891

namespace Row138892
local instance : Fact (Nat.Prime 370471) := ⟨Elkies28.K28Q035.datum106.prime⟩
noncomputable def split : SplitData 370471 where
  t0 := Elkies28.K28Q035.datum106.translatedRoot
  t1 := Elkies28.K28Q035.datum107.translatedRoot
  t2 := Elkies28.K28Q035.datum108.translatedRoot
  exponent := Elkies28.K28Q035.datum106.exponent
  root0 := Elkies28.K28Q035.datum106.root
  root1 := Elkies28.K28Q035.datum107.root
  root2 := Elkies28.K28Q035.datum108.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138892)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31523, by decide⟩ ⟨31524, by decide⟩ ⟨31525, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138892) = [(31523, 2), (31524, 2), (31525, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum106 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum107 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum108 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q035.datum106 (mem157 Elkies28.K28Q035.datum106 hm0) ⟨31523, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum107 (mem157 Elkies28.K28Q035.datum107 hm1) ⟨31524, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum108 (mem157 Elkies28.K28Q035.datum108 hm2) ⟨31525, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138892

namespace Row138893
local instance : Fact (Nat.Prime 370561) := ⟨Elkies28.K28Q035.datum114.prime⟩
noncomputable def split : SplitData 370561 where
  t0 := Elkies28.K28Q035.datum114.translatedRoot
  t1 := Elkies28.K28Q035.datum115.translatedRoot
  t2 := Elkies28.K28Q035.datum116.translatedRoot
  exponent := Elkies28.K28Q035.datum114.exponent
  root0 := Elkies28.K28Q035.datum114.root
  root1 := Elkies28.K28Q035.datum115.root
  root2 := Elkies28.K28Q035.datum116.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138893)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31531, by decide⟩ ⟨31532, by decide⟩ ⟨31533, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138893) = [(31531, 2), (31532, 2), (31533, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum114 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum115 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum116 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q035.datum114 (mem157 Elkies28.K28Q035.datum114 hm0) ⟨31531, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum115 (mem157 Elkies28.K28Q035.datum115 hm1) ⟨31532, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum116 (mem157 Elkies28.K28Q035.datum116 hm2) ⟨31533, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138893

namespace Row138894
local instance : Fact (Nat.Prime 370679) := ⟨Elkies28.K28Q035.datum124.prime⟩
noncomputable def split : SplitData 370679 where
  t0 := Elkies28.K28Q035.datum124.translatedRoot
  t1 := Elkies28.K28Q035.datum125.translatedRoot
  t2 := Elkies28.K28Q035.datum126.translatedRoot
  exponent := Elkies28.K28Q035.datum124.exponent
  root0 := Elkies28.K28Q035.datum124.root
  root1 := Elkies28.K28Q035.datum125.root
  root2 := Elkies28.K28Q035.datum126.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138894)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31541, by decide⟩ ⟨31542, by decide⟩ ⟨31543, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138894) = [(31541, 2), (31542, 2), (31543, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum124 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum125 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum126 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q035.datum124 (mem157 Elkies28.K28Q035.datum124 hm0) ⟨31541, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum125 (mem157 Elkies28.K28Q035.datum125 hm1) ⟨31542, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum126 (mem157 Elkies28.K28Q035.datum126 hm2) ⟨31543, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138894

namespace Row138895
local instance : Fact (Nat.Prime 370693) := ⟨Elkies28.K28Q035.datum127.prime⟩
noncomputable def split : SplitData 370693 where
  t0 := Elkies28.K28Q035.datum127.translatedRoot
  t1 := Elkies28.K28Q035.datum128.translatedRoot
  t2 := Elkies28.K28Q035.datum129.translatedRoot
  exponent := Elkies28.K28Q035.datum127.exponent
  root0 := Elkies28.K28Q035.datum127.root
  root1 := Elkies28.K28Q035.datum128.root
  root2 := Elkies28.K28Q035.datum129.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138895)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31544, by decide⟩ ⟨31545, by decide⟩ ⟨31546, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138895) = [(31544, 2), (31545, 2), (31546, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum127 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum128 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum129 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q035.datum127 (mem157 Elkies28.K28Q035.datum127 hm0) ⟨31544, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum128 (mem157 Elkies28.K28Q035.datum128 hm1) ⟨31545, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum129 (mem157 Elkies28.K28Q035.datum129 hm2) ⟨31546, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138895

namespace Row138896
local instance : Fact (Nat.Prime 370793) := ⟨Elkies28.K28Q035.datum132.prime⟩
noncomputable def split : SplitData 370793 where
  t0 := Elkies28.K28Q035.datum132.translatedRoot
  t1 := Elkies28.K28Q035.datum133.translatedRoot
  t2 := Elkies28.K28Q035.datum134.translatedRoot
  exponent := Elkies28.K28Q035.datum132.exponent
  root0 := Elkies28.K28Q035.datum132.root
  root1 := Elkies28.K28Q035.datum133.root
  root2 := Elkies28.K28Q035.datum134.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138896)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31549, by decide⟩ ⟨31550, by decide⟩ ⟨31551, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138896) = [(31549, 2), (31550, 2), (31551, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum132 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum133 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum134 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q035.datum132 (mem157 Elkies28.K28Q035.datum132 hm0) ⟨31549, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum133 (mem157 Elkies28.K28Q035.datum133 hm1) ⟨31550, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum134 (mem157 Elkies28.K28Q035.datum134 hm2) ⟨31551, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138896

namespace Row138897
local instance : Fact (Nat.Prime 370883) := ⟨Elkies28.K28Q035.datum140.prime⟩
noncomputable def split : SplitData 370883 where
  t0 := Elkies28.K28Q035.datum140.translatedRoot
  t1 := Elkies28.K28Q035.datum141.translatedRoot
  t2 := Elkies28.K28Q035.datum142.translatedRoot
  exponent := Elkies28.K28Q035.datum140.exponent
  root0 := Elkies28.K28Q035.datum140.root
  root1 := Elkies28.K28Q035.datum141.root
  root2 := Elkies28.K28Q035.datum142.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138897)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31557, by decide⟩ ⟨31558, by decide⟩ ⟨31559, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138897) = [(31557, 2), (31558, 2), (31559, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum140 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum141 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum142 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q035.datum140 (mem157 Elkies28.K28Q035.datum140 hm0) ⟨31557, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum141 (mem157 Elkies28.K28Q035.datum141 hm1) ⟨31558, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum142 (mem157 Elkies28.K28Q035.datum142 hm2) ⟨31559, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138897

namespace Row138898
local instance : Fact (Nat.Prime 371057) := ⟨Elkies28.K28Q035.datum147.prime⟩
noncomputable def split : SplitData 371057 where
  t0 := Elkies28.K28Q035.datum147.translatedRoot
  t1 := Elkies28.K28Q035.datum148.translatedRoot
  t2 := Elkies28.K28Q035.datum149.translatedRoot
  exponent := Elkies28.K28Q035.datum147.exponent
  root0 := Elkies28.K28Q035.datum147.root
  root1 := Elkies28.K28Q035.datum148.root
  root2 := Elkies28.K28Q035.datum149.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138898)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31564, by decide⟩ ⟨31565, by decide⟩ ⟨31566, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138898) = [(31564, 2), (31565, 2), (31566, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum147 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum148 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum149 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q035.datum147 (mem157 Elkies28.K28Q035.datum147 hm0) ⟨31564, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum148 (mem157 Elkies28.K28Q035.datum148 hm1) ⟨31565, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum149 (mem157 Elkies28.K28Q035.datum149 hm2) ⟨31566, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138898

namespace Row138899
local instance : Fact (Nat.Prime 371087) := ⟨Elkies28.K28Q035.datum152.prime⟩
noncomputable def split : SplitData 371087 where
  t0 := Elkies28.K28Q035.datum152.translatedRoot
  t1 := Elkies28.K28Q035.datum153.translatedRoot
  t2 := Elkies28.K28Q035.datum154.translatedRoot
  exponent := Elkies28.K28Q035.datum152.exponent
  root0 := Elkies28.K28Q035.datum152.root
  root1 := Elkies28.K28Q035.datum153.root
  root2 := Elkies28.K28Q035.datum154.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138899)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31569, by decide⟩ ⟨31570, by decide⟩ ⟨31571, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138899) = [(31569, 2), (31570, 2), (31571, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum152 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum153 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum154 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q035.datum152 (mem157 Elkies28.K28Q035.datum152 hm0) ⟨31569, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum153 (mem157 Elkies28.K28Q035.datum153 hm1) ⟨31570, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum154 (mem157 Elkies28.K28Q035.datum154 hm2) ⟨31571, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138899

namespace Row138900
local instance : Fact (Nat.Prime 371249) := ⟨Elkies28.K28Q035.datum161.prime⟩
noncomputable def split : SplitData 371249 where
  t0 := Elkies28.K28Q035.datum161.translatedRoot
  t1 := Elkies28.K28Q035.datum162.translatedRoot
  t2 := Elkies28.K28Q035.datum163.translatedRoot
  exponent := Elkies28.K28Q035.datum161.exponent
  root0 := Elkies28.K28Q035.datum161.root
  root1 := Elkies28.K28Q035.datum162.root
  root2 := Elkies28.K28Q035.datum163.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138900)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31578, by decide⟩ ⟨31579, by decide⟩ ⟨31580, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138900) = [(31578, 2), (31579, 2), (31580, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum161 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum162 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum163 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q035.datum161 (mem157 Elkies28.K28Q035.datum161 hm0) ⟨31578, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum162 (mem157 Elkies28.K28Q035.datum162 hm1) ⟨31579, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum163 (mem157 Elkies28.K28Q035.datum163 hm2) ⟨31580, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138900

namespace Row138901
local instance : Fact (Nat.Prime 371447) := ⟨Elkies28.K28Q035.datum173.prime⟩
noncomputable def split : SplitData 371447 where
  t0 := Elkies28.K28Q035.datum173.translatedRoot
  t1 := Elkies28.K28Q035.datum174.translatedRoot
  t2 := Elkies28.K28Q035.datum175.translatedRoot
  exponent := Elkies28.K28Q035.datum173.exponent
  root0 := Elkies28.K28Q035.datum173.root
  root1 := Elkies28.K28Q035.datum174.root
  root2 := Elkies28.K28Q035.datum175.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138901)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31590, by decide⟩ ⟨31591, by decide⟩ ⟨31592, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138901) = [(31590, 2), (31591, 2), (31592, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum173 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum174 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum175 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q035.datum173 (mem157 Elkies28.K28Q035.datum173 hm0) ⟨31590, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum174 (mem157 Elkies28.K28Q035.datum174 hm1) ⟨31591, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum175 (mem157 Elkies28.K28Q035.datum175 hm2) ⟨31592, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138901

namespace Row138902
local instance : Fact (Nat.Prime 371453) := ⟨Elkies28.K28Q035.datum176.prime⟩
noncomputable def split : SplitData 371453 where
  t0 := Elkies28.K28Q035.datum176.translatedRoot
  t1 := Elkies28.K28Q035.datum177.translatedRoot
  t2 := Elkies28.K28Q035.datum178.translatedRoot
  exponent := Elkies28.K28Q035.datum176.exponent
  root0 := Elkies28.K28Q035.datum176.root
  root1 := Elkies28.K28Q035.datum177.root
  root2 := Elkies28.K28Q035.datum178.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138902)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31593, by decide⟩ ⟨31594, by decide⟩ ⟨31595, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138902) = [(31593, 2), (31594, 2), (31595, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum176 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum177 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum178 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q035.datum176 (mem157 Elkies28.K28Q035.datum176 hm0) ⟨31593, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum177 (mem157 Elkies28.K28Q035.datum177 hm1) ⟨31594, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum178 (mem157 Elkies28.K28Q035.datum178 hm2) ⟨31595, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138902

namespace Row138903
local instance : Fact (Nat.Prime 371471) := ⟨Elkies28.K28Q035.datum179.prime⟩
noncomputable def split : SplitData 371471 where
  t0 := Elkies28.K28Q035.datum179.translatedRoot
  t1 := Elkies28.K28Q035.datum180.translatedRoot
  t2 := Elkies28.K28Q035.datum181.translatedRoot
  exponent := Elkies28.K28Q035.datum179.exponent
  root0 := Elkies28.K28Q035.datum179.root
  root1 := Elkies28.K28Q035.datum180.root
  root2 := Elkies28.K28Q035.datum181.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138903)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31596, by decide⟩ ⟨31597, by decide⟩ ⟨31598, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138903) = [(31596, 2), (31597, 2), (31598, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum179 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum180 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum181 ∈ Elkies28.K28C157.rawData := by simp [Elkies28.K28C157.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q035.datum179 (mem157 Elkies28.K28Q035.datum179 hm0) ⟨31596, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum180 (mem157 Elkies28.K28Q035.datum180 hm1) ⟨31597, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum181 (mem157 Elkies28.K28Q035.datum181 hm2) ⟨31598, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138903

namespace Row138904
local instance : Fact (Nat.Prime 371509) := ⟨Elkies28.K28Q035.datum183.prime⟩
noncomputable def split : SplitData 371509 where
  t0 := Elkies28.K28Q035.datum183.translatedRoot
  t1 := Elkies28.K28Q035.datum184.translatedRoot
  t2 := Elkies28.K28Q035.datum185.translatedRoot
  exponent := Elkies28.K28Q035.datum183.exponent
  root0 := Elkies28.K28Q035.datum183.root
  root1 := Elkies28.K28Q035.datum184.root
  root2 := Elkies28.K28Q035.datum185.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138904)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31600, by decide⟩ ⟨31601, by decide⟩ ⟨31602, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138904) = [(31600, 2), (31601, 2), (31602, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum183 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum184 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum185 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q035.datum183 (mem158 Elkies28.K28Q035.datum183 hm0) ⟨31600, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum184 (mem158 Elkies28.K28Q035.datum184 hm1) ⟨31601, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum185 (mem158 Elkies28.K28Q035.datum185 hm2) ⟨31602, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138904

namespace Row138905
local instance : Fact (Nat.Prime 371633) := ⟨Elkies28.K28Q035.datum192.prime⟩
noncomputable def split : SplitData 371633 where
  t0 := Elkies28.K28Q035.datum192.translatedRoot
  t1 := Elkies28.K28Q035.datum193.translatedRoot
  t2 := Elkies28.K28Q035.datum194.translatedRoot
  exponent := Elkies28.K28Q035.datum192.exponent
  root0 := Elkies28.K28Q035.datum192.root
  root1 := Elkies28.K28Q035.datum193.root
  root2 := Elkies28.K28Q035.datum194.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138905)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31609, by decide⟩ ⟨31610, by decide⟩ ⟨31611, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138905) = [(31609, 2), (31610, 2), (31611, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum192 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum193 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum194 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q035.datum192 (mem158 Elkies28.K28Q035.datum192 hm0) ⟨31609, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum193 (mem158 Elkies28.K28Q035.datum193 hm1) ⟨31610, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum194 (mem158 Elkies28.K28Q035.datum194 hm2) ⟨31611, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138905

namespace Row138906
local instance : Fact (Nat.Prime 371663) := ⟨Elkies28.K28Q035.datum196.prime⟩
noncomputable def split : SplitData 371663 where
  t0 := Elkies28.K28Q035.datum196.translatedRoot
  t1 := Elkies28.K28Q035.datum197.translatedRoot
  t2 := Elkies28.K28Q035.datum198.translatedRoot
  exponent := Elkies28.K28Q035.datum196.exponent
  root0 := Elkies28.K28Q035.datum196.root
  root1 := Elkies28.K28Q035.datum197.root
  root2 := Elkies28.K28Q035.datum198.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138906)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31613, by decide⟩ ⟨31614, by decide⟩ ⟨31615, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138906) = [(31613, 2), (31614, 2), (31615, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum196 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum197 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum198 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q035.datum196 (mem158 Elkies28.K28Q035.datum196 hm0) ⟨31613, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum197 (mem158 Elkies28.K28Q035.datum197 hm1) ⟨31614, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum198 (mem158 Elkies28.K28Q035.datum198 hm2) ⟨31615, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138906

namespace Row138907
local instance : Fact (Nat.Prime 371779) := ⟨Elkies28.K28Q035.datum200.prime⟩
noncomputable def split : SplitData 371779 where
  t0 := Elkies28.K28Q035.datum200.translatedRoot
  t1 := Elkies28.K28Q035.datum201.translatedRoot
  t2 := Elkies28.K28Q035.datum202.translatedRoot
  exponent := Elkies28.K28Q035.datum200.exponent
  root0 := Elkies28.K28Q035.datum200.root
  root1 := Elkies28.K28Q035.datum201.root
  root2 := Elkies28.K28Q035.datum202.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138907)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31617, by decide⟩ ⟨31618, by decide⟩ ⟨31619, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138907) = [(31617, 2), (31618, 2), (31619, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum200 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum201 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum202 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q035.datum200 (mem158 Elkies28.K28Q035.datum200 hm0) ⟨31617, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum201 (mem158 Elkies28.K28Q035.datum201 hm1) ⟨31618, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum202 (mem158 Elkies28.K28Q035.datum202 hm2) ⟨31619, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138907

namespace Row138908
local instance : Fact (Nat.Prime 371837) := ⟨Elkies28.K28Q035.datum205.prime⟩
noncomputable def split : SplitData 371837 where
  t0 := Elkies28.K28Q035.datum205.translatedRoot
  t1 := Elkies28.K28Q035.datum206.translatedRoot
  t2 := Elkies28.K28Q035.datum207.translatedRoot
  exponent := Elkies28.K28Q035.datum205.exponent
  root0 := Elkies28.K28Q035.datum205.root
  root1 := Elkies28.K28Q035.datum206.root
  root2 := Elkies28.K28Q035.datum207.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138908)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31622, by decide⟩ ⟨31623, by decide⟩ ⟨31624, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138908) = [(31622, 2), (31623, 2), (31624, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum205 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum206 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum207 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q035.datum205 (mem158 Elkies28.K28Q035.datum205 hm0) ⟨31622, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum206 (mem158 Elkies28.K28Q035.datum206 hm1) ⟨31623, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum207 (mem158 Elkies28.K28Q035.datum207 hm2) ⟨31624, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138908

namespace Row138909
local instance : Fact (Nat.Prime 371873) := ⟨Elkies28.K28Q035.datum210.prime⟩
noncomputable def split : SplitData 371873 where
  t0 := Elkies28.K28Q035.datum210.translatedRoot
  t1 := Elkies28.K28Q035.datum211.translatedRoot
  t2 := Elkies28.K28Q035.datum212.translatedRoot
  exponent := Elkies28.K28Q035.datum210.exponent
  root0 := Elkies28.K28Q035.datum210.root
  root1 := Elkies28.K28Q035.datum211.root
  root2 := Elkies28.K28Q035.datum212.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138909)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31627, by decide⟩ ⟨31628, by decide⟩ ⟨31629, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138909) = [(31627, 2), (31628, 2), (31629, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum210 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum211 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum212 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q035.datum210 (mem158 Elkies28.K28Q035.datum210 hm0) ⟨31627, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum211 (mem158 Elkies28.K28Q035.datum211 hm1) ⟨31628, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum212 (mem158 Elkies28.K28Q035.datum212 hm2) ⟨31629, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138909

namespace Row138910
local instance : Fact (Nat.Prime 371929) := ⟨Elkies28.K28Q035.datum213.prime⟩
noncomputable def split : SplitData 371929 where
  t0 := Elkies28.K28Q035.datum213.translatedRoot
  t1 := Elkies28.K28Q035.datum214.translatedRoot
  t2 := Elkies28.K28Q035.datum215.translatedRoot
  exponent := Elkies28.K28Q035.datum213.exponent
  root0 := Elkies28.K28Q035.datum213.root
  root1 := Elkies28.K28Q035.datum214.root
  root2 := Elkies28.K28Q035.datum215.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138910)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31630, by decide⟩ ⟨31631, by decide⟩ ⟨31632, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138910) = [(31630, 2), (31631, 2), (31632, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum213 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum214 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum215 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q035.datum213 (mem158 Elkies28.K28Q035.datum213 hm0) ⟨31630, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum214 (mem158 Elkies28.K28Q035.datum214 hm1) ⟨31631, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum215 (mem158 Elkies28.K28Q035.datum215 hm2) ⟨31632, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138910

namespace Row138911
local instance : Fact (Nat.Prime 371941) := ⟨Elkies28.K28Q035.datum217.prime⟩
noncomputable def split : SplitData 371941 where
  t0 := Elkies28.K28Q035.datum217.translatedRoot
  t1 := Elkies28.K28Q035.datum218.translatedRoot
  t2 := Elkies28.K28Q035.datum219.translatedRoot
  exponent := Elkies28.K28Q035.datum217.exponent
  root0 := Elkies28.K28Q035.datum217.root
  root1 := Elkies28.K28Q035.datum218.root
  root2 := Elkies28.K28Q035.datum219.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138911)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31634, by decide⟩ ⟨31635, by decide⟩ ⟨31636, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138911) = [(31634, 2), (31635, 2), (31636, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum217 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum218 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum219 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q035.datum217 (mem158 Elkies28.K28Q035.datum217 hm0) ⟨31634, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum218 (mem158 Elkies28.K28Q035.datum218 hm1) ⟨31635, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum219 (mem158 Elkies28.K28Q035.datum219 hm2) ⟨31636, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138911

namespace Row138912
local instance : Fact (Nat.Prime 372037) := ⟨Elkies28.K28Q035.datum224.prime⟩
noncomputable def split : SplitData 372037 where
  t0 := Elkies28.K28Q035.datum224.translatedRoot
  t1 := Elkies28.K28Q035.datum225.translatedRoot
  t2 := Elkies28.K28Q035.datum226.translatedRoot
  exponent := Elkies28.K28Q035.datum224.exponent
  root0 := Elkies28.K28Q035.datum224.root
  root1 := Elkies28.K28Q035.datum225.root
  root2 := Elkies28.K28Q035.datum226.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138912)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31641, by decide⟩ ⟨31642, by decide⟩ ⟨31643, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138912) = [(31641, 2), (31642, 2), (31643, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum224 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum225 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum226 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q035.datum224 (mem158 Elkies28.K28Q035.datum224 hm0) ⟨31641, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum225 (mem158 Elkies28.K28Q035.datum225 hm1) ⟨31642, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum226 (mem158 Elkies28.K28Q035.datum226 hm2) ⟨31643, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138912

namespace Row138913
local instance : Fact (Nat.Prime 372149) := ⟨Elkies28.K28Q035.datum233.prime⟩
noncomputable def split : SplitData 372149 where
  t0 := Elkies28.K28Q035.datum233.translatedRoot
  t1 := Elkies28.K28Q035.datum234.translatedRoot
  t2 := Elkies28.K28Q035.datum235.translatedRoot
  exponent := Elkies28.K28Q035.datum233.exponent
  root0 := Elkies28.K28Q035.datum233.root
  root1 := Elkies28.K28Q035.datum234.root
  root2 := Elkies28.K28Q035.datum235.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138913)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31650, by decide⟩ ⟨31651, by decide⟩ ⟨31652, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138913) = [(31650, 2), (31651, 2), (31652, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum233 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum234 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum235 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q035.datum233 (mem158 Elkies28.K28Q035.datum233 hm0) ⟨31650, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum234 (mem158 Elkies28.K28Q035.datum234 hm1) ⟨31651, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum235 (mem158 Elkies28.K28Q035.datum235 hm2) ⟨31652, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138913

namespace Row138914
local instance : Fact (Nat.Prime 372173) := ⟨Elkies28.K28Q035.datum236.prime⟩
noncomputable def split : SplitData 372173 where
  t0 := Elkies28.K28Q035.datum236.translatedRoot
  t1 := Elkies28.K28Q035.datum237.translatedRoot
  t2 := Elkies28.K28Q035.datum238.translatedRoot
  exponent := Elkies28.K28Q035.datum236.exponent
  root0 := Elkies28.K28Q035.datum236.root
  root1 := Elkies28.K28Q035.datum237.root
  root2 := Elkies28.K28Q035.datum238.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138914)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31653, by decide⟩ ⟨31654, by decide⟩ ⟨31655, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138914) = [(31653, 2), (31654, 2), (31655, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum236 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum237 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum238 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q035.datum236 (mem158 Elkies28.K28Q035.datum236 hm0) ⟨31653, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum237 (mem158 Elkies28.K28Q035.datum237 hm1) ⟨31654, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum238 (mem158 Elkies28.K28Q035.datum238 hm2) ⟨31655, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138914

namespace Row138915
local instance : Fact (Nat.Prime 372263) := ⟨Elkies28.K28Q035.datum242.prime⟩
noncomputable def split : SplitData 372263 where
  t0 := Elkies28.K28Q035.datum242.translatedRoot
  t1 := Elkies28.K28Q035.datum243.translatedRoot
  t2 := Elkies28.K28Q035.datum244.translatedRoot
  exponent := Elkies28.K28Q035.datum242.exponent
  root0 := Elkies28.K28Q035.datum242.root
  root1 := Elkies28.K28Q035.datum243.root
  root2 := Elkies28.K28Q035.datum244.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138915)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31659, by decide⟩ ⟨31660, by decide⟩ ⟨31661, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138915) = [(31659, 2), (31660, 2), (31661, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum242 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum243 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum244 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q035.datum242 (mem158 Elkies28.K28Q035.datum242 hm0) ⟨31659, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum243 (mem158 Elkies28.K28Q035.datum243 hm1) ⟨31660, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum244 (mem158 Elkies28.K28Q035.datum244 hm2) ⟨31661, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138915

namespace Row138916
local instance : Fact (Nat.Prime 372401) := ⟨Elkies28.K28Q035.datum251.prime⟩
noncomputable def split : SplitData 372401 where
  t0 := Elkies28.K28Q035.datum251.translatedRoot
  t1 := Elkies28.K28Q035.datum252.translatedRoot
  t2 := Elkies28.K28Q035.datum253.translatedRoot
  exponent := Elkies28.K28Q035.datum251.exponent
  root0 := Elkies28.K28Q035.datum251.root
  root1 := Elkies28.K28Q035.datum252.root
  root2 := Elkies28.K28Q035.datum253.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138916)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31668, by decide⟩ ⟨31669, by decide⟩ ⟨31670, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138916) = [(31668, 2), (31669, 2), (31670, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum251 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum252 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum253 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q035.datum251 (mem158 Elkies28.K28Q035.datum251 hm0) ⟨31668, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum252 (mem158 Elkies28.K28Q035.datum252 hm1) ⟨31669, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum253 (mem158 Elkies28.K28Q035.datum253 hm2) ⟨31670, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138916

namespace Row138917
local instance : Fact (Nat.Prime 372443) := ⟨Elkies28.K28Q035.datum255.prime⟩
noncomputable def split : SplitData 372443 where
  t0 := Elkies28.K28Q035.datum255.translatedRoot
  t1 := Elkies28.K28Q035.datum256.translatedRoot
  t2 := Elkies28.K28Q035.datum257.translatedRoot
  exponent := Elkies28.K28Q035.datum255.exponent
  root0 := Elkies28.K28Q035.datum255.root
  root1 := Elkies28.K28Q035.datum256.root
  root2 := Elkies28.K28Q035.datum257.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138917)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31672, by decide⟩ ⟨31673, by decide⟩ ⟨31674, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138917) = [(31672, 2), (31673, 2), (31674, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum255 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum256 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum257 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q035.datum255 (mem158 Elkies28.K28Q035.datum255 hm0) ⟨31672, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum256 (mem158 Elkies28.K28Q035.datum256 hm1) ⟨31673, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum257 (mem158 Elkies28.K28Q035.datum257 hm2) ⟨31674, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138917

namespace Row138918
local instance : Fact (Nat.Prime 372637) := ⟨Elkies28.K28Q035.datum266.prime⟩
noncomputable def split : SplitData 372637 where
  t0 := Elkies28.K28Q035.datum266.translatedRoot
  t1 := Elkies28.K28Q035.datum267.translatedRoot
  t2 := Elkies28.K28Q035.datum268.translatedRoot
  exponent := Elkies28.K28Q035.datum266.exponent
  root0 := Elkies28.K28Q035.datum266.root
  root1 := Elkies28.K28Q035.datum267.root
  root2 := Elkies28.K28Q035.datum268.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138918)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31683, by decide⟩ ⟨31684, by decide⟩ ⟨31685, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138918) = [(31683, 2), (31684, 2), (31685, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum266 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum267 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum268 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q035.datum266 (mem158 Elkies28.K28Q035.datum266 hm0) ⟨31683, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum267 (mem158 Elkies28.K28Q035.datum267 hm1) ⟨31684, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum268 (mem158 Elkies28.K28Q035.datum268 hm2) ⟨31685, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138918

namespace Row138919
local instance : Fact (Nat.Prime 372689) := ⟨Elkies28.K28Q035.datum272.prime⟩
noncomputable def split : SplitData 372689 where
  t0 := Elkies28.K28Q035.datum272.translatedRoot
  t1 := Elkies28.K28Q035.datum273.translatedRoot
  t2 := Elkies28.K28Q035.datum274.translatedRoot
  exponent := Elkies28.K28Q035.datum272.exponent
  root0 := Elkies28.K28Q035.datum272.root
  root1 := Elkies28.K28Q035.datum273.root
  root2 := Elkies28.K28Q035.datum274.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138919)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31689, by decide⟩ ⟨31690, by decide⟩ ⟨31691, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138919) = [(31689, 2), (31690, 2), (31691, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum272 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum273 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum274 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q035.datum272 (mem158 Elkies28.K28Q035.datum272 hm0) ⟨31689, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum273 (mem158 Elkies28.K28Q035.datum273 hm1) ⟨31690, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum274 (mem158 Elkies28.K28Q035.datum274 hm2) ⟨31691, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138919

namespace Row138920
local instance : Fact (Nat.Prime 372763) := ⟨Elkies28.K28Q035.datum279.prime⟩
noncomputable def split : SplitData 372763 where
  t0 := Elkies28.K28Q035.datum279.translatedRoot
  t1 := Elkies28.K28Q035.datum280.translatedRoot
  t2 := Elkies28.K28Q035.datum281.translatedRoot
  exponent := Elkies28.K28Q035.datum279.exponent
  root0 := Elkies28.K28Q035.datum279.root
  root1 := Elkies28.K28Q035.datum280.root
  root2 := Elkies28.K28Q035.datum281.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138920)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31696, by decide⟩ ⟨31697, by decide⟩ ⟨31698, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138920) = [(31696, 2), (31697, 2), (31698, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum279 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum280 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum281 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q035.datum279 (mem158 Elkies28.K28Q035.datum279 hm0) ⟨31696, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum280 (mem158 Elkies28.K28Q035.datum280 hm1) ⟨31697, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum281 (mem158 Elkies28.K28Q035.datum281 hm2) ⟨31698, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138920

namespace Row138921
local instance : Fact (Nat.Prime 372971) := ⟨Elkies28.K28Q035.datum292.prime⟩
noncomputable def split : SplitData 372971 where
  t0 := Elkies28.K28Q035.datum292.translatedRoot
  t1 := Elkies28.K28Q035.datum293.translatedRoot
  t2 := Elkies28.K28Q035.datum294.translatedRoot
  exponent := Elkies28.K28Q035.datum292.exponent
  root0 := Elkies28.K28Q035.datum292.root
  root1 := Elkies28.K28Q035.datum293.root
  root2 := Elkies28.K28Q035.datum294.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138921)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31709, by decide⟩ ⟨31710, by decide⟩ ⟨31711, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138921) = [(31709, 2), (31710, 2), (31711, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum292 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum293 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum294 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q035.datum292 (mem158 Elkies28.K28Q035.datum292 hm0) ⟨31709, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum293 (mem158 Elkies28.K28Q035.datum293 hm1) ⟨31710, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum294 (mem158 Elkies28.K28Q035.datum294 hm2) ⟨31711, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138921

namespace Row138922
local instance : Fact (Nat.Prime 373003) := ⟨Elkies28.K28Q035.datum296.prime⟩
noncomputable def split : SplitData 373003 where
  t0 := Elkies28.K28Q035.datum296.translatedRoot
  t1 := Elkies28.K28Q035.datum297.translatedRoot
  t2 := Elkies28.K28Q035.datum298.translatedRoot
  exponent := Elkies28.K28Q035.datum296.exponent
  root0 := Elkies28.K28Q035.datum296.root
  root1 := Elkies28.K28Q035.datum297.root
  root2 := Elkies28.K28Q035.datum298.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138922)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31713, by decide⟩ ⟨31714, by decide⟩ ⟨31715, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138922) = [(31713, 2), (31714, 2), (31715, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum296 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum297 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum298 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q035.datum296 (mem158 Elkies28.K28Q035.datum296 hm0) ⟨31713, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum297 (mem158 Elkies28.K28Q035.datum297 hm1) ⟨31714, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum298 (mem158 Elkies28.K28Q035.datum298 hm2) ⟨31715, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138922

namespace Row138923
local instance : Fact (Nat.Prime 373007) := ⟨Elkies28.K28Q035.datum299.prime⟩
noncomputable def split : SplitData 373007 where
  t0 := Elkies28.K28Q035.datum299.translatedRoot
  t1 := Elkies28.K28Q035.datum300.translatedRoot
  t2 := Elkies28.K28Q035.datum301.translatedRoot
  exponent := Elkies28.K28Q035.datum299.exponent
  root0 := Elkies28.K28Q035.datum299.root
  root1 := Elkies28.K28Q035.datum300.root
  root2 := Elkies28.K28Q035.datum301.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138923)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31716, by decide⟩ ⟨31717, by decide⟩ ⟨31718, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138923) = [(31716, 2), (31717, 2), (31718, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum299 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum300 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum301 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q035.datum299 (mem158 Elkies28.K28Q035.datum299 hm0) ⟨31716, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum300 (mem158 Elkies28.K28Q035.datum300 hm1) ⟨31717, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum301 (mem158 Elkies28.K28Q035.datum301 hm2) ⟨31718, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138923

namespace Row138924
local instance : Fact (Nat.Prime 373049) := ⟨Elkies28.K28Q035.datum303.prime⟩
noncomputable def split : SplitData 373049 where
  t0 := Elkies28.K28Q035.datum303.translatedRoot
  t1 := Elkies28.K28Q035.datum304.translatedRoot
  t2 := Elkies28.K28Q035.datum305.translatedRoot
  exponent := Elkies28.K28Q035.datum303.exponent
  root0 := Elkies28.K28Q035.datum303.root
  root1 := Elkies28.K28Q035.datum304.root
  root2 := Elkies28.K28Q035.datum305.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138924)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31720, by decide⟩ ⟨31721, by decide⟩ ⟨31722, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138924) = [(31720, 2), (31721, 2), (31722, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum303 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum304 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum305 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q035.datum303 (mem158 Elkies28.K28Q035.datum303 hm0) ⟨31720, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum304 (mem158 Elkies28.K28Q035.datum304 hm1) ⟨31721, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum305 (mem158 Elkies28.K28Q035.datum305 hm2) ⟨31722, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138924

namespace Row138925
local instance : Fact (Nat.Prime 373073) := ⟨Elkies28.K28Q035.datum307.prime⟩
noncomputable def split : SplitData 373073 where
  t0 := Elkies28.K28Q035.datum307.translatedRoot
  t1 := Elkies28.K28Q035.datum308.translatedRoot
  t2 := Elkies28.K28Q035.datum309.translatedRoot
  exponent := Elkies28.K28Q035.datum307.exponent
  root0 := Elkies28.K28Q035.datum307.root
  root1 := Elkies28.K28Q035.datum308.root
  root2 := Elkies28.K28Q035.datum309.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138925)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31724, by decide⟩ ⟨31725, by decide⟩ ⟨31726, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138925) = [(31724, 2), (31725, 2), (31726, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum307 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum308 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum309 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q035.datum307 (mem158 Elkies28.K28Q035.datum307 hm0) ⟨31724, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum308 (mem158 Elkies28.K28Q035.datum308 hm1) ⟨31725, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum309 (mem158 Elkies28.K28Q035.datum309 hm2) ⟨31726, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138925

namespace Row138926
local instance : Fact (Nat.Prime 373151) := ⟨Elkies28.K28Q035.datum311.prime⟩
noncomputable def split : SplitData 373151 where
  t0 := Elkies28.K28Q035.datum311.translatedRoot
  t1 := Elkies28.K28Q035.datum312.translatedRoot
  t2 := Elkies28.K28Q035.datum313.translatedRoot
  exponent := Elkies28.K28Q035.datum311.exponent
  root0 := Elkies28.K28Q035.datum311.root
  root1 := Elkies28.K28Q035.datum312.root
  root2 := Elkies28.K28Q035.datum313.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138926)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31728, by decide⟩ ⟨31729, by decide⟩ ⟨31730, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138926) = [(31728, 2), (31729, 2), (31730, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum311 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum312 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum313 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q035.datum311 (mem158 Elkies28.K28Q035.datum311 hm0) ⟨31728, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum312 (mem158 Elkies28.K28Q035.datum312 hm1) ⟨31729, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum313 (mem158 Elkies28.K28Q035.datum313 hm2) ⟨31730, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138926

namespace Row138927
local instance : Fact (Nat.Prime 373187) := ⟨Elkies28.K28Q035.datum317.prime⟩
noncomputable def split : SplitData 373187 where
  t0 := Elkies28.K28Q035.datum317.translatedRoot
  t1 := Elkies28.K28Q035.datum318.translatedRoot
  t2 := Elkies28.K28Q035.datum319.translatedRoot
  exponent := Elkies28.K28Q035.datum317.exponent
  root0 := Elkies28.K28Q035.datum317.root
  root1 := Elkies28.K28Q035.datum318.root
  root2 := Elkies28.K28Q035.datum319.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138927)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31734, by decide⟩ ⟨31735, by decide⟩ ⟨31736, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138927) = [(31734, 2), (31735, 2), (31736, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum317 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum318 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum319 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q035.datum317 (mem158 Elkies28.K28Q035.datum317 hm0) ⟨31734, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum318 (mem158 Elkies28.K28Q035.datum318 hm1) ⟨31735, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum319 (mem158 Elkies28.K28Q035.datum319 hm2) ⟨31736, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138927

namespace Row138928
local instance : Fact (Nat.Prime 373199) := ⟨Elkies28.K28Q035.datum320.prime⟩
noncomputable def split : SplitData 373199 where
  t0 := Elkies28.K28Q035.datum320.translatedRoot
  t1 := Elkies28.K28Q035.datum321.translatedRoot
  t2 := Elkies28.K28Q035.datum322.translatedRoot
  exponent := Elkies28.K28Q035.datum320.exponent
  root0 := Elkies28.K28Q035.datum320.root
  root1 := Elkies28.K28Q035.datum321.root
  root2 := Elkies28.K28Q035.datum322.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138928)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31737, by decide⟩ ⟨31738, by decide⟩ ⟨31739, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138928) = [(31737, 2), (31738, 2), (31739, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum320 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum321 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum322 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q035.datum320 (mem158 Elkies28.K28Q035.datum320 hm0) ⟨31737, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum321 (mem158 Elkies28.K28Q035.datum321 hm1) ⟨31738, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum322 (mem158 Elkies28.K28Q035.datum322 hm2) ⟨31739, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138928

namespace Row138929
local instance : Fact (Nat.Prime 373207) := ⟨Elkies28.K28Q035.datum323.prime⟩
noncomputable def split : SplitData 373207 where
  t0 := Elkies28.K28Q035.datum323.translatedRoot
  t1 := Elkies28.K28Q035.datum324.translatedRoot
  t2 := Elkies28.K28Q035.datum325.translatedRoot
  exponent := Elkies28.K28Q035.datum323.exponent
  root0 := Elkies28.K28Q035.datum323.root
  root1 := Elkies28.K28Q035.datum324.root
  root2 := Elkies28.K28Q035.datum325.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138929)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31740, by decide⟩ ⟨31741, by decide⟩ ⟨31742, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138929) = [(31740, 2), (31741, 2), (31742, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum323 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum324 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum325 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q035.datum323 (mem158 Elkies28.K28Q035.datum323 hm0) ⟨31740, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum324 (mem158 Elkies28.K28Q035.datum324 hm1) ⟨31741, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum325 (mem158 Elkies28.K28Q035.datum325 hm2) ⟨31742, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138929

namespace Row138930
local instance : Fact (Nat.Prime 373273) := ⟨Elkies28.K28Q035.datum329.prime⟩
noncomputable def split : SplitData 373273 where
  t0 := Elkies28.K28Q035.datum329.translatedRoot
  t1 := Elkies28.K28Q035.datum330.translatedRoot
  t2 := Elkies28.K28Q035.datum331.translatedRoot
  exponent := Elkies28.K28Q035.datum329.exponent
  root0 := Elkies28.K28Q035.datum329.root
  root1 := Elkies28.K28Q035.datum330.root
  root2 := Elkies28.K28Q035.datum331.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138930)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31746, by decide⟩ ⟨31747, by decide⟩ ⟨31748, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138930) = [(31746, 2), (31747, 2), (31748, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum329 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum330 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum331 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q035.datum329 (mem158 Elkies28.K28Q035.datum329 hm0) ⟨31746, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum330 (mem158 Elkies28.K28Q035.datum330 hm1) ⟨31747, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum331 (mem158 Elkies28.K28Q035.datum331 hm2) ⟨31748, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138930

namespace Row138931
local instance : Fact (Nat.Prime 373349) := ⟨Elkies28.K28Q035.datum335.prime⟩
noncomputable def split : SplitData 373349 where
  t0 := Elkies28.K28Q035.datum335.translatedRoot
  t1 := Elkies28.K28Q035.datum336.translatedRoot
  t2 := Elkies28.K28Q035.datum337.translatedRoot
  exponent := Elkies28.K28Q035.datum335.exponent
  root0 := Elkies28.K28Q035.datum335.root
  root1 := Elkies28.K28Q035.datum336.root
  root2 := Elkies28.K28Q035.datum337.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138931)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31752, by decide⟩ ⟨31753, by decide⟩ ⟨31754, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138931) = [(31752, 2), (31753, 2), (31754, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum335 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum336 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum337 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q035.datum335 (mem158 Elkies28.K28Q035.datum335 hm0) ⟨31752, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum336 (mem158 Elkies28.K28Q035.datum336 hm1) ⟨31753, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum337 (mem158 Elkies28.K28Q035.datum337 hm2) ⟨31754, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138931

namespace Row138932
local instance : Fact (Nat.Prime 373393) := ⟨Elkies28.K28Q035.datum340.prime⟩
noncomputable def split : SplitData 373393 where
  t0 := Elkies28.K28Q035.datum340.translatedRoot
  t1 := Elkies28.K28Q035.datum341.translatedRoot
  t2 := Elkies28.K28Q035.datum342.translatedRoot
  exponent := Elkies28.K28Q035.datum340.exponent
  root0 := Elkies28.K28Q035.datum340.root
  root1 := Elkies28.K28Q035.datum341.root
  root2 := Elkies28.K28Q035.datum342.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138932)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31757, by decide⟩ ⟨31758, by decide⟩ ⟨31759, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138932) = [(31757, 2), (31758, 2), (31759, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum340 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum341 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum342 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q035.datum340 (mem158 Elkies28.K28Q035.datum340 hm0) ⟨31757, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum341 (mem158 Elkies28.K28Q035.datum341 hm1) ⟨31758, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum342 (mem158 Elkies28.K28Q035.datum342 hm2) ⟨31759, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138932

namespace Row138933
local instance : Fact (Nat.Prime 373487) := ⟨Elkies28.K28Q035.datum347.prime⟩
noncomputable def split : SplitData 373487 where
  t0 := Elkies28.K28Q035.datum347.translatedRoot
  t1 := Elkies28.K28Q035.datum348.translatedRoot
  t2 := Elkies28.K28Q035.datum349.translatedRoot
  exponent := Elkies28.K28Q035.datum347.exponent
  root0 := Elkies28.K28Q035.datum347.root
  root1 := Elkies28.K28Q035.datum348.root
  root2 := Elkies28.K28Q035.datum349.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138933)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31764, by decide⟩ ⟨31765, by decide⟩ ⟨31766, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138933) = [(31764, 2), (31765, 2), (31766, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum347 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum348 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum349 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q035.datum347 (mem158 Elkies28.K28Q035.datum347 hm0) ⟨31764, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum348 (mem158 Elkies28.K28Q035.datum348 hm1) ⟨31765, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum349 (mem158 Elkies28.K28Q035.datum349 hm2) ⟨31766, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138933

namespace Row138934
local instance : Fact (Nat.Prime 373631) := ⟨Elkies28.K28Q035.datum358.prime⟩
noncomputable def split : SplitData 373631 where
  t0 := Elkies28.K28Q035.datum358.translatedRoot
  t1 := Elkies28.K28Q035.datum359.translatedRoot
  t2 := Elkies28.K28Q035.datum360.translatedRoot
  exponent := Elkies28.K28Q035.datum358.exponent
  root0 := Elkies28.K28Q035.datum358.root
  root1 := Elkies28.K28Q035.datum359.root
  root2 := Elkies28.K28Q035.datum360.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138934)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31775, by decide⟩ ⟨31776, by decide⟩ ⟨31777, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138934) = [(31775, 2), (31776, 2), (31777, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum358 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum359 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum360 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q035.datum358 (mem158 Elkies28.K28Q035.datum358 hm0) ⟨31775, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum359 (mem158 Elkies28.K28Q035.datum359 hm1) ⟨31776, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum360 (mem158 Elkies28.K28Q035.datum360 hm2) ⟨31777, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138934

namespace Row138935
local instance : Fact (Nat.Prime 373837) := ⟨Elkies28.K28Q035.datum369.prime⟩
noncomputable def split : SplitData 373837 where
  t0 := Elkies28.K28Q035.datum369.translatedRoot
  t1 := Elkies28.K28Q035.datum370.translatedRoot
  t2 := Elkies28.K28Q035.datum371.translatedRoot
  exponent := Elkies28.K28Q035.datum369.exponent
  root0 := Elkies28.K28Q035.datum369.root
  root1 := Elkies28.K28Q035.datum370.root
  root2 := Elkies28.K28Q035.datum371.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138935)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31786, by decide⟩ ⟨31787, by decide⟩ ⟨31788, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138935) = [(31786, 2), (31787, 2), (31788, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum369 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum370 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum371 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q035.datum369 (mem158 Elkies28.K28Q035.datum369 hm0) ⟨31786, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum370 (mem158 Elkies28.K28Q035.datum370 hm1) ⟨31787, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum371 (mem158 Elkies28.K28Q035.datum371 hm2) ⟨31788, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138935

namespace Row138936
local instance : Fact (Nat.Prime 373861) := ⟨Elkies28.K28Q035.datum373.prime⟩
noncomputable def split : SplitData 373861 where
  t0 := Elkies28.K28Q035.datum373.translatedRoot
  t1 := Elkies28.K28Q035.datum374.translatedRoot
  t2 := Elkies28.K28Q035.datum375.translatedRoot
  exponent := Elkies28.K28Q035.datum373.exponent
  root0 := Elkies28.K28Q035.datum373.root
  root1 := Elkies28.K28Q035.datum374.root
  root2 := Elkies28.K28Q035.datum375.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138936)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31790, by decide⟩ ⟨31791, by decide⟩ ⟨31792, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138936) = [(31790, 2), (31791, 2), (31792, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum373 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum374 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum375 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q035.datum373 (mem158 Elkies28.K28Q035.datum373 hm0) ⟨31790, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum374 (mem158 Elkies28.K28Q035.datum374 hm1) ⟨31791, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum375 (mem158 Elkies28.K28Q035.datum375 hm2) ⟨31792, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138936

namespace Row138937
local instance : Fact (Nat.Prime 373903) := ⟨Elkies28.K28Q035.datum376.prime⟩
noncomputable def split : SplitData 373903 where
  t0 := Elkies28.K28Q035.datum376.translatedRoot
  t1 := Elkies28.K28Q035.datum377.translatedRoot
  t2 := Elkies28.K28Q035.datum378.translatedRoot
  exponent := Elkies28.K28Q035.datum376.exponent
  root0 := Elkies28.K28Q035.datum376.root
  root1 := Elkies28.K28Q035.datum377.root
  root2 := Elkies28.K28Q035.datum378.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138937)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31793, by decide⟩ ⟨31794, by decide⟩ ⟨31795, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138937) = [(31793, 2), (31794, 2), (31795, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum376 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum377 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum378 ∈ Elkies28.K28C158.rawData := by simp [Elkies28.K28C158.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q035.datum376 (mem158 Elkies28.K28Q035.datum376 hm0) ⟨31793, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum377 (mem158 Elkies28.K28Q035.datum377 hm1) ⟨31794, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum378 (mem158 Elkies28.K28Q035.datum378 hm2) ⟨31795, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138937

namespace Row138938
local instance : Fact (Nat.Prime 374123) := ⟨Elkies28.K28Q035.datum391.prime⟩
noncomputable def split : SplitData 374123 where
  t0 := Elkies28.K28Q035.datum391.translatedRoot
  t1 := Elkies28.K28Q035.datum392.translatedRoot
  t2 := Elkies28.K28Q035.datum393.translatedRoot
  exponent := Elkies28.K28Q035.datum391.exponent
  root0 := Elkies28.K28Q035.datum391.root
  root1 := Elkies28.K28Q035.datum392.root
  root2 := Elkies28.K28Q035.datum393.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138938)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31808, by decide⟩ ⟨31809, by decide⟩ ⟨31810, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138938) = [(31808, 2), (31809, 2), (31810, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum391 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum392 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum393 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q035.datum391 (mem159 Elkies28.K28Q035.datum391 hm0) ⟨31808, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum392 (mem159 Elkies28.K28Q035.datum392 hm1) ⟨31809, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum393 (mem159 Elkies28.K28Q035.datum393 hm2) ⟨31810, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138938

namespace Row138939
local instance : Fact (Nat.Prime 374159) := ⟨Elkies28.K28Q035.datum395.prime⟩
noncomputable def split : SplitData 374159 where
  t0 := Elkies28.K28Q035.datum395.translatedRoot
  t1 := Elkies28.K28Q035.datum396.translatedRoot
  t2 := Elkies28.K28Q035.datum397.translatedRoot
  exponent := Elkies28.K28Q035.datum395.exponent
  root0 := Elkies28.K28Q035.datum395.root
  root1 := Elkies28.K28Q035.datum396.root
  root2 := Elkies28.K28Q035.datum397.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138939)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31812, by decide⟩ ⟨31813, by decide⟩ ⟨31814, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138939) = [(31812, 2), (31813, 2), (31814, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum395 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum396 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum397 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q035.datum395 (mem159 Elkies28.K28Q035.datum395 hm0) ⟨31812, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum396 (mem159 Elkies28.K28Q035.datum396 hm1) ⟨31813, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum397 (mem159 Elkies28.K28Q035.datum397 hm2) ⟨31814, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138939

namespace Row138940
local instance : Fact (Nat.Prime 374177) := ⟨Elkies28.K28Q035.datum398.prime⟩
noncomputable def split : SplitData 374177 where
  t0 := Elkies28.K28Q035.datum398.translatedRoot
  t1 := Elkies28.K28Q035.datum399.translatedRoot
  t2 := Elkies28.K28Q036.datum000.translatedRoot
  exponent := Elkies28.K28Q035.datum398.exponent
  root0 := Elkies28.K28Q035.datum398.root
  root1 := Elkies28.K28Q035.datum399.root
  root2 := Elkies28.K28Q036.datum000.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138940)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31815, by decide⟩ ⟨31816, by decide⟩ ⟨31817, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138940) = [(31815, 2), (31816, 2), (31817, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum398 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum399 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum000 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q035.datum398 (mem159 Elkies28.K28Q035.datum398 hm0) ⟨31815, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q035.datum399 (mem159 Elkies28.K28Q035.datum399 hm1) ⟨31816, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum000 (mem159 Elkies28.K28Q036.datum000 hm2) ⟨31817, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138940

namespace Row138941
local instance : Fact (Nat.Prime 374389) := ⟨Elkies28.K28Q036.datum007.prime⟩
noncomputable def split : SplitData 374389 where
  t0 := Elkies28.K28Q036.datum007.translatedRoot
  t1 := Elkies28.K28Q036.datum008.translatedRoot
  t2 := Elkies28.K28Q036.datum009.translatedRoot
  exponent := Elkies28.K28Q036.datum007.exponent
  root0 := Elkies28.K28Q036.datum007.root
  root1 := Elkies28.K28Q036.datum008.root
  root2 := Elkies28.K28Q036.datum009.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138941)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31824, by decide⟩ ⟨31825, by decide⟩ ⟨31826, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138941) = [(31824, 2), (31825, 2), (31826, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum007 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum008 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum009 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q036.datum007 (mem159 Elkies28.K28Q036.datum007 hm0) ⟨31824, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum008 (mem159 Elkies28.K28Q036.datum008 hm1) ⟨31825, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum009 (mem159 Elkies28.K28Q036.datum009 hm2) ⟨31826, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138941

namespace Row138942
local instance : Fact (Nat.Prime 374447) := ⟨Elkies28.K28Q036.datum011.prime⟩
noncomputable def split : SplitData 374447 where
  t0 := Elkies28.K28Q036.datum011.translatedRoot
  t1 := Elkies28.K28Q036.datum012.translatedRoot
  t2 := Elkies28.K28Q036.datum013.translatedRoot
  exponent := Elkies28.K28Q036.datum011.exponent
  root0 := Elkies28.K28Q036.datum011.root
  root1 := Elkies28.K28Q036.datum012.root
  root2 := Elkies28.K28Q036.datum013.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138942)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31828, by decide⟩ ⟨31829, by decide⟩ ⟨31830, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138942) = [(31828, 2), (31829, 2), (31830, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum011 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum012 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum013 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q036.datum011 (mem159 Elkies28.K28Q036.datum011 hm0) ⟨31828, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum012 (mem159 Elkies28.K28Q036.datum012 hm1) ⟨31829, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum013 (mem159 Elkies28.K28Q036.datum013 hm2) ⟨31830, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138942

namespace Row138943
local instance : Fact (Nat.Prime 374639) := ⟨Elkies28.K28Q036.datum021.prime⟩
noncomputable def split : SplitData 374639 where
  t0 := Elkies28.K28Q036.datum021.translatedRoot
  t1 := Elkies28.K28Q036.datum022.translatedRoot
  t2 := Elkies28.K28Q036.datum023.translatedRoot
  exponent := Elkies28.K28Q036.datum021.exponent
  root0 := Elkies28.K28Q036.datum021.root
  root1 := Elkies28.K28Q036.datum022.root
  root2 := Elkies28.K28Q036.datum023.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138943)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31838, by decide⟩ ⟨31839, by decide⟩ ⟨31840, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138943) = [(31838, 2), (31839, 2), (31840, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum021 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum022 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum023 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q036.datum021 (mem159 Elkies28.K28Q036.datum021 hm0) ⟨31838, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum022 (mem159 Elkies28.K28Q036.datum022 hm1) ⟨31839, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum023 (mem159 Elkies28.K28Q036.datum023 hm2) ⟨31840, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138943

namespace Row138944
local instance : Fact (Nat.Prime 374771) := ⟨Elkies28.K28Q036.datum032.prime⟩
noncomputable def split : SplitData 374771 where
  t0 := Elkies28.K28Q036.datum032.translatedRoot
  t1 := Elkies28.K28Q036.datum033.translatedRoot
  t2 := Elkies28.K28Q036.datum034.translatedRoot
  exponent := Elkies28.K28Q036.datum032.exponent
  root0 := Elkies28.K28Q036.datum032.root
  root1 := Elkies28.K28Q036.datum033.root
  root2 := Elkies28.K28Q036.datum034.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138944)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31849, by decide⟩ ⟨31850, by decide⟩ ⟨31851, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138944) = [(31849, 2), (31850, 2), (31851, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum032 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum033 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum034 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q036.datum032 (mem159 Elkies28.K28Q036.datum032 hm0) ⟨31849, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum033 (mem159 Elkies28.K28Q036.datum033 hm1) ⟨31850, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum034 (mem159 Elkies28.K28Q036.datum034 hm2) ⟨31851, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138944

namespace Row138945
local instance : Fact (Nat.Prime 374819) := ⟨Elkies28.K28Q036.datum039.prime⟩
noncomputable def split : SplitData 374819 where
  t0 := Elkies28.K28Q036.datum039.translatedRoot
  t1 := Elkies28.K28Q036.datum040.translatedRoot
  t2 := Elkies28.K28Q036.datum041.translatedRoot
  exponent := Elkies28.K28Q036.datum039.exponent
  root0 := Elkies28.K28Q036.datum039.root
  root1 := Elkies28.K28Q036.datum040.root
  root2 := Elkies28.K28Q036.datum041.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138945)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31856, by decide⟩ ⟨31857, by decide⟩ ⟨31858, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138945) = [(31856, 2), (31857, 2), (31858, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum039 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum040 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum041 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q036.datum039 (mem159 Elkies28.K28Q036.datum039 hm0) ⟨31856, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum040 (mem159 Elkies28.K28Q036.datum040 hm1) ⟨31857, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum041 (mem159 Elkies28.K28Q036.datum041 hm2) ⟨31858, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138945

namespace Row138946
local instance : Fact (Nat.Prime 374953) := ⟨Elkies28.K28Q036.datum050.prime⟩
noncomputable def split : SplitData 374953 where
  t0 := Elkies28.K28Q036.datum050.translatedRoot
  t1 := Elkies28.K28Q036.datum051.translatedRoot
  t2 := Elkies28.K28Q036.datum052.translatedRoot
  exponent := Elkies28.K28Q036.datum050.exponent
  root0 := Elkies28.K28Q036.datum050.root
  root1 := Elkies28.K28Q036.datum051.root
  root2 := Elkies28.K28Q036.datum052.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138946)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31867, by decide⟩ ⟨31868, by decide⟩ ⟨31869, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138946) = [(31867, 2), (31868, 2), (31869, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum050 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum051 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum052 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q036.datum050 (mem159 Elkies28.K28Q036.datum050 hm0) ⟨31867, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum051 (mem159 Elkies28.K28Q036.datum051 hm1) ⟨31868, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum052 (mem159 Elkies28.K28Q036.datum052 hm2) ⟨31869, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138946

namespace Row138947
local instance : Fact (Nat.Prime 375029) := ⟨Elkies28.K28Q036.datum057.prime⟩
noncomputable def split : SplitData 375029 where
  t0 := Elkies28.K28Q036.datum057.translatedRoot
  t1 := Elkies28.K28Q036.datum058.translatedRoot
  t2 := Elkies28.K28Q036.datum059.translatedRoot
  exponent := Elkies28.K28Q036.datum057.exponent
  root0 := Elkies28.K28Q036.datum057.root
  root1 := Elkies28.K28Q036.datum058.root
  root2 := Elkies28.K28Q036.datum059.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138947)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31874, by decide⟩ ⟨31875, by decide⟩ ⟨31876, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138947) = [(31874, 2), (31875, 2), (31876, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum057 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum058 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum059 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q036.datum057 (mem159 Elkies28.K28Q036.datum057 hm0) ⟨31874, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum058 (mem159 Elkies28.K28Q036.datum058 hm1) ⟨31875, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum059 (mem159 Elkies28.K28Q036.datum059 hm2) ⟨31876, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138947

def part000 : List (Fin 149155) := [rowFin 138848, rowFin 138849, rowFin 138850, rowFin 138851, rowFin 138852, rowFin 138853, rowFin 138854, rowFin 138855, rowFin 138856, rowFin 138857]

def part001 : List (Fin 149155) := [rowFin 138858, rowFin 138859, rowFin 138860, rowFin 138861, rowFin 138862, rowFin 138863, rowFin 138864, rowFin 138865, rowFin 138866, rowFin 138867]

def part002 : List (Fin 149155) := [rowFin 138868, rowFin 138869, rowFin 138870, rowFin 138871, rowFin 138872, rowFin 138873, rowFin 138874, rowFin 138875, rowFin 138876, rowFin 138877]

def part003 : List (Fin 149155) := [rowFin 138878, rowFin 138879, rowFin 138880, rowFin 138881, rowFin 138882, rowFin 138883, rowFin 138884, rowFin 138885, rowFin 138886, rowFin 138887]

def part004 : List (Fin 149155) := [rowFin 138888, rowFin 138889, rowFin 138890, rowFin 138891, rowFin 138892, rowFin 138893, rowFin 138894, rowFin 138895, rowFin 138896, rowFin 138897]

def part005 : List (Fin 149155) := [rowFin 138898, rowFin 138899, rowFin 138900, rowFin 138901, rowFin 138902, rowFin 138903, rowFin 138904, rowFin 138905, rowFin 138906, rowFin 138907]

def part006 : List (Fin 149155) := [rowFin 138908, rowFin 138909, rowFin 138910, rowFin 138911, rowFin 138912, rowFin 138913, rowFin 138914, rowFin 138915, rowFin 138916, rowFin 138917]

def part007 : List (Fin 149155) := [rowFin 138918, rowFin 138919, rowFin 138920, rowFin 138921, rowFin 138922, rowFin 138923, rowFin 138924, rowFin 138925, rowFin 138926, rowFin 138927]

def part008 : List (Fin 149155) := [rowFin 138928, rowFin 138929, rowFin 138930, rowFin 138931, rowFin 138932, rowFin 138933, rowFin 138934, rowFin 138935, rowFin 138936, rowFin 138937]

def part009 : List (Fin 149155) := [rowFin 138938, rowFin 138939, rowFin 138940, rowFin 138941, rowFin 138942, rowFin 138943, rowFin 138944, rowFin 138945, rowFin 138946, rowFin 138947]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138848.done (And.intro Row138849.done (And.intro Row138850.done (And.intro Row138851.done (And.intro Row138852.done (And.intro Row138853.done (And.intro Row138854.done (And.intro Row138855.done (And.intro Row138856.done (Row138857.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138858.done (And.intro Row138859.done (And.intro Row138860.done (And.intro Row138861.done (And.intro Row138862.done (And.intro Row138863.done (And.intro Row138864.done (And.intro Row138865.done (And.intro Row138866.done (Row138867.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138868.done (And.intro Row138869.done (And.intro Row138870.done (And.intro Row138871.done (And.intro Row138872.done (And.intro Row138873.done (And.intro Row138874.done (And.intro Row138875.done (And.intro Row138876.done (Row138877.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138878.done (And.intro Row138879.done (And.intro Row138880.done (And.intro Row138881.done (And.intro Row138882.done (And.intro Row138883.done (And.intro Row138884.done (And.intro Row138885.done (And.intro Row138886.done (Row138887.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138888.done (And.intro Row138889.done (And.intro Row138890.done (And.intro Row138891.done (And.intro Row138892.done (And.intro Row138893.done (And.intro Row138894.done (And.intro Row138895.done (And.intro Row138896.done (Row138897.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138898.done (And.intro Row138899.done (And.intro Row138900.done (And.intro Row138901.done (And.intro Row138902.done (And.intro Row138903.done (And.intro Row138904.done (And.intro Row138905.done (And.intro Row138906.done (Row138907.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138908.done (And.intro Row138909.done (And.intro Row138910.done (And.intro Row138911.done (And.intro Row138912.done (And.intro Row138913.done (And.intro Row138914.done (And.intro Row138915.done (And.intro Row138916.done (Row138917.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138918.done (And.intro Row138919.done (And.intro Row138920.done (And.intro Row138921.done (And.intro Row138922.done (And.intro Row138923.done (And.intro Row138924.done (And.intro Row138925.done (And.intro Row138926.done (Row138927.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138928.done (And.intro Row138929.done (And.intro Row138930.done (And.intro Row138931.done (And.intro Row138932.done (And.intro Row138933.done (And.intro Row138934.done (And.intro Row138935.done (And.intro Row138936.done (Row138937.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138938.done (And.intro Row138939.done (And.intro Row138940.done (And.intro Row138941.done (And.intro Row138942.done (And.intro Row138943.done (And.intro Row138944.done (And.intro Row138945.done (And.intro Row138946.done (Row138947.done)))))))))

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
end Elkies28.ScalarShards.G053
