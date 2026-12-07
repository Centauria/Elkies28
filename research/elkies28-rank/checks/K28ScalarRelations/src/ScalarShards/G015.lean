import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28R041
import roots.K28R042
import roots.K28R043
import roots.K28R044

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G015
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem041 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C041.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N005.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))))

private lemma mem042 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C042.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N005.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))

private lemma mem043 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C043.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N005.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))

private lemma mem044 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C044.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N005.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))

namespace Row135048
local instance : Fact (Nat.Prime 85049) := ⟨Elkies28.K28R041.datum096.prime⟩
noncomputable def split : SplitData 85049 where
  t0 := Elkies28.K28R041.datum096.translatedRoot
  t1 := Elkies28.K28R041.datum097.translatedRoot
  t2 := Elkies28.K28R041.datum098.translatedRoot
  exponent := Elkies28.K28R041.datum096.exponent
  root0 := Elkies28.K28R041.datum096.root
  root1 := Elkies28.K28R041.datum097.root
  root2 := Elkies28.K28R041.datum098.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135048)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8313, by decide⟩ ⟨8314, by decide⟩ ⟨8315, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135048) = [(8313, 2), (8314, 2), (8315, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum096 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum097 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum098 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R041.datum096 (mem041 Elkies28.K28R041.datum096 hm0) ⟨8313, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R041.datum097 (mem041 Elkies28.K28R041.datum097 hm1) ⟨8314, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R041.datum098 (mem041 Elkies28.K28R041.datum098 hm2) ⟨8315, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135048

namespace Row135049
local instance : Fact (Nat.Prime 85103) := ⟨Elkies28.K28R041.datum103.prime⟩
noncomputable def split : SplitData 85103 where
  t0 := Elkies28.K28R041.datum103.translatedRoot
  t1 := Elkies28.K28R041.datum104.translatedRoot
  t2 := Elkies28.K28R041.datum105.translatedRoot
  exponent := Elkies28.K28R041.datum103.exponent
  root0 := Elkies28.K28R041.datum103.root
  root1 := Elkies28.K28R041.datum104.root
  root2 := Elkies28.K28R041.datum105.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135049)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8320, by decide⟩ ⟨8321, by decide⟩ ⟨8322, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135049) = [(8320, 2), (8321, 2), (8322, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum103 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum104 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum105 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R041.datum103 (mem041 Elkies28.K28R041.datum103 hm0) ⟨8320, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R041.datum104 (mem041 Elkies28.K28R041.datum104 hm1) ⟨8321, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R041.datum105 (mem041 Elkies28.K28R041.datum105 hm2) ⟨8322, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135049

namespace Row135050
local instance : Fact (Nat.Prime 85109) := ⟨Elkies28.K28R041.datum106.prime⟩
noncomputable def split : SplitData 85109 where
  t0 := Elkies28.K28R041.datum106.translatedRoot
  t1 := Elkies28.K28R041.datum107.translatedRoot
  t2 := Elkies28.K28R041.datum108.translatedRoot
  exponent := Elkies28.K28R041.datum106.exponent
  root0 := Elkies28.K28R041.datum106.root
  root1 := Elkies28.K28R041.datum107.root
  root2 := Elkies28.K28R041.datum108.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135050)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8323, by decide⟩ ⟨8324, by decide⟩ ⟨8325, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135050) = [(8323, 2), (8324, 2), (8325, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum106 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum107 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum108 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R041.datum106 (mem041 Elkies28.K28R041.datum106 hm0) ⟨8323, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R041.datum107 (mem041 Elkies28.K28R041.datum107 hm1) ⟨8324, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R041.datum108 (mem041 Elkies28.K28R041.datum108 hm2) ⟨8325, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135050

namespace Row135051
local instance : Fact (Nat.Prime 85133) := ⟨Elkies28.K28R041.datum109.prime⟩
noncomputable def split : SplitData 85133 where
  t0 := Elkies28.K28R041.datum109.translatedRoot
  t1 := Elkies28.K28R041.datum110.translatedRoot
  t2 := Elkies28.K28R041.datum111.translatedRoot
  exponent := Elkies28.K28R041.datum109.exponent
  root0 := Elkies28.K28R041.datum109.root
  root1 := Elkies28.K28R041.datum110.root
  root2 := Elkies28.K28R041.datum111.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135051)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8326, by decide⟩ ⟨8327, by decide⟩ ⟨8328, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135051) = [(8326, 2), (8327, 2), (8328, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum109 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum110 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum111 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R041.datum109 (mem041 Elkies28.K28R041.datum109 hm0) ⟨8326, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R041.datum110 (mem041 Elkies28.K28R041.datum110 hm1) ⟨8327, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R041.datum111 (mem041 Elkies28.K28R041.datum111 hm2) ⟨8328, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135051

namespace Row135052
local instance : Fact (Nat.Prime 85213) := ⟨Elkies28.K28R041.datum116.prime⟩
noncomputable def split : SplitData 85213 where
  t0 := Elkies28.K28R041.datum116.translatedRoot
  t1 := Elkies28.K28R041.datum117.translatedRoot
  t2 := Elkies28.K28R041.datum118.translatedRoot
  exponent := Elkies28.K28R041.datum116.exponent
  root0 := Elkies28.K28R041.datum116.root
  root1 := Elkies28.K28R041.datum117.root
  root2 := Elkies28.K28R041.datum118.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135052)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8333, by decide⟩ ⟨8334, by decide⟩ ⟨8335, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135052) = [(8333, 2), (8334, 2), (8335, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum116 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum117 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum118 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R041.datum116 (mem041 Elkies28.K28R041.datum116 hm0) ⟨8333, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R041.datum117 (mem041 Elkies28.K28R041.datum117 hm1) ⟨8334, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R041.datum118 (mem041 Elkies28.K28R041.datum118 hm2) ⟨8335, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135052

namespace Row135053
local instance : Fact (Nat.Prime 85303) := ⟨Elkies28.K28R041.datum121.prime⟩
noncomputable def split : SplitData 85303 where
  t0 := Elkies28.K28R041.datum121.translatedRoot
  t1 := Elkies28.K28R041.datum122.translatedRoot
  t2 := Elkies28.K28R041.datum123.translatedRoot
  exponent := Elkies28.K28R041.datum121.exponent
  root0 := Elkies28.K28R041.datum121.root
  root1 := Elkies28.K28R041.datum122.root
  root2 := Elkies28.K28R041.datum123.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135053)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8338, by decide⟩ ⟨8339, by decide⟩ ⟨8340, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135053) = [(8338, 2), (8339, 2), (8340, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum121 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum122 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum123 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R041.datum121 (mem041 Elkies28.K28R041.datum121 hm0) ⟨8338, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R041.datum122 (mem041 Elkies28.K28R041.datum122 hm1) ⟨8339, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R041.datum123 (mem041 Elkies28.K28R041.datum123 hm2) ⟨8340, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135053

namespace Row135054
local instance : Fact (Nat.Prime 85429) := ⟨Elkies28.K28R041.datum131.prime⟩
noncomputable def split : SplitData 85429 where
  t0 := Elkies28.K28R041.datum131.translatedRoot
  t1 := Elkies28.K28R041.datum132.translatedRoot
  t2 := Elkies28.K28R041.datum133.translatedRoot
  exponent := Elkies28.K28R041.datum131.exponent
  root0 := Elkies28.K28R041.datum131.root
  root1 := Elkies28.K28R041.datum132.root
  root2 := Elkies28.K28R041.datum133.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135054)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8348, by decide⟩ ⟨8349, by decide⟩ ⟨8350, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135054) = [(8348, 2), (8349, 2), (8350, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum131 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum132 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum133 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R041.datum131 (mem041 Elkies28.K28R041.datum131 hm0) ⟨8348, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R041.datum132 (mem041 Elkies28.K28R041.datum132 hm1) ⟨8349, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R041.datum133 (mem041 Elkies28.K28R041.datum133 hm2) ⟨8350, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135054

namespace Row135055
local instance : Fact (Nat.Prime 85439) := ⟨Elkies28.K28R041.datum134.prime⟩
noncomputable def split : SplitData 85439 where
  t0 := Elkies28.K28R041.datum134.translatedRoot
  t1 := Elkies28.K28R041.datum135.translatedRoot
  t2 := Elkies28.K28R041.datum136.translatedRoot
  exponent := Elkies28.K28R041.datum134.exponent
  root0 := Elkies28.K28R041.datum134.root
  root1 := Elkies28.K28R041.datum135.root
  root2 := Elkies28.K28R041.datum136.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135055)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8351, by decide⟩ ⟨8352, by decide⟩ ⟨8353, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135055) = [(8351, 2), (8352, 2), (8353, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum134 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum135 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum136 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R041.datum134 (mem041 Elkies28.K28R041.datum134 hm0) ⟨8351, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R041.datum135 (mem041 Elkies28.K28R041.datum135 hm1) ⟨8352, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R041.datum136 (mem041 Elkies28.K28R041.datum136 hm2) ⟨8353, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135055

namespace Row135056
local instance : Fact (Nat.Prime 85517) := ⟨Elkies28.K28R041.datum139.prime⟩
noncomputable def split : SplitData 85517 where
  t0 := Elkies28.K28R041.datum139.translatedRoot
  t1 := Elkies28.K28R041.datum140.translatedRoot
  t2 := Elkies28.K28R041.datum141.translatedRoot
  exponent := Elkies28.K28R041.datum139.exponent
  root0 := Elkies28.K28R041.datum139.root
  root1 := Elkies28.K28R041.datum140.root
  root2 := Elkies28.K28R041.datum141.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135056)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8356, by decide⟩ ⟨8357, by decide⟩ ⟨8358, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135056) = [(8356, 2), (8357, 2), (8358, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum139 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum140 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum141 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R041.datum139 (mem041 Elkies28.K28R041.datum139 hm0) ⟨8356, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R041.datum140 (mem041 Elkies28.K28R041.datum140 hm1) ⟨8357, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R041.datum141 (mem041 Elkies28.K28R041.datum141 hm2) ⟨8358, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135056

namespace Row135057
local instance : Fact (Nat.Prime 85523) := ⟨Elkies28.K28R041.datum142.prime⟩
noncomputable def split : SplitData 85523 where
  t0 := Elkies28.K28R041.datum142.translatedRoot
  t1 := Elkies28.K28R041.datum143.translatedRoot
  t2 := Elkies28.K28R041.datum144.translatedRoot
  exponent := Elkies28.K28R041.datum142.exponent
  root0 := Elkies28.K28R041.datum142.root
  root1 := Elkies28.K28R041.datum143.root
  root2 := Elkies28.K28R041.datum144.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135057)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8359, by decide⟩ ⟨8360, by decide⟩ ⟨8361, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135057) = [(8359, 2), (8360, 2), (8361, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum142 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum143 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum144 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R041.datum142 (mem041 Elkies28.K28R041.datum142 hm0) ⟨8359, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R041.datum143 (mem041 Elkies28.K28R041.datum143 hm1) ⟨8360, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R041.datum144 (mem041 Elkies28.K28R041.datum144 hm2) ⟨8361, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135057

namespace Row135058
local instance : Fact (Nat.Prime 85531) := ⟨Elkies28.K28R041.datum145.prime⟩
noncomputable def split : SplitData 85531 where
  t0 := Elkies28.K28R041.datum145.translatedRoot
  t1 := Elkies28.K28R041.datum146.translatedRoot
  t2 := Elkies28.K28R041.datum147.translatedRoot
  exponent := Elkies28.K28R041.datum145.exponent
  root0 := Elkies28.K28R041.datum145.root
  root1 := Elkies28.K28R041.datum146.root
  root2 := Elkies28.K28R041.datum147.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135058)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8362, by decide⟩ ⟨8363, by decide⟩ ⟨8364, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135058) = [(8362, 2), (8363, 2), (8364, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum145 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum146 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum147 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R041.datum145 (mem041 Elkies28.K28R041.datum145 hm0) ⟨8362, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R041.datum146 (mem041 Elkies28.K28R041.datum146 hm1) ⟨8363, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R041.datum147 (mem041 Elkies28.K28R041.datum147 hm2) ⟨8364, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135058

namespace Row135059
local instance : Fact (Nat.Prime 85577) := ⟨Elkies28.K28R041.datum148.prime⟩
noncomputable def split : SplitData 85577 where
  t0 := Elkies28.K28R041.datum148.translatedRoot
  t1 := Elkies28.K28R041.datum149.translatedRoot
  t2 := Elkies28.K28R041.datum150.translatedRoot
  exponent := Elkies28.K28R041.datum148.exponent
  root0 := Elkies28.K28R041.datum148.root
  root1 := Elkies28.K28R041.datum149.root
  root2 := Elkies28.K28R041.datum150.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135059)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8365, by decide⟩ ⟨8366, by decide⟩ ⟨8367, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135059) = [(8365, 2), (8366, 2), (8367, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum148 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum149 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum150 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R041.datum148 (mem041 Elkies28.K28R041.datum148 hm0) ⟨8365, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R041.datum149 (mem041 Elkies28.K28R041.datum149 hm1) ⟨8366, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R041.datum150 (mem041 Elkies28.K28R041.datum150 hm2) ⟨8367, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135059

namespace Row135060
local instance : Fact (Nat.Prime 85621) := ⟨Elkies28.K28R041.datum151.prime⟩
noncomputable def split : SplitData 85621 where
  t0 := Elkies28.K28R041.datum151.translatedRoot
  t1 := Elkies28.K28R041.datum152.translatedRoot
  t2 := Elkies28.K28R041.datum153.translatedRoot
  exponent := Elkies28.K28R041.datum151.exponent
  root0 := Elkies28.K28R041.datum151.root
  root1 := Elkies28.K28R041.datum152.root
  root2 := Elkies28.K28R041.datum153.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135060)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8368, by decide⟩ ⟨8369, by decide⟩ ⟨8370, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135060) = [(8368, 2), (8369, 2), (8370, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum151 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum152 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum153 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R041.datum151 (mem041 Elkies28.K28R041.datum151 hm0) ⟨8368, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R041.datum152 (mem041 Elkies28.K28R041.datum152 hm1) ⟨8369, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R041.datum153 (mem041 Elkies28.K28R041.datum153 hm2) ⟨8370, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135060

namespace Row135061
local instance : Fact (Nat.Prime 85703) := ⟨Elkies28.K28R041.datum156.prime⟩
noncomputable def split : SplitData 85703 where
  t0 := Elkies28.K28R041.datum156.translatedRoot
  t1 := Elkies28.K28R041.datum157.translatedRoot
  t2 := Elkies28.K28R041.datum158.translatedRoot
  exponent := Elkies28.K28R041.datum156.exponent
  root0 := Elkies28.K28R041.datum156.root
  root1 := Elkies28.K28R041.datum157.root
  root2 := Elkies28.K28R041.datum158.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135061)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8373, by decide⟩ ⟨8374, by decide⟩ ⟨8375, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135061) = [(8373, 2), (8374, 2), (8375, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum156 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum157 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum158 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R041.datum156 (mem041 Elkies28.K28R041.datum156 hm0) ⟨8373, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R041.datum157 (mem041 Elkies28.K28R041.datum157 hm1) ⟨8374, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R041.datum158 (mem041 Elkies28.K28R041.datum158 hm2) ⟨8375, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135061

namespace Row135062
local instance : Fact (Nat.Prime 85733) := ⟨Elkies28.K28R041.datum159.prime⟩
noncomputable def split : SplitData 85733 where
  t0 := Elkies28.K28R041.datum159.translatedRoot
  t1 := Elkies28.K28R041.datum160.translatedRoot
  t2 := Elkies28.K28R041.datum161.translatedRoot
  exponent := Elkies28.K28R041.datum159.exponent
  root0 := Elkies28.K28R041.datum159.root
  root1 := Elkies28.K28R041.datum160.root
  root2 := Elkies28.K28R041.datum161.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135062)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8376, by decide⟩ ⟨8377, by decide⟩ ⟨8378, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135062) = [(8376, 2), (8377, 2), (8378, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum159 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum160 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum161 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R041.datum159 (mem041 Elkies28.K28R041.datum159 hm0) ⟨8376, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R041.datum160 (mem041 Elkies28.K28R041.datum160 hm1) ⟨8377, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R041.datum161 (mem041 Elkies28.K28R041.datum161 hm2) ⟨8378, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135062

namespace Row135063
local instance : Fact (Nat.Prime 85793) := ⟨Elkies28.K28R041.datum164.prime⟩
noncomputable def split : SplitData 85793 where
  t0 := Elkies28.K28R041.datum164.translatedRoot
  t1 := Elkies28.K28R041.datum165.translatedRoot
  t2 := Elkies28.K28R041.datum166.translatedRoot
  exponent := Elkies28.K28R041.datum164.exponent
  root0 := Elkies28.K28R041.datum164.root
  root1 := Elkies28.K28R041.datum165.root
  root2 := Elkies28.K28R041.datum166.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135063)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8381, by decide⟩ ⟨8382, by decide⟩ ⟨8383, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135063) = [(8381, 2), (8382, 2), (8383, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum164 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum165 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum166 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R041.datum164 (mem041 Elkies28.K28R041.datum164 hm0) ⟨8381, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R041.datum165 (mem041 Elkies28.K28R041.datum165 hm1) ⟨8382, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R041.datum166 (mem041 Elkies28.K28R041.datum166 hm2) ⟨8383, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135063

namespace Row135064
local instance : Fact (Nat.Prime 85817) := ⟨Elkies28.K28R041.datum167.prime⟩
noncomputable def split : SplitData 85817 where
  t0 := Elkies28.K28R041.datum167.translatedRoot
  t1 := Elkies28.K28R041.datum168.translatedRoot
  t2 := Elkies28.K28R041.datum169.translatedRoot
  exponent := Elkies28.K28R041.datum167.exponent
  root0 := Elkies28.K28R041.datum167.root
  root1 := Elkies28.K28R041.datum168.root
  root2 := Elkies28.K28R041.datum169.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135064)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8384, by decide⟩ ⟨8385, by decide⟩ ⟨8386, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135064) = [(8384, 2), (8385, 2), (8386, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum167 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum168 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum169 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R041.datum167 (mem041 Elkies28.K28R041.datum167 hm0) ⟨8384, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R041.datum168 (mem041 Elkies28.K28R041.datum168 hm1) ⟨8385, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R041.datum169 (mem041 Elkies28.K28R041.datum169 hm2) ⟨8386, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135064

namespace Row135065
local instance : Fact (Nat.Prime 85843) := ⟨Elkies28.K28R041.datum173.prime⟩
noncomputable def split : SplitData 85843 where
  t0 := Elkies28.K28R041.datum173.translatedRoot
  t1 := Elkies28.K28R041.datum174.translatedRoot
  t2 := Elkies28.K28R041.datum175.translatedRoot
  exponent := Elkies28.K28R041.datum173.exponent
  root0 := Elkies28.K28R041.datum173.root
  root1 := Elkies28.K28R041.datum174.root
  root2 := Elkies28.K28R041.datum175.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135065)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8390, by decide⟩ ⟨8391, by decide⟩ ⟨8392, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135065) = [(8390, 2), (8391, 2), (8392, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum173 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum174 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum175 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R041.datum173 (mem041 Elkies28.K28R041.datum173 hm0) ⟨8390, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R041.datum174 (mem041 Elkies28.K28R041.datum174 hm1) ⟨8391, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R041.datum175 (mem041 Elkies28.K28R041.datum175 hm2) ⟨8392, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135065

namespace Row135066
local instance : Fact (Nat.Prime 85909) := ⟨Elkies28.K28R041.datum180.prime⟩
noncomputable def split : SplitData 85909 where
  t0 := Elkies28.K28R041.datum180.translatedRoot
  t1 := Elkies28.K28R041.datum181.translatedRoot
  t2 := Elkies28.K28R041.datum182.translatedRoot
  exponent := Elkies28.K28R041.datum180.exponent
  root0 := Elkies28.K28R041.datum180.root
  root1 := Elkies28.K28R041.datum181.root
  root2 := Elkies28.K28R041.datum182.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135066)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8397, by decide⟩ ⟨8398, by decide⟩ ⟨8399, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135066) = [(8397, 2), (8398, 2), (8399, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum180 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum181 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum182 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R041.datum180 (mem041 Elkies28.K28R041.datum180 hm0) ⟨8397, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R041.datum181 (mem041 Elkies28.K28R041.datum181 hm1) ⟨8398, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R041.datum182 (mem041 Elkies28.K28R041.datum182 hm2) ⟨8399, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135066

namespace Row135067
local instance : Fact (Nat.Prime 85991) := ⟨Elkies28.K28R041.datum184.prime⟩
noncomputable def split : SplitData 85991 where
  t0 := Elkies28.K28R041.datum184.translatedRoot
  t1 := Elkies28.K28R041.datum185.translatedRoot
  t2 := Elkies28.K28R041.datum186.translatedRoot
  exponent := Elkies28.K28R041.datum184.exponent
  root0 := Elkies28.K28R041.datum184.root
  root1 := Elkies28.K28R041.datum185.root
  root2 := Elkies28.K28R041.datum186.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135067)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8401, by decide⟩ ⟨8402, by decide⟩ ⟨8403, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135067) = [(8401, 2), (8402, 2), (8403, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum184 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum185 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum186 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R041.datum184 (mem042 Elkies28.K28R041.datum184 hm0) ⟨8401, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R041.datum185 (mem042 Elkies28.K28R041.datum185 hm1) ⟨8402, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R041.datum186 (mem042 Elkies28.K28R041.datum186 hm2) ⟨8403, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135067

namespace Row135068
local instance : Fact (Nat.Prime 86011) := ⟨Elkies28.K28R041.datum187.prime⟩
noncomputable def split : SplitData 86011 where
  t0 := Elkies28.K28R041.datum187.translatedRoot
  t1 := Elkies28.K28R041.datum188.translatedRoot
  t2 := Elkies28.K28R041.datum189.translatedRoot
  exponent := Elkies28.K28R041.datum187.exponent
  root0 := Elkies28.K28R041.datum187.root
  root1 := Elkies28.K28R041.datum188.root
  root2 := Elkies28.K28R041.datum189.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135068)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8404, by decide⟩ ⟨8405, by decide⟩ ⟨8406, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135068) = [(8404, 2), (8405, 2), (8406, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum187 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum188 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum189 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R041.datum187 (mem042 Elkies28.K28R041.datum187 hm0) ⟨8404, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R041.datum188 (mem042 Elkies28.K28R041.datum188 hm1) ⟨8405, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R041.datum189 (mem042 Elkies28.K28R041.datum189 hm2) ⟨8406, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135068

namespace Row135069
local instance : Fact (Nat.Prime 86131) := ⟨Elkies28.K28R041.datum196.prime⟩
noncomputable def split : SplitData 86131 where
  t0 := Elkies28.K28R041.datum196.translatedRoot
  t1 := Elkies28.K28R041.datum197.translatedRoot
  t2 := Elkies28.K28R041.datum198.translatedRoot
  exponent := Elkies28.K28R041.datum196.exponent
  root0 := Elkies28.K28R041.datum196.root
  root1 := Elkies28.K28R041.datum197.root
  root2 := Elkies28.K28R041.datum198.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135069)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8413, by decide⟩ ⟨8414, by decide⟩ ⟨8415, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135069) = [(8413, 2), (8414, 2), (8415, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum196 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum197 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum198 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R041.datum196 (mem042 Elkies28.K28R041.datum196 hm0) ⟨8413, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R041.datum197 (mem042 Elkies28.K28R041.datum197 hm1) ⟨8414, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R041.datum198 (mem042 Elkies28.K28R041.datum198 hm2) ⟨8415, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135069

namespace Row135070
local instance : Fact (Nat.Prime 86179) := ⟨Elkies28.K28R042.datum000.prime⟩
noncomputable def split : SplitData 86179 where
  t0 := Elkies28.K28R042.datum000.translatedRoot
  t1 := Elkies28.K28R042.datum001.translatedRoot
  t2 := Elkies28.K28R042.datum002.translatedRoot
  exponent := Elkies28.K28R042.datum000.exponent
  root0 := Elkies28.K28R042.datum000.root
  root1 := Elkies28.K28R042.datum001.root
  root2 := Elkies28.K28R042.datum002.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135070)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8417, by decide⟩ ⟨8418, by decide⟩ ⟨8419, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135070) = [(8417, 2), (8418, 2), (8419, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum000 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum001 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum002 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R042.datum000 (mem042 Elkies28.K28R042.datum000 hm0) ⟨8417, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R042.datum001 (mem042 Elkies28.K28R042.datum001 hm1) ⟨8418, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R042.datum002 (mem042 Elkies28.K28R042.datum002 hm2) ⟨8419, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135070

namespace Row135071
local instance : Fact (Nat.Prime 86269) := ⟨Elkies28.K28R042.datum007.prime⟩
noncomputable def split : SplitData 86269 where
  t0 := Elkies28.K28R042.datum007.translatedRoot
  t1 := Elkies28.K28R042.datum008.translatedRoot
  t2 := Elkies28.K28R042.datum009.translatedRoot
  exponent := Elkies28.K28R042.datum007.exponent
  root0 := Elkies28.K28R042.datum007.root
  root1 := Elkies28.K28R042.datum008.root
  root2 := Elkies28.K28R042.datum009.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135071)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8424, by decide⟩ ⟨8425, by decide⟩ ⟨8426, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135071) = [(8424, 2), (8425, 2), (8426, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum007 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum008 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum009 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R042.datum007 (mem042 Elkies28.K28R042.datum007 hm0) ⟨8424, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R042.datum008 (mem042 Elkies28.K28R042.datum008 hm1) ⟨8425, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R042.datum009 (mem042 Elkies28.K28R042.datum009 hm2) ⟨8426, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135071

namespace Row135072
local instance : Fact (Nat.Prime 86291) := ⟨Elkies28.K28R042.datum010.prime⟩
noncomputable def split : SplitData 86291 where
  t0 := Elkies28.K28R042.datum010.translatedRoot
  t1 := Elkies28.K28R042.datum011.translatedRoot
  t2 := Elkies28.K28R042.datum012.translatedRoot
  exponent := Elkies28.K28R042.datum010.exponent
  root0 := Elkies28.K28R042.datum010.root
  root1 := Elkies28.K28R042.datum011.root
  root2 := Elkies28.K28R042.datum012.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135072)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8427, by decide⟩ ⟨8428, by decide⟩ ⟨8429, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135072) = [(8427, 2), (8428, 2), (8429, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum010 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum011 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum012 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R042.datum010 (mem042 Elkies28.K28R042.datum010 hm0) ⟨8427, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R042.datum011 (mem042 Elkies28.K28R042.datum011 hm1) ⟨8428, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R042.datum012 (mem042 Elkies28.K28R042.datum012 hm2) ⟨8429, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135072

namespace Row135073
local instance : Fact (Nat.Prime 86351) := ⟨Elkies28.K28R042.datum016.prime⟩
noncomputable def split : SplitData 86351 where
  t0 := Elkies28.K28R042.datum016.translatedRoot
  t1 := Elkies28.K28R042.datum017.translatedRoot
  t2 := Elkies28.K28R042.datum018.translatedRoot
  exponent := Elkies28.K28R042.datum016.exponent
  root0 := Elkies28.K28R042.datum016.root
  root1 := Elkies28.K28R042.datum017.root
  root2 := Elkies28.K28R042.datum018.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135073)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8433, by decide⟩ ⟨8434, by decide⟩ ⟨8435, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135073) = [(8433, 2), (8434, 2), (8435, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum016 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum017 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum018 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R042.datum016 (mem042 Elkies28.K28R042.datum016 hm0) ⟨8433, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R042.datum017 (mem042 Elkies28.K28R042.datum017 hm1) ⟨8434, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R042.datum018 (mem042 Elkies28.K28R042.datum018 hm2) ⟨8435, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135073

namespace Row135074
local instance : Fact (Nat.Prime 86369) := ⟨Elkies28.K28R042.datum021.prime⟩
noncomputable def split : SplitData 86369 where
  t0 := Elkies28.K28R042.datum021.translatedRoot
  t1 := Elkies28.K28R042.datum022.translatedRoot
  t2 := Elkies28.K28R042.datum023.translatedRoot
  exponent := Elkies28.K28R042.datum021.exponent
  root0 := Elkies28.K28R042.datum021.root
  root1 := Elkies28.K28R042.datum022.root
  root2 := Elkies28.K28R042.datum023.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135074)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8438, by decide⟩ ⟨8439, by decide⟩ ⟨8440, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135074) = [(8438, 2), (8439, 2), (8440, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum021 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum022 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum023 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R042.datum021 (mem042 Elkies28.K28R042.datum021 hm0) ⟨8438, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R042.datum022 (mem042 Elkies28.K28R042.datum022 hm1) ⟨8439, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R042.datum023 (mem042 Elkies28.K28R042.datum023 hm2) ⟨8440, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135074

namespace Row135075
local instance : Fact (Nat.Prime 86453) := ⟨Elkies28.K28R042.datum028.prime⟩
noncomputable def split : SplitData 86453 where
  t0 := Elkies28.K28R042.datum028.translatedRoot
  t1 := Elkies28.K28R042.datum029.translatedRoot
  t2 := Elkies28.K28R042.datum030.translatedRoot
  exponent := Elkies28.K28R042.datum028.exponent
  root0 := Elkies28.K28R042.datum028.root
  root1 := Elkies28.K28R042.datum029.root
  root2 := Elkies28.K28R042.datum030.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135075)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8445, by decide⟩ ⟨8446, by decide⟩ ⟨8447, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135075) = [(8445, 2), (8446, 2), (8447, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum028 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum029 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum030 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R042.datum028 (mem042 Elkies28.K28R042.datum028 hm0) ⟨8445, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R042.datum029 (mem042 Elkies28.K28R042.datum029 hm1) ⟨8446, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R042.datum030 (mem042 Elkies28.K28R042.datum030 hm2) ⟨8447, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135075

namespace Row135076
local instance : Fact (Nat.Prime 86467) := ⟨Elkies28.K28R042.datum031.prime⟩
noncomputable def split : SplitData 86467 where
  t0 := Elkies28.K28R042.datum031.translatedRoot
  t1 := Elkies28.K28R042.datum032.translatedRoot
  t2 := Elkies28.K28R042.datum033.translatedRoot
  exponent := Elkies28.K28R042.datum031.exponent
  root0 := Elkies28.K28R042.datum031.root
  root1 := Elkies28.K28R042.datum032.root
  root2 := Elkies28.K28R042.datum033.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135076)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8448, by decide⟩ ⟨8449, by decide⟩ ⟨8450, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135076) = [(8448, 2), (8449, 2), (8450, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum031 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum032 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum033 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R042.datum031 (mem042 Elkies28.K28R042.datum031 hm0) ⟨8448, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R042.datum032 (mem042 Elkies28.K28R042.datum032 hm1) ⟨8449, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R042.datum033 (mem042 Elkies28.K28R042.datum033 hm2) ⟨8450, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135076

namespace Row135077
local instance : Fact (Nat.Prime 86711) := ⟨Elkies28.K28R042.datum045.prime⟩
noncomputable def split : SplitData 86711 where
  t0 := Elkies28.K28R042.datum045.translatedRoot
  t1 := Elkies28.K28R042.datum046.translatedRoot
  t2 := Elkies28.K28R042.datum047.translatedRoot
  exponent := Elkies28.K28R042.datum045.exponent
  root0 := Elkies28.K28R042.datum045.root
  root1 := Elkies28.K28R042.datum046.root
  root2 := Elkies28.K28R042.datum047.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135077)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8462, by decide⟩ ⟨8463, by decide⟩ ⟨8464, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135077) = [(8462, 2), (8463, 2), (8464, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum045 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum046 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum047 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R042.datum045 (mem042 Elkies28.K28R042.datum045 hm0) ⟨8462, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R042.datum046 (mem042 Elkies28.K28R042.datum046 hm1) ⟨8463, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R042.datum047 (mem042 Elkies28.K28R042.datum047 hm2) ⟨8464, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135077

namespace Row135078
local instance : Fact (Nat.Prime 86771) := ⟨Elkies28.K28R042.datum051.prime⟩
noncomputable def split : SplitData 86771 where
  t0 := Elkies28.K28R042.datum051.translatedRoot
  t1 := Elkies28.K28R042.datum052.translatedRoot
  t2 := Elkies28.K28R042.datum053.translatedRoot
  exponent := Elkies28.K28R042.datum051.exponent
  root0 := Elkies28.K28R042.datum051.root
  root1 := Elkies28.K28R042.datum052.root
  root2 := Elkies28.K28R042.datum053.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135078)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8468, by decide⟩ ⟨8469, by decide⟩ ⟨8470, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135078) = [(8468, 2), (8469, 2), (8470, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum051 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum052 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum053 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R042.datum051 (mem042 Elkies28.K28R042.datum051 hm0) ⟨8468, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R042.datum052 (mem042 Elkies28.K28R042.datum052 hm1) ⟨8469, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R042.datum053 (mem042 Elkies28.K28R042.datum053 hm2) ⟨8470, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135078

namespace Row135079
local instance : Fact (Nat.Prime 86869) := ⟨Elkies28.K28R042.datum058.prime⟩
noncomputable def split : SplitData 86869 where
  t0 := Elkies28.K28R042.datum058.translatedRoot
  t1 := Elkies28.K28R042.datum059.translatedRoot
  t2 := Elkies28.K28R042.datum060.translatedRoot
  exponent := Elkies28.K28R042.datum058.exponent
  root0 := Elkies28.K28R042.datum058.root
  root1 := Elkies28.K28R042.datum059.root
  root2 := Elkies28.K28R042.datum060.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135079)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8475, by decide⟩ ⟨8476, by decide⟩ ⟨8477, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135079) = [(8475, 2), (8476, 2), (8477, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum058 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum059 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum060 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R042.datum058 (mem042 Elkies28.K28R042.datum058 hm0) ⟨8475, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R042.datum059 (mem042 Elkies28.K28R042.datum059 hm1) ⟨8476, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R042.datum060 (mem042 Elkies28.K28R042.datum060 hm2) ⟨8477, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135079

namespace Row135080
local instance : Fact (Nat.Prime 86951) := ⟨Elkies28.K28R042.datum065.prime⟩
noncomputable def split : SplitData 86951 where
  t0 := Elkies28.K28R042.datum065.translatedRoot
  t1 := Elkies28.K28R042.datum066.translatedRoot
  t2 := Elkies28.K28R042.datum067.translatedRoot
  exponent := Elkies28.K28R042.datum065.exponent
  root0 := Elkies28.K28R042.datum065.root
  root1 := Elkies28.K28R042.datum066.root
  root2 := Elkies28.K28R042.datum067.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135080)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8482, by decide⟩ ⟨8483, by decide⟩ ⟨8484, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135080) = [(8482, 2), (8483, 2), (8484, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum065 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum066 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum067 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R042.datum065 (mem042 Elkies28.K28R042.datum065 hm0) ⟨8482, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R042.datum066 (mem042 Elkies28.K28R042.datum066 hm1) ⟨8483, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R042.datum067 (mem042 Elkies28.K28R042.datum067 hm2) ⟨8484, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135080

namespace Row135081
local instance : Fact (Nat.Prime 86959) := ⟨Elkies28.K28R042.datum068.prime⟩
noncomputable def split : SplitData 86959 where
  t0 := Elkies28.K28R042.datum068.translatedRoot
  t1 := Elkies28.K28R042.datum069.translatedRoot
  t2 := Elkies28.K28R042.datum070.translatedRoot
  exponent := Elkies28.K28R042.datum068.exponent
  root0 := Elkies28.K28R042.datum068.root
  root1 := Elkies28.K28R042.datum069.root
  root2 := Elkies28.K28R042.datum070.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135081)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8485, by decide⟩ ⟨8486, by decide⟩ ⟨8487, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135081) = [(8485, 2), (8486, 2), (8487, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum068 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum069 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum070 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R042.datum068 (mem042 Elkies28.K28R042.datum068 hm0) ⟨8485, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R042.datum069 (mem042 Elkies28.K28R042.datum069 hm1) ⟨8486, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R042.datum070 (mem042 Elkies28.K28R042.datum070 hm2) ⟨8487, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135081

namespace Row135082
local instance : Fact (Nat.Prime 87151) := ⟨Elkies28.K28R042.datum086.prime⟩
noncomputable def split : SplitData 87151 where
  t0 := Elkies28.K28R042.datum086.translatedRoot
  t1 := Elkies28.K28R042.datum087.translatedRoot
  t2 := Elkies28.K28R042.datum088.translatedRoot
  exponent := Elkies28.K28R042.datum086.exponent
  root0 := Elkies28.K28R042.datum086.root
  root1 := Elkies28.K28R042.datum087.root
  root2 := Elkies28.K28R042.datum088.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135082)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8503, by decide⟩ ⟨8504, by decide⟩ ⟨8505, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135082) = [(8503, 2), (8504, 2), (8505, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum086 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum087 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum088 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R042.datum086 (mem042 Elkies28.K28R042.datum086 hm0) ⟨8503, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R042.datum087 (mem042 Elkies28.K28R042.datum087 hm1) ⟨8504, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R042.datum088 (mem042 Elkies28.K28R042.datum088 hm2) ⟨8505, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135082

namespace Row135083
local instance : Fact (Nat.Prime 87181) := ⟨Elkies28.K28R042.datum090.prime⟩
noncomputable def split : SplitData 87181 where
  t0 := Elkies28.K28R042.datum090.translatedRoot
  t1 := Elkies28.K28R042.datum091.translatedRoot
  t2 := Elkies28.K28R042.datum092.translatedRoot
  exponent := Elkies28.K28R042.datum090.exponent
  root0 := Elkies28.K28R042.datum090.root
  root1 := Elkies28.K28R042.datum091.root
  root2 := Elkies28.K28R042.datum092.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135083)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8507, by decide⟩ ⟨8508, by decide⟩ ⟨8509, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135083) = [(8507, 2), (8508, 2), (8509, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum090 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum091 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum092 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R042.datum090 (mem042 Elkies28.K28R042.datum090 hm0) ⟨8507, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R042.datum091 (mem042 Elkies28.K28R042.datum091 hm1) ⟨8508, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R042.datum092 (mem042 Elkies28.K28R042.datum092 hm2) ⟨8509, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135083

namespace Row135084
local instance : Fact (Nat.Prime 87211) := ⟨Elkies28.K28R042.datum094.prime⟩
noncomputable def split : SplitData 87211 where
  t0 := Elkies28.K28R042.datum094.translatedRoot
  t1 := Elkies28.K28R042.datum095.translatedRoot
  t2 := Elkies28.K28R042.datum096.translatedRoot
  exponent := Elkies28.K28R042.datum094.exponent
  root0 := Elkies28.K28R042.datum094.root
  root1 := Elkies28.K28R042.datum095.root
  root2 := Elkies28.K28R042.datum096.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135084)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8511, by decide⟩ ⟨8512, by decide⟩ ⟨8513, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135084) = [(8511, 2), (8512, 2), (8513, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum094 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum095 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum096 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R042.datum094 (mem042 Elkies28.K28R042.datum094 hm0) ⟨8511, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R042.datum095 (mem042 Elkies28.K28R042.datum095 hm1) ⟨8512, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R042.datum096 (mem042 Elkies28.K28R042.datum096 hm2) ⟨8513, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135084

namespace Row135085
local instance : Fact (Nat.Prime 87221) := ⟨Elkies28.K28R042.datum097.prime⟩
noncomputable def split : SplitData 87221 where
  t0 := Elkies28.K28R042.datum097.translatedRoot
  t1 := Elkies28.K28R042.datum098.translatedRoot
  t2 := Elkies28.K28R042.datum099.translatedRoot
  exponent := Elkies28.K28R042.datum097.exponent
  root0 := Elkies28.K28R042.datum097.root
  root1 := Elkies28.K28R042.datum098.root
  root2 := Elkies28.K28R042.datum099.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135085)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8514, by decide⟩ ⟨8515, by decide⟩ ⟨8516, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135085) = [(8514, 2), (8515, 2), (8516, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum097 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum098 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum099 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R042.datum097 (mem042 Elkies28.K28R042.datum097 hm0) ⟨8514, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R042.datum098 (mem042 Elkies28.K28R042.datum098 hm1) ⟨8515, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R042.datum099 (mem042 Elkies28.K28R042.datum099 hm2) ⟨8516, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135085

namespace Row135086
local instance : Fact (Nat.Prime 87541) := ⟨Elkies28.K28R042.datum121.prime⟩
noncomputable def split : SplitData 87541 where
  t0 := Elkies28.K28R042.datum121.translatedRoot
  t1 := Elkies28.K28R042.datum122.translatedRoot
  t2 := Elkies28.K28R042.datum123.translatedRoot
  exponent := Elkies28.K28R042.datum121.exponent
  root0 := Elkies28.K28R042.datum121.root
  root1 := Elkies28.K28R042.datum122.root
  root2 := Elkies28.K28R042.datum123.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135086)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8538, by decide⟩ ⟨8539, by decide⟩ ⟨8540, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135086) = [(8538, 2), (8539, 2), (8540, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum121 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum122 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum123 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R042.datum121 (mem042 Elkies28.K28R042.datum121 hm0) ⟨8538, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R042.datum122 (mem042 Elkies28.K28R042.datum122 hm1) ⟨8539, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R042.datum123 (mem042 Elkies28.K28R042.datum123 hm2) ⟨8540, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135086

namespace Row135087
local instance : Fact (Nat.Prime 87547) := ⟨Elkies28.K28R042.datum124.prime⟩
noncomputable def split : SplitData 87547 where
  t0 := Elkies28.K28R042.datum124.translatedRoot
  t1 := Elkies28.K28R042.datum125.translatedRoot
  t2 := Elkies28.K28R042.datum126.translatedRoot
  exponent := Elkies28.K28R042.datum124.exponent
  root0 := Elkies28.K28R042.datum124.root
  root1 := Elkies28.K28R042.datum125.root
  root2 := Elkies28.K28R042.datum126.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135087)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8541, by decide⟩ ⟨8542, by decide⟩ ⟨8543, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135087) = [(8541, 2), (8542, 2), (8543, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum124 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum125 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum126 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R042.datum124 (mem042 Elkies28.K28R042.datum124 hm0) ⟨8541, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R042.datum125 (mem042 Elkies28.K28R042.datum125 hm1) ⟨8542, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R042.datum126 (mem042 Elkies28.K28R042.datum126 hm2) ⟨8543, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135087

namespace Row135088
local instance : Fact (Nat.Prime 87671) := ⟨Elkies28.K28R042.datum134.prime⟩
noncomputable def split : SplitData 87671 where
  t0 := Elkies28.K28R042.datum134.translatedRoot
  t1 := Elkies28.K28R042.datum135.translatedRoot
  t2 := Elkies28.K28R042.datum136.translatedRoot
  exponent := Elkies28.K28R042.datum134.exponent
  root0 := Elkies28.K28R042.datum134.root
  root1 := Elkies28.K28R042.datum135.root
  root2 := Elkies28.K28R042.datum136.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135088)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8551, by decide⟩ ⟨8552, by decide⟩ ⟨8553, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135088) = [(8551, 2), (8552, 2), (8553, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum134 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum135 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum136 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R042.datum134 (mem042 Elkies28.K28R042.datum134 hm0) ⟨8551, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R042.datum135 (mem042 Elkies28.K28R042.datum135 hm1) ⟨8552, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R042.datum136 (mem042 Elkies28.K28R042.datum136 hm2) ⟨8553, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135088

namespace Row135089
local instance : Fact (Nat.Prime 87691) := ⟨Elkies28.K28R042.datum139.prime⟩
noncomputable def split : SplitData 87691 where
  t0 := Elkies28.K28R042.datum139.translatedRoot
  t1 := Elkies28.K28R042.datum140.translatedRoot
  t2 := Elkies28.K28R042.datum141.translatedRoot
  exponent := Elkies28.K28R042.datum139.exponent
  root0 := Elkies28.K28R042.datum139.root
  root1 := Elkies28.K28R042.datum140.root
  root2 := Elkies28.K28R042.datum141.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135089)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8556, by decide⟩ ⟨8557, by decide⟩ ⟨8558, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135089) = [(8556, 2), (8557, 2), (8558, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum139 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum140 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum141 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R042.datum139 (mem042 Elkies28.K28R042.datum139 hm0) ⟨8556, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R042.datum140 (mem042 Elkies28.K28R042.datum140 hm1) ⟨8557, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R042.datum141 (mem042 Elkies28.K28R042.datum141 hm2) ⟨8558, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135089

namespace Row135090
local instance : Fact (Nat.Prime 87721) := ⟨Elkies28.K28R042.datum143.prime⟩
noncomputable def split : SplitData 87721 where
  t0 := Elkies28.K28R042.datum143.translatedRoot
  t1 := Elkies28.K28R042.datum144.translatedRoot
  t2 := Elkies28.K28R042.datum145.translatedRoot
  exponent := Elkies28.K28R042.datum143.exponent
  root0 := Elkies28.K28R042.datum143.root
  root1 := Elkies28.K28R042.datum144.root
  root2 := Elkies28.K28R042.datum145.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135090)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8560, by decide⟩ ⟨8561, by decide⟩ ⟨8562, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135090) = [(8560, 2), (8561, 2), (8562, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum143 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum144 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum145 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R042.datum143 (mem042 Elkies28.K28R042.datum143 hm0) ⟨8560, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R042.datum144 (mem042 Elkies28.K28R042.datum144 hm1) ⟨8561, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R042.datum145 (mem042 Elkies28.K28R042.datum145 hm2) ⟨8562, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135090

namespace Row135091
local instance : Fact (Nat.Prime 87797) := ⟨Elkies28.K28R042.datum149.prime⟩
noncomputable def split : SplitData 87797 where
  t0 := Elkies28.K28R042.datum149.translatedRoot
  t1 := Elkies28.K28R042.datum150.translatedRoot
  t2 := Elkies28.K28R042.datum151.translatedRoot
  exponent := Elkies28.K28R042.datum149.exponent
  root0 := Elkies28.K28R042.datum149.root
  root1 := Elkies28.K28R042.datum150.root
  root2 := Elkies28.K28R042.datum151.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135091)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8566, by decide⟩ ⟨8567, by decide⟩ ⟨8568, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135091) = [(8566, 2), (8567, 2), (8568, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum149 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum150 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum151 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R042.datum149 (mem042 Elkies28.K28R042.datum149 hm0) ⟨8566, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R042.datum150 (mem042 Elkies28.K28R042.datum150 hm1) ⟨8567, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R042.datum151 (mem042 Elkies28.K28R042.datum151 hm2) ⟨8568, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135091

namespace Row135092
local instance : Fact (Nat.Prime 87887) := ⟨Elkies28.K28R042.datum156.prime⟩
noncomputable def split : SplitData 87887 where
  t0 := Elkies28.K28R042.datum156.translatedRoot
  t1 := Elkies28.K28R042.datum157.translatedRoot
  t2 := Elkies28.K28R042.datum158.translatedRoot
  exponent := Elkies28.K28R042.datum156.exponent
  root0 := Elkies28.K28R042.datum156.root
  root1 := Elkies28.K28R042.datum157.root
  root2 := Elkies28.K28R042.datum158.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135092)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8573, by decide⟩ ⟨8574, by decide⟩ ⟨8575, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135092) = [(8573, 2), (8574, 2), (8575, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum156 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum157 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum158 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R042.datum156 (mem042 Elkies28.K28R042.datum156 hm0) ⟨8573, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R042.datum157 (mem042 Elkies28.K28R042.datum157 hm1) ⟨8574, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R042.datum158 (mem042 Elkies28.K28R042.datum158 hm2) ⟨8575, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135092

namespace Row135093
local instance : Fact (Nat.Prime 87977) := ⟨Elkies28.K28R042.datum162.prime⟩
noncomputable def split : SplitData 87977 where
  t0 := Elkies28.K28R042.datum162.translatedRoot
  t1 := Elkies28.K28R042.datum163.translatedRoot
  t2 := Elkies28.K28R042.datum164.translatedRoot
  exponent := Elkies28.K28R042.datum162.exponent
  root0 := Elkies28.K28R042.datum162.root
  root1 := Elkies28.K28R042.datum163.root
  root2 := Elkies28.K28R042.datum164.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135093)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8579, by decide⟩ ⟨8580, by decide⟩ ⟨8581, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135093) = [(8579, 2), (8580, 2), (8581, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum162 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum163 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum164 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R042.datum162 (mem042 Elkies28.K28R042.datum162 hm0) ⟨8579, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R042.datum163 (mem042 Elkies28.K28R042.datum163 hm1) ⟨8580, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R042.datum164 (mem042 Elkies28.K28R042.datum164 hm2) ⟨8581, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135093

namespace Row135094
local instance : Fact (Nat.Prime 87991) := ⟨Elkies28.K28R042.datum165.prime⟩
noncomputable def split : SplitData 87991 where
  t0 := Elkies28.K28R042.datum165.translatedRoot
  t1 := Elkies28.K28R042.datum166.translatedRoot
  t2 := Elkies28.K28R042.datum167.translatedRoot
  exponent := Elkies28.K28R042.datum165.exponent
  root0 := Elkies28.K28R042.datum165.root
  root1 := Elkies28.K28R042.datum166.root
  root2 := Elkies28.K28R042.datum167.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135094)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8582, by decide⟩ ⟨8583, by decide⟩ ⟨8584, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135094) = [(8582, 2), (8583, 2), (8584, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum165 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum166 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum167 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R042.datum165 (mem042 Elkies28.K28R042.datum165 hm0) ⟨8582, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R042.datum166 (mem042 Elkies28.K28R042.datum166 hm1) ⟨8583, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R042.datum167 (mem042 Elkies28.K28R042.datum167 hm2) ⟨8584, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135094

namespace Row135095
local instance : Fact (Nat.Prime 88001) := ⟨Elkies28.K28R042.datum168.prime⟩
noncomputable def split : SplitData 88001 where
  t0 := Elkies28.K28R042.datum168.translatedRoot
  t1 := Elkies28.K28R042.datum169.translatedRoot
  t2 := Elkies28.K28R042.datum170.translatedRoot
  exponent := Elkies28.K28R042.datum168.exponent
  root0 := Elkies28.K28R042.datum168.root
  root1 := Elkies28.K28R042.datum169.root
  root2 := Elkies28.K28R042.datum170.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135095)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8585, by decide⟩ ⟨8586, by decide⟩ ⟨8587, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135095) = [(8585, 2), (8586, 2), (8587, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum168 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum169 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum170 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R042.datum168 (mem042 Elkies28.K28R042.datum168 hm0) ⟨8585, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R042.datum169 (mem042 Elkies28.K28R042.datum169 hm1) ⟨8586, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R042.datum170 (mem042 Elkies28.K28R042.datum170 hm2) ⟨8587, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135095

namespace Row135096
local instance : Fact (Nat.Prime 88037) := ⟨Elkies28.K28R042.datum171.prime⟩
noncomputable def split : SplitData 88037 where
  t0 := Elkies28.K28R042.datum171.translatedRoot
  t1 := Elkies28.K28R042.datum172.translatedRoot
  t2 := Elkies28.K28R042.datum173.translatedRoot
  exponent := Elkies28.K28R042.datum171.exponent
  root0 := Elkies28.K28R042.datum171.root
  root1 := Elkies28.K28R042.datum172.root
  root2 := Elkies28.K28R042.datum173.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135096)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8588, by decide⟩ ⟨8589, by decide⟩ ⟨8590, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135096) = [(8588, 2), (8589, 2), (8590, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum171 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum172 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum173 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R042.datum171 (mem042 Elkies28.K28R042.datum171 hm0) ⟨8588, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R042.datum172 (mem042 Elkies28.K28R042.datum172 hm1) ⟨8589, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R042.datum173 (mem042 Elkies28.K28R042.datum173 hm2) ⟨8590, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135096

namespace Row135097
local instance : Fact (Nat.Prime 88069) := ⟨Elkies28.K28R042.datum174.prime⟩
noncomputable def split : SplitData 88069 where
  t0 := Elkies28.K28R042.datum174.translatedRoot
  t1 := Elkies28.K28R042.datum175.translatedRoot
  t2 := Elkies28.K28R042.datum176.translatedRoot
  exponent := Elkies28.K28R042.datum174.exponent
  root0 := Elkies28.K28R042.datum174.root
  root1 := Elkies28.K28R042.datum175.root
  root2 := Elkies28.K28R042.datum176.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135097)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8591, by decide⟩ ⟨8592, by decide⟩ ⟨8593, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135097) = [(8591, 2), (8592, 2), (8593, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum174 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum175 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum176 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R042.datum174 (mem042 Elkies28.K28R042.datum174 hm0) ⟨8591, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R042.datum175 (mem042 Elkies28.K28R042.datum175 hm1) ⟨8592, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R042.datum176 (mem042 Elkies28.K28R042.datum176 hm2) ⟨8593, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135097

namespace Row135098
local instance : Fact (Nat.Prime 88223) := ⟨Elkies28.K28R042.datum181.prime⟩
noncomputable def split : SplitData 88223 where
  t0 := Elkies28.K28R042.datum181.translatedRoot
  t1 := Elkies28.K28R042.datum182.translatedRoot
  t2 := Elkies28.K28R042.datum183.translatedRoot
  exponent := Elkies28.K28R042.datum181.exponent
  root0 := Elkies28.K28R042.datum181.root
  root1 := Elkies28.K28R042.datum182.root
  root2 := Elkies28.K28R042.datum183.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135098)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8598, by decide⟩ ⟨8599, by decide⟩ ⟨8600, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135098) = [(8598, 2), (8599, 2), (8600, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum181 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum182 ∈ Elkies28.K28C042.rawData := by simp [Elkies28.K28C042.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum183 ∈ Elkies28.K28C043.rawData := by simp [Elkies28.K28C043.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R042.datum181 (mem042 Elkies28.K28R042.datum181 hm0) ⟨8598, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R042.datum182 (mem042 Elkies28.K28R042.datum182 hm1) ⟨8599, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R042.datum183 (mem043 Elkies28.K28R042.datum183 hm2) ⟨8600, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135098

namespace Row135099
local instance : Fact (Nat.Prime 88339) := ⟨Elkies28.K28R042.datum190.prime⟩
noncomputable def split : SplitData 88339 where
  t0 := Elkies28.K28R042.datum190.translatedRoot
  t1 := Elkies28.K28R042.datum191.translatedRoot
  t2 := Elkies28.K28R042.datum192.translatedRoot
  exponent := Elkies28.K28R042.datum190.exponent
  root0 := Elkies28.K28R042.datum190.root
  root1 := Elkies28.K28R042.datum191.root
  root2 := Elkies28.K28R042.datum192.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135099)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8607, by decide⟩ ⟨8608, by decide⟩ ⟨8609, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135099) = [(8607, 2), (8608, 2), (8609, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum190 ∈ Elkies28.K28C043.rawData := by simp [Elkies28.K28C043.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum191 ∈ Elkies28.K28C043.rawData := by simp [Elkies28.K28C043.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum192 ∈ Elkies28.K28C043.rawData := by simp [Elkies28.K28C043.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R042.datum190 (mem043 Elkies28.K28R042.datum190 hm0) ⟨8607, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R042.datum191 (mem043 Elkies28.K28R042.datum191 hm1) ⟨8608, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R042.datum192 (mem043 Elkies28.K28R042.datum192 hm2) ⟨8609, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135099

namespace Row135100
local instance : Fact (Nat.Prime 88427) := ⟨Elkies28.K28R042.datum195.prime⟩
noncomputable def split : SplitData 88427 where
  t0 := Elkies28.K28R042.datum195.translatedRoot
  t1 := Elkies28.K28R042.datum196.translatedRoot
  t2 := Elkies28.K28R042.datum197.translatedRoot
  exponent := Elkies28.K28R042.datum195.exponent
  root0 := Elkies28.K28R042.datum195.root
  root1 := Elkies28.K28R042.datum196.root
  root2 := Elkies28.K28R042.datum197.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135100)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8612, by decide⟩ ⟨8613, by decide⟩ ⟨8614, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135100) = [(8612, 2), (8613, 2), (8614, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum195 ∈ Elkies28.K28C043.rawData := by simp [Elkies28.K28C043.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum196 ∈ Elkies28.K28C043.rawData := by simp [Elkies28.K28C043.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum197 ∈ Elkies28.K28C043.rawData := by simp [Elkies28.K28C043.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R042.datum195 (mem043 Elkies28.K28R042.datum195 hm0) ⟨8612, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R042.datum196 (mem043 Elkies28.K28R042.datum196 hm1) ⟨8613, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R042.datum197 (mem043 Elkies28.K28R042.datum197 hm2) ⟨8614, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135100

namespace Row135101
local instance : Fact (Nat.Prime 88469) := ⟨Elkies28.K28R042.datum198.prime⟩
noncomputable def split : SplitData 88469 where
  t0 := Elkies28.K28R042.datum198.translatedRoot
  t1 := Elkies28.K28R042.datum199.translatedRoot
  t2 := Elkies28.K28R043.datum000.translatedRoot
  exponent := Elkies28.K28R042.datum198.exponent
  root0 := Elkies28.K28R042.datum198.root
  root1 := Elkies28.K28R042.datum199.root
  root2 := Elkies28.K28R043.datum000.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135101)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8615, by decide⟩ ⟨8616, by decide⟩ ⟨8617, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135101) = [(8615, 2), (8616, 2), (8617, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum198 ∈ Elkies28.K28C043.rawData := by simp [Elkies28.K28C043.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum199 ∈ Elkies28.K28C043.rawData := by simp [Elkies28.K28C043.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum000 ∈ Elkies28.K28C043.rawData := by simp [Elkies28.K28C043.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R042.datum198 (mem043 Elkies28.K28R042.datum198 hm0) ⟨8615, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R042.datum199 (mem043 Elkies28.K28R042.datum199 hm1) ⟨8616, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R043.datum000 (mem043 Elkies28.K28R043.datum000 hm2) ⟨8617, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135101

namespace Row135102
local instance : Fact (Nat.Prime 88499) := ⟨Elkies28.K28R043.datum003.prime⟩
noncomputable def split : SplitData 88499 where
  t0 := Elkies28.K28R043.datum003.translatedRoot
  t1 := Elkies28.K28R043.datum004.translatedRoot
  t2 := Elkies28.K28R043.datum005.translatedRoot
  exponent := Elkies28.K28R043.datum003.exponent
  root0 := Elkies28.K28R043.datum003.root
  root1 := Elkies28.K28R043.datum004.root
  root2 := Elkies28.K28R043.datum005.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135102)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8620, by decide⟩ ⟨8621, by decide⟩ ⟨8622, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135102) = [(8620, 2), (8621, 2), (8622, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum003 ∈ Elkies28.K28C043.rawData := by simp [Elkies28.K28C043.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum004 ∈ Elkies28.K28C043.rawData := by simp [Elkies28.K28C043.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum005 ∈ Elkies28.K28C043.rawData := by simp [Elkies28.K28C043.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R043.datum003 (mem043 Elkies28.K28R043.datum003 hm0) ⟨8620, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R043.datum004 (mem043 Elkies28.K28R043.datum004 hm1) ⟨8621, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R043.datum005 (mem043 Elkies28.K28R043.datum005 hm2) ⟨8622, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135102

namespace Row135103
local instance : Fact (Nat.Prime 88609) := ⟨Elkies28.K28R043.datum010.prime⟩
noncomputable def split : SplitData 88609 where
  t0 := Elkies28.K28R043.datum010.translatedRoot
  t1 := Elkies28.K28R043.datum011.translatedRoot
  t2 := Elkies28.K28R043.datum012.translatedRoot
  exponent := Elkies28.K28R043.datum010.exponent
  root0 := Elkies28.K28R043.datum010.root
  root1 := Elkies28.K28R043.datum011.root
  root2 := Elkies28.K28R043.datum012.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135103)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8627, by decide⟩ ⟨8628, by decide⟩ ⟨8629, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135103) = [(8627, 2), (8628, 2), (8629, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum010 ∈ Elkies28.K28C043.rawData := by simp [Elkies28.K28C043.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum011 ∈ Elkies28.K28C043.rawData := by simp [Elkies28.K28C043.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum012 ∈ Elkies28.K28C043.rawData := by simp [Elkies28.K28C043.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R043.datum010 (mem043 Elkies28.K28R043.datum010 hm0) ⟨8627, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R043.datum011 (mem043 Elkies28.K28R043.datum011 hm1) ⟨8628, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R043.datum012 (mem043 Elkies28.K28R043.datum012 hm2) ⟨8629, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135103

namespace Row135104
local instance : Fact (Nat.Prime 88643) := ⟨Elkies28.K28R043.datum013.prime⟩
noncomputable def split : SplitData 88643 where
  t0 := Elkies28.K28R043.datum013.translatedRoot
  t1 := Elkies28.K28R043.datum014.translatedRoot
  t2 := Elkies28.K28R043.datum015.translatedRoot
  exponent := Elkies28.K28R043.datum013.exponent
  root0 := Elkies28.K28R043.datum013.root
  root1 := Elkies28.K28R043.datum014.root
  root2 := Elkies28.K28R043.datum015.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135104)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8630, by decide⟩ ⟨8631, by decide⟩ ⟨8632, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135104) = [(8630, 2), (8631, 2), (8632, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum013 ∈ Elkies28.K28C043.rawData := by simp [Elkies28.K28C043.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum014 ∈ Elkies28.K28C043.rawData := by simp [Elkies28.K28C043.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum015 ∈ Elkies28.K28C043.rawData := by simp [Elkies28.K28C043.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R043.datum013 (mem043 Elkies28.K28R043.datum013 hm0) ⟨8630, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R043.datum014 (mem043 Elkies28.K28R043.datum014 hm1) ⟨8631, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R043.datum015 (mem043 Elkies28.K28R043.datum015 hm2) ⟨8632, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135104

namespace Row135105
local instance : Fact (Nat.Prime 88651) := ⟨Elkies28.K28R043.datum016.prime⟩
noncomputable def split : SplitData 88651 where
  t0 := Elkies28.K28R043.datum016.translatedRoot
  t1 := Elkies28.K28R043.datum017.translatedRoot
  t2 := Elkies28.K28R043.datum018.translatedRoot
  exponent := Elkies28.K28R043.datum016.exponent
  root0 := Elkies28.K28R043.datum016.root
  root1 := Elkies28.K28R043.datum017.root
  root2 := Elkies28.K28R043.datum018.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135105)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8633, by decide⟩ ⟨8634, by decide⟩ ⟨8635, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135105) = [(8633, 2), (8634, 2), (8635, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum016 ∈ Elkies28.K28C043.rawData := by simp [Elkies28.K28C043.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum017 ∈ Elkies28.K28C043.rawData := by simp [Elkies28.K28C043.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum018 ∈ Elkies28.K28C043.rawData := by simp [Elkies28.K28C043.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R043.datum016 (mem043 Elkies28.K28R043.datum016 hm0) ⟨8633, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R043.datum017 (mem043 Elkies28.K28R043.datum017 hm1) ⟨8634, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R043.datum018 (mem043 Elkies28.K28R043.datum018 hm2) ⟨8635, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135105

namespace Row135106
local instance : Fact (Nat.Prime 88793) := ⟨Elkies28.K28R043.datum026.prime⟩
noncomputable def split : SplitData 88793 where
  t0 := Elkies28.K28R043.datum026.translatedRoot
  t1 := Elkies28.K28R043.datum027.translatedRoot
  t2 := Elkies28.K28R043.datum028.translatedRoot
  exponent := Elkies28.K28R043.datum026.exponent
  root0 := Elkies28.K28R043.datum026.root
  root1 := Elkies28.K28R043.datum027.root
  root2 := Elkies28.K28R043.datum028.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135106)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8643, by decide⟩ ⟨8644, by decide⟩ ⟨8645, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135106) = [(8643, 2), (8644, 2), (8645, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum026 ∈ Elkies28.K28C043.rawData := by simp [Elkies28.K28C043.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum027 ∈ Elkies28.K28C043.rawData := by simp [Elkies28.K28C043.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum028 ∈ Elkies28.K28C043.rawData := by simp [Elkies28.K28C043.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R043.datum026 (mem043 Elkies28.K28R043.datum026 hm0) ⟨8643, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R043.datum027 (mem043 Elkies28.K28R043.datum027 hm1) ⟨8644, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R043.datum028 (mem043 Elkies28.K28R043.datum028 hm2) ⟨8645, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135106

namespace Row135107
local instance : Fact (Nat.Prime 88853) := ⟨Elkies28.K28R043.datum035.prime⟩
noncomputable def split : SplitData 88853 where
  t0 := Elkies28.K28R043.datum035.translatedRoot
  t1 := Elkies28.K28R043.datum036.translatedRoot
  t2 := Elkies28.K28R043.datum037.translatedRoot
  exponent := Elkies28.K28R043.datum035.exponent
  root0 := Elkies28.K28R043.datum035.root
  root1 := Elkies28.K28R043.datum036.root
  root2 := Elkies28.K28R043.datum037.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135107)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8652, by decide⟩ ⟨8653, by decide⟩ ⟨8654, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135107) = [(8652, 2), (8653, 2), (8654, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum035 ∈ Elkies28.K28C043.rawData := by simp [Elkies28.K28C043.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum036 ∈ Elkies28.K28C043.rawData := by simp [Elkies28.K28C043.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum037 ∈ Elkies28.K28C043.rawData := by simp [Elkies28.K28C043.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R043.datum035 (mem043 Elkies28.K28R043.datum035 hm0) ⟨8652, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R043.datum036 (mem043 Elkies28.K28R043.datum036 hm1) ⟨8653, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R043.datum037 (mem043 Elkies28.K28R043.datum037 hm2) ⟨8654, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135107

namespace Row135108
local instance : Fact (Nat.Prime 89003) := ⟨Elkies28.K28R043.datum043.prime⟩
noncomputable def split : SplitData 89003 where
  t0 := Elkies28.K28R043.datum043.translatedRoot
  t1 := Elkies28.K28R043.datum044.translatedRoot
  t2 := Elkies28.K28R043.datum045.translatedRoot
  exponent := Elkies28.K28R043.datum043.exponent
  root0 := Elkies28.K28R043.datum043.root
  root1 := Elkies28.K28R043.datum044.root
  root2 := Elkies28.K28R043.datum045.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135108)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8660, by decide⟩ ⟨8661, by decide⟩ ⟨8662, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135108) = [(8660, 2), (8661, 2), (8662, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum043 ∈ Elkies28.K28C043.rawData := by simp [Elkies28.K28C043.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum044 ∈ Elkies28.K28C043.rawData := by simp [Elkies28.K28C043.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum045 ∈ Elkies28.K28C043.rawData := by simp [Elkies28.K28C043.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R043.datum043 (mem043 Elkies28.K28R043.datum043 hm0) ⟨8660, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R043.datum044 (mem043 Elkies28.K28R043.datum044 hm1) ⟨8661, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R043.datum045 (mem043 Elkies28.K28R043.datum045 hm2) ⟨8662, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135108

namespace Row135109
local instance : Fact (Nat.Prime 89137) := ⟨Elkies28.K28R043.datum058.prime⟩
noncomputable def split : SplitData 89137 where
  t0 := Elkies28.K28R043.datum058.translatedRoot
  t1 := Elkies28.K28R043.datum059.translatedRoot
  t2 := Elkies28.K28R043.datum060.translatedRoot
  exponent := Elkies28.K28R043.datum058.exponent
  root0 := Elkies28.K28R043.datum058.root
  root1 := Elkies28.K28R043.datum059.root
  root2 := Elkies28.K28R043.datum060.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135109)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8675, by decide⟩ ⟨8676, by decide⟩ ⟨8677, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135109) = [(8675, 2), (8676, 2), (8677, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum058 ∈ Elkies28.K28C043.rawData := by simp [Elkies28.K28C043.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum059 ∈ Elkies28.K28C043.rawData := by simp [Elkies28.K28C043.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum060 ∈ Elkies28.K28C043.rawData := by simp [Elkies28.K28C043.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R043.datum058 (mem043 Elkies28.K28R043.datum058 hm0) ⟨8675, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R043.datum059 (mem043 Elkies28.K28R043.datum059 hm1) ⟨8676, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R043.datum060 (mem043 Elkies28.K28R043.datum060 hm2) ⟨8677, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135109

namespace Row135110
local instance : Fact (Nat.Prime 89213) := ⟨Elkies28.K28R043.datum064.prime⟩
noncomputable def split : SplitData 89213 where
  t0 := Elkies28.K28R043.datum064.translatedRoot
  t1 := Elkies28.K28R043.datum065.translatedRoot
  t2 := Elkies28.K28R043.datum066.translatedRoot
  exponent := Elkies28.K28R043.datum064.exponent
  root0 := Elkies28.K28R043.datum064.root
  root1 := Elkies28.K28R043.datum065.root
  root2 := Elkies28.K28R043.datum066.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135110)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8681, by decide⟩ ⟨8682, by decide⟩ ⟨8683, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135110) = [(8681, 2), (8682, 2), (8683, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum064 ∈ Elkies28.K28C043.rawData := by simp [Elkies28.K28C043.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum065 ∈ Elkies28.K28C043.rawData := by simp [Elkies28.K28C043.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum066 ∈ Elkies28.K28C043.rawData := by simp [Elkies28.K28C043.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R043.datum064 (mem043 Elkies28.K28R043.datum064 hm0) ⟨8681, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R043.datum065 (mem043 Elkies28.K28R043.datum065 hm1) ⟨8682, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R043.datum066 (mem043 Elkies28.K28R043.datum066 hm2) ⟨8683, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135110

namespace Row135111
local instance : Fact (Nat.Prime 89371) := ⟨Elkies28.K28R043.datum074.prime⟩
noncomputable def split : SplitData 89371 where
  t0 := Elkies28.K28R043.datum074.translatedRoot
  t1 := Elkies28.K28R043.datum075.translatedRoot
  t2 := Elkies28.K28R043.datum076.translatedRoot
  exponent := Elkies28.K28R043.datum074.exponent
  root0 := Elkies28.K28R043.datum074.root
  root1 := Elkies28.K28R043.datum075.root
  root2 := Elkies28.K28R043.datum076.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135111)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8691, by decide⟩ ⟨8692, by decide⟩ ⟨8693, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135111) = [(8691, 2), (8692, 2), (8693, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum074 ∈ Elkies28.K28C043.rawData := by simp [Elkies28.K28C043.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum075 ∈ Elkies28.K28C043.rawData := by simp [Elkies28.K28C043.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum076 ∈ Elkies28.K28C043.rawData := by simp [Elkies28.K28C043.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R043.datum074 (mem043 Elkies28.K28R043.datum074 hm0) ⟨8691, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R043.datum075 (mem043 Elkies28.K28R043.datum075 hm1) ⟨8692, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R043.datum076 (mem043 Elkies28.K28R043.datum076 hm2) ⟨8693, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135111

namespace Row135112
local instance : Fact (Nat.Prime 89449) := ⟨Elkies28.K28R043.datum082.prime⟩
noncomputable def split : SplitData 89449 where
  t0 := Elkies28.K28R043.datum082.translatedRoot
  t1 := Elkies28.K28R043.datum083.translatedRoot
  t2 := Elkies28.K28R043.datum084.translatedRoot
  exponent := Elkies28.K28R043.datum082.exponent
  root0 := Elkies28.K28R043.datum082.root
  root1 := Elkies28.K28R043.datum083.root
  root2 := Elkies28.K28R043.datum084.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135112)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8699, by decide⟩ ⟨8700, by decide⟩ ⟨8701, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135112) = [(8699, 2), (8700, 2), (8701, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum082 ∈ Elkies28.K28C043.rawData := by simp [Elkies28.K28C043.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum083 ∈ Elkies28.K28C043.rawData := by simp [Elkies28.K28C043.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum084 ∈ Elkies28.K28C043.rawData := by simp [Elkies28.K28C043.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R043.datum082 (mem043 Elkies28.K28R043.datum082 hm0) ⟨8699, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R043.datum083 (mem043 Elkies28.K28R043.datum083 hm1) ⟨8700, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R043.datum084 (mem043 Elkies28.K28R043.datum084 hm2) ⟨8701, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135112

namespace Row135113
local instance : Fact (Nat.Prime 89501) := ⟨Elkies28.K28R043.datum087.prime⟩
noncomputable def split : SplitData 89501 where
  t0 := Elkies28.K28R043.datum087.translatedRoot
  t1 := Elkies28.K28R043.datum088.translatedRoot
  t2 := Elkies28.K28R043.datum089.translatedRoot
  exponent := Elkies28.K28R043.datum087.exponent
  root0 := Elkies28.K28R043.datum087.root
  root1 := Elkies28.K28R043.datum088.root
  root2 := Elkies28.K28R043.datum089.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135113)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8704, by decide⟩ ⟨8705, by decide⟩ ⟨8706, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135113) = [(8704, 2), (8705, 2), (8706, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum087 ∈ Elkies28.K28C043.rawData := by simp [Elkies28.K28C043.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum088 ∈ Elkies28.K28C043.rawData := by simp [Elkies28.K28C043.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum089 ∈ Elkies28.K28C043.rawData := by simp [Elkies28.K28C043.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R043.datum087 (mem043 Elkies28.K28R043.datum087 hm0) ⟨8704, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R043.datum088 (mem043 Elkies28.K28R043.datum088 hm1) ⟨8705, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R043.datum089 (mem043 Elkies28.K28R043.datum089 hm2) ⟨8706, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135113

namespace Row135114
local instance : Fact (Nat.Prime 89521) := ⟨Elkies28.K28R043.datum091.prime⟩
noncomputable def split : SplitData 89521 where
  t0 := Elkies28.K28R043.datum091.translatedRoot
  t1 := Elkies28.K28R043.datum092.translatedRoot
  t2 := Elkies28.K28R043.datum093.translatedRoot
  exponent := Elkies28.K28R043.datum091.exponent
  root0 := Elkies28.K28R043.datum091.root
  root1 := Elkies28.K28R043.datum092.root
  root2 := Elkies28.K28R043.datum093.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135114)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8708, by decide⟩ ⟨8709, by decide⟩ ⟨8710, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135114) = [(8708, 2), (8709, 2), (8710, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum091 ∈ Elkies28.K28C043.rawData := by simp [Elkies28.K28C043.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum092 ∈ Elkies28.K28C043.rawData := by simp [Elkies28.K28C043.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum093 ∈ Elkies28.K28C043.rawData := by simp [Elkies28.K28C043.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R043.datum091 (mem043 Elkies28.K28R043.datum091 hm0) ⟨8708, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R043.datum092 (mem043 Elkies28.K28R043.datum092 hm1) ⟨8709, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R043.datum093 (mem043 Elkies28.K28R043.datum093 hm2) ⟨8710, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135114

namespace Row135115
local instance : Fact (Nat.Prime 89599) := ⟨Elkies28.K28R043.datum098.prime⟩
noncomputable def split : SplitData 89599 where
  t0 := Elkies28.K28R043.datum098.translatedRoot
  t1 := Elkies28.K28R043.datum099.translatedRoot
  t2 := Elkies28.K28R043.datum100.translatedRoot
  exponent := Elkies28.K28R043.datum098.exponent
  root0 := Elkies28.K28R043.datum098.root
  root1 := Elkies28.K28R043.datum099.root
  root2 := Elkies28.K28R043.datum100.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135115)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8715, by decide⟩ ⟨8716, by decide⟩ ⟨8717, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135115) = [(8715, 2), (8716, 2), (8717, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum098 ∈ Elkies28.K28C043.rawData := by simp [Elkies28.K28C043.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum099 ∈ Elkies28.K28C043.rawData := by simp [Elkies28.K28C043.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum100 ∈ Elkies28.K28C043.rawData := by simp [Elkies28.K28C043.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R043.datum098 (mem043 Elkies28.K28R043.datum098 hm0) ⟨8715, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R043.datum099 (mem043 Elkies28.K28R043.datum099 hm1) ⟨8716, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R043.datum100 (mem043 Elkies28.K28R043.datum100 hm2) ⟨8717, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135115

namespace Row135116
local instance : Fact (Nat.Prime 89891) := ⟨Elkies28.K28R043.datum116.prime⟩
noncomputable def split : SplitData 89891 where
  t0 := Elkies28.K28R043.datum116.translatedRoot
  t1 := Elkies28.K28R043.datum117.translatedRoot
  t2 := Elkies28.K28R043.datum118.translatedRoot
  exponent := Elkies28.K28R043.datum116.exponent
  root0 := Elkies28.K28R043.datum116.root
  root1 := Elkies28.K28R043.datum117.root
  root2 := Elkies28.K28R043.datum118.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135116)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8733, by decide⟩ ⟨8734, by decide⟩ ⟨8735, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135116) = [(8733, 2), (8734, 2), (8735, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum116 ∈ Elkies28.K28C043.rawData := by simp [Elkies28.K28C043.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum117 ∈ Elkies28.K28C043.rawData := by simp [Elkies28.K28C043.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum118 ∈ Elkies28.K28C043.rawData := by simp [Elkies28.K28C043.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R043.datum116 (mem043 Elkies28.K28R043.datum116 hm0) ⟨8733, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R043.datum117 (mem043 Elkies28.K28R043.datum117 hm1) ⟨8734, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R043.datum118 (mem043 Elkies28.K28R043.datum118 hm2) ⟨8735, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135116

namespace Row135117
local instance : Fact (Nat.Prime 89897) := ⟨Elkies28.K28R043.datum119.prime⟩
noncomputable def split : SplitData 89897 where
  t0 := Elkies28.K28R043.datum119.translatedRoot
  t1 := Elkies28.K28R043.datum120.translatedRoot
  t2 := Elkies28.K28R043.datum121.translatedRoot
  exponent := Elkies28.K28R043.datum119.exponent
  root0 := Elkies28.K28R043.datum119.root
  root1 := Elkies28.K28R043.datum120.root
  root2 := Elkies28.K28R043.datum121.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135117)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8736, by decide⟩ ⟨8737, by decide⟩ ⟨8738, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135117) = [(8736, 2), (8737, 2), (8738, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum119 ∈ Elkies28.K28C043.rawData := by simp [Elkies28.K28C043.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum120 ∈ Elkies28.K28C043.rawData := by simp [Elkies28.K28C043.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum121 ∈ Elkies28.K28C043.rawData := by simp [Elkies28.K28C043.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R043.datum119 (mem043 Elkies28.K28R043.datum119 hm0) ⟨8736, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R043.datum120 (mem043 Elkies28.K28R043.datum120 hm1) ⟨8737, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R043.datum121 (mem043 Elkies28.K28R043.datum121 hm2) ⟨8738, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135117

namespace Row135118
local instance : Fact (Nat.Prime 89963) := ⟨Elkies28.K28R043.datum127.prime⟩
noncomputable def split : SplitData 89963 where
  t0 := Elkies28.K28R043.datum127.translatedRoot
  t1 := Elkies28.K28R043.datum128.translatedRoot
  t2 := Elkies28.K28R043.datum129.translatedRoot
  exponent := Elkies28.K28R043.datum127.exponent
  root0 := Elkies28.K28R043.datum127.root
  root1 := Elkies28.K28R043.datum128.root
  root2 := Elkies28.K28R043.datum129.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135118)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8744, by decide⟩ ⟨8745, by decide⟩ ⟨8746, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135118) = [(8744, 2), (8745, 2), (8746, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum127 ∈ Elkies28.K28C043.rawData := by simp [Elkies28.K28C043.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum128 ∈ Elkies28.K28C043.rawData := by simp [Elkies28.K28C043.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum129 ∈ Elkies28.K28C043.rawData := by simp [Elkies28.K28C043.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R043.datum127 (mem043 Elkies28.K28R043.datum127 hm0) ⟨8744, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R043.datum128 (mem043 Elkies28.K28R043.datum128 hm1) ⟨8745, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R043.datum129 (mem043 Elkies28.K28R043.datum129 hm2) ⟨8746, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135118

namespace Row135119
local instance : Fact (Nat.Prime 89989) := ⟨Elkies28.K28R043.datum130.prime⟩
noncomputable def split : SplitData 89989 where
  t0 := Elkies28.K28R043.datum130.translatedRoot
  t1 := Elkies28.K28R043.datum131.translatedRoot
  t2 := Elkies28.K28R043.datum132.translatedRoot
  exponent := Elkies28.K28R043.datum130.exponent
  root0 := Elkies28.K28R043.datum130.root
  root1 := Elkies28.K28R043.datum131.root
  root2 := Elkies28.K28R043.datum132.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135119)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8747, by decide⟩ ⟨8748, by decide⟩ ⟨8749, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135119) = [(8747, 2), (8748, 2), (8749, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum130 ∈ Elkies28.K28C043.rawData := by simp [Elkies28.K28C043.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum131 ∈ Elkies28.K28C043.rawData := by simp [Elkies28.K28C043.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum132 ∈ Elkies28.K28C043.rawData := by simp [Elkies28.K28C043.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R043.datum130 (mem043 Elkies28.K28R043.datum130 hm0) ⟨8747, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R043.datum131 (mem043 Elkies28.K28R043.datum131 hm1) ⟨8748, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R043.datum132 (mem043 Elkies28.K28R043.datum132 hm2) ⟨8749, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135119

namespace Row135120
local instance : Fact (Nat.Prime 90019) := ⟨Elkies28.K28R043.datum136.prime⟩
noncomputable def split : SplitData 90019 where
  t0 := Elkies28.K28R043.datum136.translatedRoot
  t1 := Elkies28.K28R043.datum137.translatedRoot
  t2 := Elkies28.K28R043.datum138.translatedRoot
  exponent := Elkies28.K28R043.datum136.exponent
  root0 := Elkies28.K28R043.datum136.root
  root1 := Elkies28.K28R043.datum137.root
  root2 := Elkies28.K28R043.datum138.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135120)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8753, by decide⟩ ⟨8754, by decide⟩ ⟨8755, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135120) = [(8753, 2), (8754, 2), (8755, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum136 ∈ Elkies28.K28C043.rawData := by simp [Elkies28.K28C043.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum137 ∈ Elkies28.K28C043.rawData := by simp [Elkies28.K28C043.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum138 ∈ Elkies28.K28C043.rawData := by simp [Elkies28.K28C043.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R043.datum136 (mem043 Elkies28.K28R043.datum136 hm0) ⟨8753, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R043.datum137 (mem043 Elkies28.K28R043.datum137 hm1) ⟨8754, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R043.datum138 (mem043 Elkies28.K28R043.datum138 hm2) ⟨8755, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135120

namespace Row135121
local instance : Fact (Nat.Prime 90023) := ⟨Elkies28.K28R043.datum139.prime⟩
noncomputable def split : SplitData 90023 where
  t0 := Elkies28.K28R043.datum139.translatedRoot
  t1 := Elkies28.K28R043.datum140.translatedRoot
  t2 := Elkies28.K28R043.datum141.translatedRoot
  exponent := Elkies28.K28R043.datum139.exponent
  root0 := Elkies28.K28R043.datum139.root
  root1 := Elkies28.K28R043.datum140.root
  root2 := Elkies28.K28R043.datum141.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135121)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8756, by decide⟩ ⟨8757, by decide⟩ ⟨8758, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135121) = [(8756, 2), (8757, 2), (8758, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum139 ∈ Elkies28.K28C043.rawData := by simp [Elkies28.K28C043.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum140 ∈ Elkies28.K28C043.rawData := by simp [Elkies28.K28C043.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum141 ∈ Elkies28.K28C043.rawData := by simp [Elkies28.K28C043.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R043.datum139 (mem043 Elkies28.K28R043.datum139 hm0) ⟨8756, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R043.datum140 (mem043 Elkies28.K28R043.datum140 hm1) ⟨8757, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R043.datum141 (mem043 Elkies28.K28R043.datum141 hm2) ⟨8758, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135121

namespace Row135122
local instance : Fact (Nat.Prime 90247) := ⟨Elkies28.K28R043.datum159.prime⟩
noncomputable def split : SplitData 90247 where
  t0 := Elkies28.K28R043.datum159.translatedRoot
  t1 := Elkies28.K28R043.datum160.translatedRoot
  t2 := Elkies28.K28R043.datum161.translatedRoot
  exponent := Elkies28.K28R043.datum159.exponent
  root0 := Elkies28.K28R043.datum159.root
  root1 := Elkies28.K28R043.datum160.root
  root2 := Elkies28.K28R043.datum161.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135122)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8776, by decide⟩ ⟨8777, by decide⟩ ⟨8778, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135122) = [(8776, 2), (8777, 2), (8778, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum159 ∈ Elkies28.K28C043.rawData := by simp [Elkies28.K28C043.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum160 ∈ Elkies28.K28C043.rawData := by simp [Elkies28.K28C043.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum161 ∈ Elkies28.K28C043.rawData := by simp [Elkies28.K28C043.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R043.datum159 (mem043 Elkies28.K28R043.datum159 hm0) ⟨8776, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R043.datum160 (mem043 Elkies28.K28R043.datum160 hm1) ⟨8777, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R043.datum161 (mem043 Elkies28.K28R043.datum161 hm2) ⟨8778, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135122

namespace Row135123
local instance : Fact (Nat.Prime 90281) := ⟨Elkies28.K28R043.datum164.prime⟩
noncomputable def split : SplitData 90281 where
  t0 := Elkies28.K28R043.datum164.translatedRoot
  t1 := Elkies28.K28R043.datum165.translatedRoot
  t2 := Elkies28.K28R043.datum166.translatedRoot
  exponent := Elkies28.K28R043.datum164.exponent
  root0 := Elkies28.K28R043.datum164.root
  root1 := Elkies28.K28R043.datum165.root
  root2 := Elkies28.K28R043.datum166.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135123)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8781, by decide⟩ ⟨8782, by decide⟩ ⟨8783, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135123) = [(8781, 2), (8782, 2), (8783, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum164 ∈ Elkies28.K28C043.rawData := by simp [Elkies28.K28C043.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum165 ∈ Elkies28.K28C043.rawData := by simp [Elkies28.K28C043.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum166 ∈ Elkies28.K28C043.rawData := by simp [Elkies28.K28C043.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R043.datum164 (mem043 Elkies28.K28R043.datum164 hm0) ⟨8781, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R043.datum165 (mem043 Elkies28.K28R043.datum165 hm1) ⟨8782, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R043.datum166 (mem043 Elkies28.K28R043.datum166 hm2) ⟨8783, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135123

namespace Row135124
local instance : Fact (Nat.Prime 90439) := ⟨Elkies28.K28R043.datum173.prime⟩
noncomputable def split : SplitData 90439 where
  t0 := Elkies28.K28R043.datum173.translatedRoot
  t1 := Elkies28.K28R043.datum174.translatedRoot
  t2 := Elkies28.K28R043.datum175.translatedRoot
  exponent := Elkies28.K28R043.datum173.exponent
  root0 := Elkies28.K28R043.datum173.root
  root1 := Elkies28.K28R043.datum174.root
  root2 := Elkies28.K28R043.datum175.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135124)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8790, by decide⟩ ⟨8791, by decide⟩ ⟨8792, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135124) = [(8790, 2), (8791, 2), (8792, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum173 ∈ Elkies28.K28C043.rawData := by simp [Elkies28.K28C043.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum174 ∈ Elkies28.K28C043.rawData := by simp [Elkies28.K28C043.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum175 ∈ Elkies28.K28C043.rawData := by simp [Elkies28.K28C043.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R043.datum173 (mem043 Elkies28.K28R043.datum173 hm0) ⟨8790, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R043.datum174 (mem043 Elkies28.K28R043.datum174 hm1) ⟨8791, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R043.datum175 (mem043 Elkies28.K28R043.datum175 hm2) ⟨8792, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135124

namespace Row135125
local instance : Fact (Nat.Prime 90473) := ⟨Elkies28.K28R043.datum176.prime⟩
noncomputable def split : SplitData 90473 where
  t0 := Elkies28.K28R043.datum176.translatedRoot
  t1 := Elkies28.K28R043.datum177.translatedRoot
  t2 := Elkies28.K28R043.datum178.translatedRoot
  exponent := Elkies28.K28R043.datum176.exponent
  root0 := Elkies28.K28R043.datum176.root
  root1 := Elkies28.K28R043.datum177.root
  root2 := Elkies28.K28R043.datum178.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135125)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8793, by decide⟩ ⟨8794, by decide⟩ ⟨8795, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135125) = [(8793, 2), (8794, 2), (8795, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum176 ∈ Elkies28.K28C043.rawData := by simp [Elkies28.K28C043.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum177 ∈ Elkies28.K28C043.rawData := by simp [Elkies28.K28C043.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum178 ∈ Elkies28.K28C043.rawData := by simp [Elkies28.K28C043.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R043.datum176 (mem043 Elkies28.K28R043.datum176 hm0) ⟨8793, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R043.datum177 (mem043 Elkies28.K28R043.datum177 hm1) ⟨8794, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R043.datum178 (mem043 Elkies28.K28R043.datum178 hm2) ⟨8795, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135125

namespace Row135126
local instance : Fact (Nat.Prime 90641) := ⟨Elkies28.K28R043.datum185.prime⟩
noncomputable def split : SplitData 90641 where
  t0 := Elkies28.K28R043.datum185.translatedRoot
  t1 := Elkies28.K28R043.datum186.translatedRoot
  t2 := Elkies28.K28R043.datum187.translatedRoot
  exponent := Elkies28.K28R043.datum185.exponent
  root0 := Elkies28.K28R043.datum185.root
  root1 := Elkies28.K28R043.datum186.root
  root2 := Elkies28.K28R043.datum187.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135126)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8802, by decide⟩ ⟨8803, by decide⟩ ⟨8804, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135126) = [(8802, 2), (8803, 2), (8804, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum185 ∈ Elkies28.K28C044.rawData := by simp [Elkies28.K28C044.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum186 ∈ Elkies28.K28C044.rawData := by simp [Elkies28.K28C044.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum187 ∈ Elkies28.K28C044.rawData := by simp [Elkies28.K28C044.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R043.datum185 (mem044 Elkies28.K28R043.datum185 hm0) ⟨8802, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R043.datum186 (mem044 Elkies28.K28R043.datum186 hm1) ⟨8803, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R043.datum187 (mem044 Elkies28.K28R043.datum187 hm2) ⟨8804, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135126

namespace Row135127
local instance : Fact (Nat.Prime 90821) := ⟨Elkies28.K28R043.datum192.prime⟩
noncomputable def split : SplitData 90821 where
  t0 := Elkies28.K28R043.datum192.translatedRoot
  t1 := Elkies28.K28R043.datum193.translatedRoot
  t2 := Elkies28.K28R043.datum194.translatedRoot
  exponent := Elkies28.K28R043.datum192.exponent
  root0 := Elkies28.K28R043.datum192.root
  root1 := Elkies28.K28R043.datum193.root
  root2 := Elkies28.K28R043.datum194.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135127)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8809, by decide⟩ ⟨8810, by decide⟩ ⟨8811, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135127) = [(8809, 2), (8810, 2), (8811, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum192 ∈ Elkies28.K28C044.rawData := by simp [Elkies28.K28C044.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum193 ∈ Elkies28.K28C044.rawData := by simp [Elkies28.K28C044.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum194 ∈ Elkies28.K28C044.rawData := by simp [Elkies28.K28C044.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R043.datum192 (mem044 Elkies28.K28R043.datum192 hm0) ⟨8809, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R043.datum193 (mem044 Elkies28.K28R043.datum193 hm1) ⟨8810, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R043.datum194 (mem044 Elkies28.K28R043.datum194 hm2) ⟨8811, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135127

namespace Row135128
local instance : Fact (Nat.Prime 90833) := ⟨Elkies28.K28R043.datum195.prime⟩
noncomputable def split : SplitData 90833 where
  t0 := Elkies28.K28R043.datum195.translatedRoot
  t1 := Elkies28.K28R043.datum196.translatedRoot
  t2 := Elkies28.K28R043.datum197.translatedRoot
  exponent := Elkies28.K28R043.datum195.exponent
  root0 := Elkies28.K28R043.datum195.root
  root1 := Elkies28.K28R043.datum196.root
  root2 := Elkies28.K28R043.datum197.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135128)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8812, by decide⟩ ⟨8813, by decide⟩ ⟨8814, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135128) = [(8812, 2), (8813, 2), (8814, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum195 ∈ Elkies28.K28C044.rawData := by simp [Elkies28.K28C044.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum196 ∈ Elkies28.K28C044.rawData := by simp [Elkies28.K28C044.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum197 ∈ Elkies28.K28C044.rawData := by simp [Elkies28.K28C044.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R043.datum195 (mem044 Elkies28.K28R043.datum195 hm0) ⟨8812, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R043.datum196 (mem044 Elkies28.K28R043.datum196 hm1) ⟨8813, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R043.datum197 (mem044 Elkies28.K28R043.datum197 hm2) ⟨8814, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135128

namespace Row135129
local instance : Fact (Nat.Prime 90971) := ⟨Elkies28.K28R044.datum007.prime⟩
noncomputable def split : SplitData 90971 where
  t0 := Elkies28.K28R044.datum007.translatedRoot
  t1 := Elkies28.K28R044.datum008.translatedRoot
  t2 := Elkies28.K28R044.datum009.translatedRoot
  exponent := Elkies28.K28R044.datum007.exponent
  root0 := Elkies28.K28R044.datum007.root
  root1 := Elkies28.K28R044.datum008.root
  root2 := Elkies28.K28R044.datum009.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135129)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8824, by decide⟩ ⟨8825, by decide⟩ ⟨8826, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135129) = [(8824, 2), (8825, 2), (8826, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum007 ∈ Elkies28.K28C044.rawData := by simp [Elkies28.K28C044.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum008 ∈ Elkies28.K28C044.rawData := by simp [Elkies28.K28C044.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum009 ∈ Elkies28.K28C044.rawData := by simp [Elkies28.K28C044.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R044.datum007 (mem044 Elkies28.K28R044.datum007 hm0) ⟨8824, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R044.datum008 (mem044 Elkies28.K28R044.datum008 hm1) ⟨8825, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R044.datum009 (mem044 Elkies28.K28R044.datum009 hm2) ⟨8826, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135129

namespace Row135130
local instance : Fact (Nat.Prime 91033) := ⟨Elkies28.K28R044.datum014.prime⟩
noncomputable def split : SplitData 91033 where
  t0 := Elkies28.K28R044.datum014.translatedRoot
  t1 := Elkies28.K28R044.datum015.translatedRoot
  t2 := Elkies28.K28R044.datum016.translatedRoot
  exponent := Elkies28.K28R044.datum014.exponent
  root0 := Elkies28.K28R044.datum014.root
  root1 := Elkies28.K28R044.datum015.root
  root2 := Elkies28.K28R044.datum016.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135130)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8831, by decide⟩ ⟨8832, by decide⟩ ⟨8833, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135130) = [(8831, 2), (8832, 2), (8833, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum014 ∈ Elkies28.K28C044.rawData := by simp [Elkies28.K28C044.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum015 ∈ Elkies28.K28C044.rawData := by simp [Elkies28.K28C044.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum016 ∈ Elkies28.K28C044.rawData := by simp [Elkies28.K28C044.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R044.datum014 (mem044 Elkies28.K28R044.datum014 hm0) ⟨8831, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R044.datum015 (mem044 Elkies28.K28R044.datum015 hm1) ⟨8832, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R044.datum016 (mem044 Elkies28.K28R044.datum016 hm2) ⟨8833, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135130

namespace Row135131
local instance : Fact (Nat.Prime 91127) := ⟨Elkies28.K28R044.datum021.prime⟩
noncomputable def split : SplitData 91127 where
  t0 := Elkies28.K28R044.datum021.translatedRoot
  t1 := Elkies28.K28R044.datum022.translatedRoot
  t2 := Elkies28.K28R044.datum023.translatedRoot
  exponent := Elkies28.K28R044.datum021.exponent
  root0 := Elkies28.K28R044.datum021.root
  root1 := Elkies28.K28R044.datum022.root
  root2 := Elkies28.K28R044.datum023.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135131)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8838, by decide⟩ ⟨8839, by decide⟩ ⟨8840, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135131) = [(8838, 2), (8839, 2), (8840, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum021 ∈ Elkies28.K28C044.rawData := by simp [Elkies28.K28C044.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum022 ∈ Elkies28.K28C044.rawData := by simp [Elkies28.K28C044.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum023 ∈ Elkies28.K28C044.rawData := by simp [Elkies28.K28C044.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R044.datum021 (mem044 Elkies28.K28R044.datum021 hm0) ⟨8838, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R044.datum022 (mem044 Elkies28.K28R044.datum022 hm1) ⟨8839, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R044.datum023 (mem044 Elkies28.K28R044.datum023 hm2) ⟨8840, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135131

namespace Row135132
local instance : Fact (Nat.Prime 91141) := ⟨Elkies28.K28R044.datum025.prime⟩
noncomputable def split : SplitData 91141 where
  t0 := Elkies28.K28R044.datum025.translatedRoot
  t1 := Elkies28.K28R044.datum026.translatedRoot
  t2 := Elkies28.K28R044.datum027.translatedRoot
  exponent := Elkies28.K28R044.datum025.exponent
  root0 := Elkies28.K28R044.datum025.root
  root1 := Elkies28.K28R044.datum026.root
  root2 := Elkies28.K28R044.datum027.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135132)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8842, by decide⟩ ⟨8843, by decide⟩ ⟨8844, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135132) = [(8842, 2), (8843, 2), (8844, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum025 ∈ Elkies28.K28C044.rawData := by simp [Elkies28.K28C044.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum026 ∈ Elkies28.K28C044.rawData := by simp [Elkies28.K28C044.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum027 ∈ Elkies28.K28C044.rawData := by simp [Elkies28.K28C044.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R044.datum025 (mem044 Elkies28.K28R044.datum025 hm0) ⟨8842, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R044.datum026 (mem044 Elkies28.K28R044.datum026 hm1) ⟨8843, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R044.datum027 (mem044 Elkies28.K28R044.datum027 hm2) ⟨8844, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135132

namespace Row135133
local instance : Fact (Nat.Prime 91229) := ⟨Elkies28.K28R044.datum033.prime⟩
noncomputable def split : SplitData 91229 where
  t0 := Elkies28.K28R044.datum033.translatedRoot
  t1 := Elkies28.K28R044.datum034.translatedRoot
  t2 := Elkies28.K28R044.datum035.translatedRoot
  exponent := Elkies28.K28R044.datum033.exponent
  root0 := Elkies28.K28R044.datum033.root
  root1 := Elkies28.K28R044.datum034.root
  root2 := Elkies28.K28R044.datum035.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135133)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8850, by decide⟩ ⟨8851, by decide⟩ ⟨8852, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135133) = [(8850, 2), (8851, 2), (8852, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum033 ∈ Elkies28.K28C044.rawData := by simp [Elkies28.K28C044.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum034 ∈ Elkies28.K28C044.rawData := by simp [Elkies28.K28C044.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum035 ∈ Elkies28.K28C044.rawData := by simp [Elkies28.K28C044.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R044.datum033 (mem044 Elkies28.K28R044.datum033 hm0) ⟨8850, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R044.datum034 (mem044 Elkies28.K28R044.datum034 hm1) ⟨8851, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R044.datum035 (mem044 Elkies28.K28R044.datum035 hm2) ⟨8852, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135133

namespace Row135134
local instance : Fact (Nat.Prime 91283) := ⟨Elkies28.K28R044.datum039.prime⟩
noncomputable def split : SplitData 91283 where
  t0 := Elkies28.K28R044.datum039.translatedRoot
  t1 := Elkies28.K28R044.datum040.translatedRoot
  t2 := Elkies28.K28R044.datum041.translatedRoot
  exponent := Elkies28.K28R044.datum039.exponent
  root0 := Elkies28.K28R044.datum039.root
  root1 := Elkies28.K28R044.datum040.root
  root2 := Elkies28.K28R044.datum041.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135134)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8856, by decide⟩ ⟨8857, by decide⟩ ⟨8858, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135134) = [(8856, 2), (8857, 2), (8858, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum039 ∈ Elkies28.K28C044.rawData := by simp [Elkies28.K28C044.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum040 ∈ Elkies28.K28C044.rawData := by simp [Elkies28.K28C044.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum041 ∈ Elkies28.K28C044.rawData := by simp [Elkies28.K28C044.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R044.datum039 (mem044 Elkies28.K28R044.datum039 hm0) ⟨8856, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R044.datum040 (mem044 Elkies28.K28R044.datum040 hm1) ⟨8857, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R044.datum041 (mem044 Elkies28.K28R044.datum041 hm2) ⟨8858, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135134

namespace Row135135
local instance : Fact (Nat.Prime 91367) := ⟨Elkies28.K28R044.datum045.prime⟩
noncomputable def split : SplitData 91367 where
  t0 := Elkies28.K28R044.datum045.translatedRoot
  t1 := Elkies28.K28R044.datum046.translatedRoot
  t2 := Elkies28.K28R044.datum047.translatedRoot
  exponent := Elkies28.K28R044.datum045.exponent
  root0 := Elkies28.K28R044.datum045.root
  root1 := Elkies28.K28R044.datum046.root
  root2 := Elkies28.K28R044.datum047.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135135)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8862, by decide⟩ ⟨8863, by decide⟩ ⟨8864, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135135) = [(8862, 2), (8863, 2), (8864, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum045 ∈ Elkies28.K28C044.rawData := by simp [Elkies28.K28C044.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum046 ∈ Elkies28.K28C044.rawData := by simp [Elkies28.K28C044.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum047 ∈ Elkies28.K28C044.rawData := by simp [Elkies28.K28C044.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R044.datum045 (mem044 Elkies28.K28R044.datum045 hm0) ⟨8862, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R044.datum046 (mem044 Elkies28.K28R044.datum046 hm1) ⟨8863, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R044.datum047 (mem044 Elkies28.K28R044.datum047 hm2) ⟨8864, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135135

namespace Row135136
local instance : Fact (Nat.Prime 91513) := ⟨Elkies28.K28R044.datum056.prime⟩
noncomputable def split : SplitData 91513 where
  t0 := Elkies28.K28R044.datum056.translatedRoot
  t1 := Elkies28.K28R044.datum057.translatedRoot
  t2 := Elkies28.K28R044.datum058.translatedRoot
  exponent := Elkies28.K28R044.datum056.exponent
  root0 := Elkies28.K28R044.datum056.root
  root1 := Elkies28.K28R044.datum057.root
  root2 := Elkies28.K28R044.datum058.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135136)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8873, by decide⟩ ⟨8874, by decide⟩ ⟨8875, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135136) = [(8873, 2), (8874, 2), (8875, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum056 ∈ Elkies28.K28C044.rawData := by simp [Elkies28.K28C044.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum057 ∈ Elkies28.K28C044.rawData := by simp [Elkies28.K28C044.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum058 ∈ Elkies28.K28C044.rawData := by simp [Elkies28.K28C044.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R044.datum056 (mem044 Elkies28.K28R044.datum056 hm0) ⟨8873, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R044.datum057 (mem044 Elkies28.K28R044.datum057 hm1) ⟨8874, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R044.datum058 (mem044 Elkies28.K28R044.datum058 hm2) ⟨8875, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135136

namespace Row135137
local instance : Fact (Nat.Prime 91573) := ⟨Elkies28.K28R044.datum061.prime⟩
noncomputable def split : SplitData 91573 where
  t0 := Elkies28.K28R044.datum061.translatedRoot
  t1 := Elkies28.K28R044.datum062.translatedRoot
  t2 := Elkies28.K28R044.datum063.translatedRoot
  exponent := Elkies28.K28R044.datum061.exponent
  root0 := Elkies28.K28R044.datum061.root
  root1 := Elkies28.K28R044.datum062.root
  root2 := Elkies28.K28R044.datum063.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135137)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8878, by decide⟩ ⟨8879, by decide⟩ ⟨8880, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135137) = [(8878, 2), (8879, 2), (8880, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum061 ∈ Elkies28.K28C044.rawData := by simp [Elkies28.K28C044.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum062 ∈ Elkies28.K28C044.rawData := by simp [Elkies28.K28C044.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum063 ∈ Elkies28.K28C044.rawData := by simp [Elkies28.K28C044.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R044.datum061 (mem044 Elkies28.K28R044.datum061 hm0) ⟨8878, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R044.datum062 (mem044 Elkies28.K28R044.datum062 hm1) ⟨8879, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R044.datum063 (mem044 Elkies28.K28R044.datum063 hm2) ⟨8880, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135137

namespace Row135138
local instance : Fact (Nat.Prime 91691) := ⟨Elkies28.K28R044.datum069.prime⟩
noncomputable def split : SplitData 91691 where
  t0 := Elkies28.K28R044.datum069.translatedRoot
  t1 := Elkies28.K28R044.datum070.translatedRoot
  t2 := Elkies28.K28R044.datum071.translatedRoot
  exponent := Elkies28.K28R044.datum069.exponent
  root0 := Elkies28.K28R044.datum069.root
  root1 := Elkies28.K28R044.datum070.root
  root2 := Elkies28.K28R044.datum071.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135138)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8886, by decide⟩ ⟨8887, by decide⟩ ⟨8888, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135138) = [(8886, 2), (8887, 2), (8888, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum069 ∈ Elkies28.K28C044.rawData := by simp [Elkies28.K28C044.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum070 ∈ Elkies28.K28C044.rawData := by simp [Elkies28.K28C044.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum071 ∈ Elkies28.K28C044.rawData := by simp [Elkies28.K28C044.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R044.datum069 (mem044 Elkies28.K28R044.datum069 hm0) ⟨8886, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R044.datum070 (mem044 Elkies28.K28R044.datum070 hm1) ⟨8887, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R044.datum071 (mem044 Elkies28.K28R044.datum071 hm2) ⟨8888, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135138

namespace Row135139
local instance : Fact (Nat.Prime 91823) := ⟨Elkies28.K28R044.datum080.prime⟩
noncomputable def split : SplitData 91823 where
  t0 := Elkies28.K28R044.datum080.translatedRoot
  t1 := Elkies28.K28R044.datum081.translatedRoot
  t2 := Elkies28.K28R044.datum082.translatedRoot
  exponent := Elkies28.K28R044.datum080.exponent
  root0 := Elkies28.K28R044.datum080.root
  root1 := Elkies28.K28R044.datum081.root
  root2 := Elkies28.K28R044.datum082.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135139)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8897, by decide⟩ ⟨8898, by decide⟩ ⟨8899, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135139) = [(8897, 2), (8898, 2), (8899, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum080 ∈ Elkies28.K28C044.rawData := by simp [Elkies28.K28C044.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum081 ∈ Elkies28.K28C044.rawData := by simp [Elkies28.K28C044.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum082 ∈ Elkies28.K28C044.rawData := by simp [Elkies28.K28C044.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R044.datum080 (mem044 Elkies28.K28R044.datum080 hm0) ⟨8897, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R044.datum081 (mem044 Elkies28.K28R044.datum081 hm1) ⟨8898, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R044.datum082 (mem044 Elkies28.K28R044.datum082 hm2) ⟨8899, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135139

namespace Row135140
local instance : Fact (Nat.Prime 91841) := ⟨Elkies28.K28R044.datum084.prime⟩
noncomputable def split : SplitData 91841 where
  t0 := Elkies28.K28R044.datum084.translatedRoot
  t1 := Elkies28.K28R044.datum085.translatedRoot
  t2 := Elkies28.K28R044.datum086.translatedRoot
  exponent := Elkies28.K28R044.datum084.exponent
  root0 := Elkies28.K28R044.datum084.root
  root1 := Elkies28.K28R044.datum085.root
  root2 := Elkies28.K28R044.datum086.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135140)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8901, by decide⟩ ⟨8902, by decide⟩ ⟨8903, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135140) = [(8901, 2), (8902, 2), (8903, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum084 ∈ Elkies28.K28C044.rawData := by simp [Elkies28.K28C044.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum085 ∈ Elkies28.K28C044.rawData := by simp [Elkies28.K28C044.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum086 ∈ Elkies28.K28C044.rawData := by simp [Elkies28.K28C044.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R044.datum084 (mem044 Elkies28.K28R044.datum084 hm0) ⟨8901, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R044.datum085 (mem044 Elkies28.K28R044.datum085 hm1) ⟨8902, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R044.datum086 (mem044 Elkies28.K28R044.datum086 hm2) ⟨8903, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135140

namespace Row135141
local instance : Fact (Nat.Prime 91967) := ⟨Elkies28.K28R044.datum094.prime⟩
noncomputable def split : SplitData 91967 where
  t0 := Elkies28.K28R044.datum094.translatedRoot
  t1 := Elkies28.K28R044.datum095.translatedRoot
  t2 := Elkies28.K28R044.datum096.translatedRoot
  exponent := Elkies28.K28R044.datum094.exponent
  root0 := Elkies28.K28R044.datum094.root
  root1 := Elkies28.K28R044.datum095.root
  root2 := Elkies28.K28R044.datum096.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135141)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8911, by decide⟩ ⟨8912, by decide⟩ ⟨8913, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135141) = [(8911, 2), (8912, 2), (8913, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum094 ∈ Elkies28.K28C044.rawData := by simp [Elkies28.K28C044.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum095 ∈ Elkies28.K28C044.rawData := by simp [Elkies28.K28C044.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum096 ∈ Elkies28.K28C044.rawData := by simp [Elkies28.K28C044.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R044.datum094 (mem044 Elkies28.K28R044.datum094 hm0) ⟨8911, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R044.datum095 (mem044 Elkies28.K28R044.datum095 hm1) ⟨8912, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R044.datum096 (mem044 Elkies28.K28R044.datum096 hm2) ⟨8913, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135141

namespace Row135142
local instance : Fact (Nat.Prime 92009) := ⟨Elkies28.K28R044.datum098.prime⟩
noncomputable def split : SplitData 92009 where
  t0 := Elkies28.K28R044.datum098.translatedRoot
  t1 := Elkies28.K28R044.datum099.translatedRoot
  t2 := Elkies28.K28R044.datum100.translatedRoot
  exponent := Elkies28.K28R044.datum098.exponent
  root0 := Elkies28.K28R044.datum098.root
  root1 := Elkies28.K28R044.datum099.root
  root2 := Elkies28.K28R044.datum100.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135142)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8915, by decide⟩ ⟨8916, by decide⟩ ⟨8917, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135142) = [(8915, 2), (8916, 2), (8917, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum098 ∈ Elkies28.K28C044.rawData := by simp [Elkies28.K28C044.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum099 ∈ Elkies28.K28C044.rawData := by simp [Elkies28.K28C044.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum100 ∈ Elkies28.K28C044.rawData := by simp [Elkies28.K28C044.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R044.datum098 (mem044 Elkies28.K28R044.datum098 hm0) ⟨8915, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R044.datum099 (mem044 Elkies28.K28R044.datum099 hm1) ⟨8916, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R044.datum100 (mem044 Elkies28.K28R044.datum100 hm2) ⟨8917, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135142

namespace Row135143
local instance : Fact (Nat.Prime 92269) := ⟨Elkies28.K28R044.datum117.prime⟩
noncomputable def split : SplitData 92269 where
  t0 := Elkies28.K28R044.datum117.translatedRoot
  t1 := Elkies28.K28R044.datum118.translatedRoot
  t2 := Elkies28.K28R044.datum119.translatedRoot
  exponent := Elkies28.K28R044.datum117.exponent
  root0 := Elkies28.K28R044.datum117.root
  root1 := Elkies28.K28R044.datum118.root
  root2 := Elkies28.K28R044.datum119.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135143)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8934, by decide⟩ ⟨8935, by decide⟩ ⟨8936, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135143) = [(8934, 2), (8935, 2), (8936, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum117 ∈ Elkies28.K28C044.rawData := by simp [Elkies28.K28C044.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum118 ∈ Elkies28.K28C044.rawData := by simp [Elkies28.K28C044.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum119 ∈ Elkies28.K28C044.rawData := by simp [Elkies28.K28C044.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R044.datum117 (mem044 Elkies28.K28R044.datum117 hm0) ⟨8934, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R044.datum118 (mem044 Elkies28.K28R044.datum118 hm1) ⟨8935, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R044.datum119 (mem044 Elkies28.K28R044.datum119 hm2) ⟨8936, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135143

namespace Row135144
local instance : Fact (Nat.Prime 92317) := ⟨Elkies28.K28R044.datum120.prime⟩
noncomputable def split : SplitData 92317 where
  t0 := Elkies28.K28R044.datum120.translatedRoot
  t1 := Elkies28.K28R044.datum121.translatedRoot
  t2 := Elkies28.K28R044.datum122.translatedRoot
  exponent := Elkies28.K28R044.datum120.exponent
  root0 := Elkies28.K28R044.datum120.root
  root1 := Elkies28.K28R044.datum121.root
  root2 := Elkies28.K28R044.datum122.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135144)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8937, by decide⟩ ⟨8938, by decide⟩ ⟨8939, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135144) = [(8937, 2), (8938, 2), (8939, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum120 ∈ Elkies28.K28C044.rawData := by simp [Elkies28.K28C044.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum121 ∈ Elkies28.K28C044.rawData := by simp [Elkies28.K28C044.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum122 ∈ Elkies28.K28C044.rawData := by simp [Elkies28.K28C044.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R044.datum120 (mem044 Elkies28.K28R044.datum120 hm0) ⟨8937, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R044.datum121 (mem044 Elkies28.K28R044.datum121 hm1) ⟨8938, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R044.datum122 (mem044 Elkies28.K28R044.datum122 hm2) ⟨8939, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135144

namespace Row135145
local instance : Fact (Nat.Prime 92333) := ⟨Elkies28.K28R044.datum123.prime⟩
noncomputable def split : SplitData 92333 where
  t0 := Elkies28.K28R044.datum123.translatedRoot
  t1 := Elkies28.K28R044.datum124.translatedRoot
  t2 := Elkies28.K28R044.datum125.translatedRoot
  exponent := Elkies28.K28R044.datum123.exponent
  root0 := Elkies28.K28R044.datum123.root
  root1 := Elkies28.K28R044.datum124.root
  root2 := Elkies28.K28R044.datum125.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135145)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8940, by decide⟩ ⟨8941, by decide⟩ ⟨8942, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135145) = [(8940, 2), (8941, 2), (8942, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum123 ∈ Elkies28.K28C044.rawData := by simp [Elkies28.K28C044.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum124 ∈ Elkies28.K28C044.rawData := by simp [Elkies28.K28C044.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum125 ∈ Elkies28.K28C044.rawData := by simp [Elkies28.K28C044.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R044.datum123 (mem044 Elkies28.K28R044.datum123 hm0) ⟨8940, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R044.datum124 (mem044 Elkies28.K28R044.datum124 hm1) ⟨8941, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R044.datum125 (mem044 Elkies28.K28R044.datum125 hm2) ⟨8942, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135145

namespace Row135146
local instance : Fact (Nat.Prime 92401) := ⟨Elkies28.K28R044.datum131.prime⟩
noncomputable def split : SplitData 92401 where
  t0 := Elkies28.K28R044.datum131.translatedRoot
  t1 := Elkies28.K28R044.datum132.translatedRoot
  t2 := Elkies28.K28R044.datum133.translatedRoot
  exponent := Elkies28.K28R044.datum131.exponent
  root0 := Elkies28.K28R044.datum131.root
  root1 := Elkies28.K28R044.datum132.root
  root2 := Elkies28.K28R044.datum133.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135146)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8948, by decide⟩ ⟨8949, by decide⟩ ⟨8950, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135146) = [(8948, 2), (8949, 2), (8950, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum131 ∈ Elkies28.K28C044.rawData := by simp [Elkies28.K28C044.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum132 ∈ Elkies28.K28C044.rawData := by simp [Elkies28.K28C044.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum133 ∈ Elkies28.K28C044.rawData := by simp [Elkies28.K28C044.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R044.datum131 (mem044 Elkies28.K28R044.datum131 hm0) ⟨8948, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R044.datum132 (mem044 Elkies28.K28R044.datum132 hm1) ⟨8949, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R044.datum133 (mem044 Elkies28.K28R044.datum133 hm2) ⟨8950, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135146

namespace Row135147
local instance : Fact (Nat.Prime 92581) := ⟨Elkies28.K28R044.datum145.prime⟩
noncomputable def split : SplitData 92581 where
  t0 := Elkies28.K28R044.datum145.translatedRoot
  t1 := Elkies28.K28R044.datum146.translatedRoot
  t2 := Elkies28.K28R044.datum147.translatedRoot
  exponent := Elkies28.K28R044.datum145.exponent
  root0 := Elkies28.K28R044.datum145.root
  root1 := Elkies28.K28R044.datum146.root
  root2 := Elkies28.K28R044.datum147.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135147)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8962, by decide⟩ ⟨8963, by decide⟩ ⟨8964, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135147) = [(8962, 2), (8963, 2), (8964, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum145 ∈ Elkies28.K28C044.rawData := by simp [Elkies28.K28C044.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum146 ∈ Elkies28.K28C044.rawData := by simp [Elkies28.K28C044.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum147 ∈ Elkies28.K28C044.rawData := by simp [Elkies28.K28C044.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R044.datum145 (mem044 Elkies28.K28R044.datum145 hm0) ⟨8962, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R044.datum146 (mem044 Elkies28.K28R044.datum146 hm1) ⟨8963, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R044.datum147 (mem044 Elkies28.K28R044.datum147 hm2) ⟨8964, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135147

def part000 : List (Fin 149155) := [rowFin 135048, rowFin 135049, rowFin 135050, rowFin 135051, rowFin 135052, rowFin 135053, rowFin 135054, rowFin 135055, rowFin 135056, rowFin 135057]

def part001 : List (Fin 149155) := [rowFin 135058, rowFin 135059, rowFin 135060, rowFin 135061, rowFin 135062, rowFin 135063, rowFin 135064, rowFin 135065, rowFin 135066, rowFin 135067]

def part002 : List (Fin 149155) := [rowFin 135068, rowFin 135069, rowFin 135070, rowFin 135071, rowFin 135072, rowFin 135073, rowFin 135074, rowFin 135075, rowFin 135076, rowFin 135077]

def part003 : List (Fin 149155) := [rowFin 135078, rowFin 135079, rowFin 135080, rowFin 135081, rowFin 135082, rowFin 135083, rowFin 135084, rowFin 135085, rowFin 135086, rowFin 135087]

def part004 : List (Fin 149155) := [rowFin 135088, rowFin 135089, rowFin 135090, rowFin 135091, rowFin 135092, rowFin 135093, rowFin 135094, rowFin 135095, rowFin 135096, rowFin 135097]

def part005 : List (Fin 149155) := [rowFin 135098, rowFin 135099, rowFin 135100, rowFin 135101, rowFin 135102, rowFin 135103, rowFin 135104, rowFin 135105, rowFin 135106, rowFin 135107]

def part006 : List (Fin 149155) := [rowFin 135108, rowFin 135109, rowFin 135110, rowFin 135111, rowFin 135112, rowFin 135113, rowFin 135114, rowFin 135115, rowFin 135116, rowFin 135117]

def part007 : List (Fin 149155) := [rowFin 135118, rowFin 135119, rowFin 135120, rowFin 135121, rowFin 135122, rowFin 135123, rowFin 135124, rowFin 135125, rowFin 135126, rowFin 135127]

def part008 : List (Fin 149155) := [rowFin 135128, rowFin 135129, rowFin 135130, rowFin 135131, rowFin 135132, rowFin 135133, rowFin 135134, rowFin 135135, rowFin 135136, rowFin 135137]

def part009 : List (Fin 149155) := [rowFin 135138, rowFin 135139, rowFin 135140, rowFin 135141, rowFin 135142, rowFin 135143, rowFin 135144, rowFin 135145, rowFin 135146, rowFin 135147]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135048.done (And.intro Row135049.done (And.intro Row135050.done (And.intro Row135051.done (And.intro Row135052.done (And.intro Row135053.done (And.intro Row135054.done (And.intro Row135055.done (And.intro Row135056.done (Row135057.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135058.done (And.intro Row135059.done (And.intro Row135060.done (And.intro Row135061.done (And.intro Row135062.done (And.intro Row135063.done (And.intro Row135064.done (And.intro Row135065.done (And.intro Row135066.done (Row135067.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135068.done (And.intro Row135069.done (And.intro Row135070.done (And.intro Row135071.done (And.intro Row135072.done (And.intro Row135073.done (And.intro Row135074.done (And.intro Row135075.done (And.intro Row135076.done (Row135077.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135078.done (And.intro Row135079.done (And.intro Row135080.done (And.intro Row135081.done (And.intro Row135082.done (And.intro Row135083.done (And.intro Row135084.done (And.intro Row135085.done (And.intro Row135086.done (Row135087.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135088.done (And.intro Row135089.done (And.intro Row135090.done (And.intro Row135091.done (And.intro Row135092.done (And.intro Row135093.done (And.intro Row135094.done (And.intro Row135095.done (And.intro Row135096.done (Row135097.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135098.done (And.intro Row135099.done (And.intro Row135100.done (And.intro Row135101.done (And.intro Row135102.done (And.intro Row135103.done (And.intro Row135104.done (And.intro Row135105.done (And.intro Row135106.done (Row135107.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135108.done (And.intro Row135109.done (And.intro Row135110.done (And.intro Row135111.done (And.intro Row135112.done (And.intro Row135113.done (And.intro Row135114.done (And.intro Row135115.done (And.intro Row135116.done (Row135117.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135118.done (And.intro Row135119.done (And.intro Row135120.done (And.intro Row135121.done (And.intro Row135122.done (And.intro Row135123.done (And.intro Row135124.done (And.intro Row135125.done (And.intro Row135126.done (Row135127.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135128.done (And.intro Row135129.done (And.intro Row135130.done (And.intro Row135131.done (And.intro Row135132.done (And.intro Row135133.done (And.intro Row135134.done (And.intro Row135135.done (And.intro Row135136.done (Row135137.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135138.done (And.intro Row135139.done (And.intro Row135140.done (And.intro Row135141.done (And.intro Row135142.done (And.intro Row135143.done (And.intro Row135144.done (And.intro Row135145.done (And.intro Row135146.done (Row135147.done)))))))))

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
end Elkies28.ScalarShards.G015
