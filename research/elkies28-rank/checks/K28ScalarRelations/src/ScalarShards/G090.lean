import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Z006

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G090
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem267 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C267.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N004.rawData,
    Elkies28.K28T00N033.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))

private lemma mem268 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C268.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N004.rawData,
    Elkies28.K28T00N033.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))

private lemma mem269 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C269.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N004.rawData,
    Elkies28.K28T00N033.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))

private lemma mem270 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C270.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N004.rawData,
    Elkies28.K28T00N033.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr h))))))))))))))))

namespace Row142548
local instance : Fact (Nat.Prime 660617) := ⟨Elkies28.K28Z006.datum023.prime⟩
noncomputable def split : SplitData 660617 where
  t0 := Elkies28.K28Z006.datum023.translatedRoot
  t1 := Elkies28.K28Z006.datum024.translatedRoot
  t2 := Elkies28.K28Z006.datum025.translatedRoot
  exponent := Elkies28.K28Z006.datum023.exponent
  root0 := Elkies28.K28Z006.datum023.root
  root1 := Elkies28.K28Z006.datum024.root
  root2 := Elkies28.K28Z006.datum025.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142548)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53440, by decide⟩ ⟨53441, by decide⟩ ⟨53442, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142548) = [(53440, 2), (53441, 2), (53442, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum023 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum024 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum025 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum023 (mem267 Elkies28.K28Z006.datum023 hm0) ⟨53440, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum024 (mem267 Elkies28.K28Z006.datum024 hm1) ⟨53441, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum025 (mem267 Elkies28.K28Z006.datum025 hm2) ⟨53442, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142548

namespace Row142549
local instance : Fact (Nat.Prime 660659) := ⟨Elkies28.K28Z006.datum028.prime⟩
noncomputable def split : SplitData 660659 where
  t0 := Elkies28.K28Z006.datum028.translatedRoot
  t1 := Elkies28.K28Z006.datum029.translatedRoot
  t2 := Elkies28.K28Z006.datum030.translatedRoot
  exponent := Elkies28.K28Z006.datum028.exponent
  root0 := Elkies28.K28Z006.datum028.root
  root1 := Elkies28.K28Z006.datum029.root
  root2 := Elkies28.K28Z006.datum030.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142549)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53445, by decide⟩ ⟨53446, by decide⟩ ⟨53447, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142549) = [(53445, 2), (53446, 2), (53447, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum028 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum029 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum030 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum028 (mem267 Elkies28.K28Z006.datum028 hm0) ⟨53445, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum029 (mem267 Elkies28.K28Z006.datum029 hm1) ⟨53446, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum030 (mem267 Elkies28.K28Z006.datum030 hm2) ⟨53447, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142549

namespace Row142550
local instance : Fact (Nat.Prime 660719) := ⟨Elkies28.K28Z006.datum032.prime⟩
noncomputable def split : SplitData 660719 where
  t0 := Elkies28.K28Z006.datum032.translatedRoot
  t1 := Elkies28.K28Z006.datum033.translatedRoot
  t2 := Elkies28.K28Z006.datum034.translatedRoot
  exponent := Elkies28.K28Z006.datum032.exponent
  root0 := Elkies28.K28Z006.datum032.root
  root1 := Elkies28.K28Z006.datum033.root
  root2 := Elkies28.K28Z006.datum034.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142550)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53449, by decide⟩ ⟨53450, by decide⟩ ⟨53451, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142550) = [(53449, 2), (53450, 2), (53451, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum032 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum033 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum034 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum032 (mem267 Elkies28.K28Z006.datum032 hm0) ⟨53449, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum033 (mem267 Elkies28.K28Z006.datum033 hm1) ⟨53450, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum034 (mem267 Elkies28.K28Z006.datum034 hm2) ⟨53451, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142550

namespace Row142551
local instance : Fact (Nat.Prime 660731) := ⟨Elkies28.K28Z006.datum035.prime⟩
noncomputable def split : SplitData 660731 where
  t0 := Elkies28.K28Z006.datum035.translatedRoot
  t1 := Elkies28.K28Z006.datum036.translatedRoot
  t2 := Elkies28.K28Z006.datum037.translatedRoot
  exponent := Elkies28.K28Z006.datum035.exponent
  root0 := Elkies28.K28Z006.datum035.root
  root1 := Elkies28.K28Z006.datum036.root
  root2 := Elkies28.K28Z006.datum037.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142551)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53452, by decide⟩ ⟨53453, by decide⟩ ⟨53454, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142551) = [(53452, 2), (53453, 2), (53454, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum035 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum036 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum037 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum035 (mem267 Elkies28.K28Z006.datum035 hm0) ⟨53452, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum036 (mem267 Elkies28.K28Z006.datum036 hm1) ⟨53453, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum037 (mem267 Elkies28.K28Z006.datum037 hm2) ⟨53454, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142551

namespace Row142552
local instance : Fact (Nat.Prime 660787) := ⟨Elkies28.K28Z006.datum038.prime⟩
noncomputable def split : SplitData 660787 where
  t0 := Elkies28.K28Z006.datum038.translatedRoot
  t1 := Elkies28.K28Z006.datum039.translatedRoot
  t2 := Elkies28.K28Z006.datum040.translatedRoot
  exponent := Elkies28.K28Z006.datum038.exponent
  root0 := Elkies28.K28Z006.datum038.root
  root1 := Elkies28.K28Z006.datum039.root
  root2 := Elkies28.K28Z006.datum040.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142552)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53455, by decide⟩ ⟨53456, by decide⟩ ⟨53457, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142552) = [(53455, 2), (53456, 2), (53457, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum038 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum039 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum040 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum038 (mem267 Elkies28.K28Z006.datum038 hm0) ⟨53455, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum039 (mem267 Elkies28.K28Z006.datum039 hm1) ⟨53456, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum040 (mem267 Elkies28.K28Z006.datum040 hm2) ⟨53457, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142552

namespace Row142553
local instance : Fact (Nat.Prime 660799) := ⟨Elkies28.K28Z006.datum041.prime⟩
noncomputable def split : SplitData 660799 where
  t0 := Elkies28.K28Z006.datum041.translatedRoot
  t1 := Elkies28.K28Z006.datum042.translatedRoot
  t2 := Elkies28.K28Z006.datum043.translatedRoot
  exponent := Elkies28.K28Z006.datum041.exponent
  root0 := Elkies28.K28Z006.datum041.root
  root1 := Elkies28.K28Z006.datum042.root
  root2 := Elkies28.K28Z006.datum043.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142553)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53458, by decide⟩ ⟨53459, by decide⟩ ⟨53460, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142553) = [(53458, 2), (53459, 2), (53460, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum041 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum042 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum043 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum041 (mem267 Elkies28.K28Z006.datum041 hm0) ⟨53458, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum042 (mem267 Elkies28.K28Z006.datum042 hm1) ⟨53459, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum043 (mem267 Elkies28.K28Z006.datum043 hm2) ⟨53460, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142553

namespace Row142554
local instance : Fact (Nat.Prime 660817) := ⟨Elkies28.K28Z006.datum046.prime⟩
noncomputable def split : SplitData 660817 where
  t0 := Elkies28.K28Z006.datum046.translatedRoot
  t1 := Elkies28.K28Z006.datum047.translatedRoot
  t2 := Elkies28.K28Z006.datum048.translatedRoot
  exponent := Elkies28.K28Z006.datum046.exponent
  root0 := Elkies28.K28Z006.datum046.root
  root1 := Elkies28.K28Z006.datum047.root
  root2 := Elkies28.K28Z006.datum048.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142554)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53463, by decide⟩ ⟨53464, by decide⟩ ⟨53465, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142554) = [(53463, 2), (53464, 2), (53465, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum046 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum047 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum048 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum046 (mem267 Elkies28.K28Z006.datum046 hm0) ⟨53463, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum047 (mem267 Elkies28.K28Z006.datum047 hm1) ⟨53464, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum048 (mem267 Elkies28.K28Z006.datum048 hm2) ⟨53465, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142554

namespace Row142555
local instance : Fact (Nat.Prime 660973) := ⟨Elkies28.K28Z006.datum057.prime⟩
noncomputable def split : SplitData 660973 where
  t0 := Elkies28.K28Z006.datum057.translatedRoot
  t1 := Elkies28.K28Z006.datum058.translatedRoot
  t2 := Elkies28.K28Z006.datum059.translatedRoot
  exponent := Elkies28.K28Z006.datum057.exponent
  root0 := Elkies28.K28Z006.datum057.root
  root1 := Elkies28.K28Z006.datum058.root
  root2 := Elkies28.K28Z006.datum059.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142555)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53474, by decide⟩ ⟨53475, by decide⟩ ⟨53476, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142555) = [(53474, 2), (53475, 2), (53476, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum057 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum058 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum059 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum057 (mem267 Elkies28.K28Z006.datum057 hm0) ⟨53474, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum058 (mem267 Elkies28.K28Z006.datum058 hm1) ⟨53475, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum059 (mem267 Elkies28.K28Z006.datum059 hm2) ⟨53476, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142555

namespace Row142556
local instance : Fact (Nat.Prime 661019) := ⟨Elkies28.K28Z006.datum062.prime⟩
noncomputable def split : SplitData 661019 where
  t0 := Elkies28.K28Z006.datum062.translatedRoot
  t1 := Elkies28.K28Z006.datum063.translatedRoot
  t2 := Elkies28.K28Z006.datum064.translatedRoot
  exponent := Elkies28.K28Z006.datum062.exponent
  root0 := Elkies28.K28Z006.datum062.root
  root1 := Elkies28.K28Z006.datum063.root
  root2 := Elkies28.K28Z006.datum064.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142556)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53479, by decide⟩ ⟨53480, by decide⟩ ⟨53481, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142556) = [(53479, 2), (53480, 2), (53481, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum062 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum063 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum064 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum062 (mem267 Elkies28.K28Z006.datum062 hm0) ⟨53479, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum063 (mem267 Elkies28.K28Z006.datum063 hm1) ⟨53480, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum064 (mem267 Elkies28.K28Z006.datum064 hm2) ⟨53481, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142556

namespace Row142557
local instance : Fact (Nat.Prime 661103) := ⟨Elkies28.K28Z006.datum069.prime⟩
noncomputable def split : SplitData 661103 where
  t0 := Elkies28.K28Z006.datum069.translatedRoot
  t1 := Elkies28.K28Z006.datum070.translatedRoot
  t2 := Elkies28.K28Z006.datum071.translatedRoot
  exponent := Elkies28.K28Z006.datum069.exponent
  root0 := Elkies28.K28Z006.datum069.root
  root1 := Elkies28.K28Z006.datum070.root
  root2 := Elkies28.K28Z006.datum071.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142557)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53486, by decide⟩ ⟨53487, by decide⟩ ⟨53488, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142557) = [(53486, 2), (53487, 2), (53488, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum069 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum070 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum071 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum069 (mem267 Elkies28.K28Z006.datum069 hm0) ⟨53486, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum070 (mem267 Elkies28.K28Z006.datum070 hm1) ⟨53487, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum071 (mem267 Elkies28.K28Z006.datum071 hm2) ⟨53488, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142557

namespace Row142558
local instance : Fact (Nat.Prime 661121) := ⟨Elkies28.K28Z006.datum074.prime⟩
noncomputable def split : SplitData 661121 where
  t0 := Elkies28.K28Z006.datum074.translatedRoot
  t1 := Elkies28.K28Z006.datum075.translatedRoot
  t2 := Elkies28.K28Z006.datum076.translatedRoot
  exponent := Elkies28.K28Z006.datum074.exponent
  root0 := Elkies28.K28Z006.datum074.root
  root1 := Elkies28.K28Z006.datum075.root
  root2 := Elkies28.K28Z006.datum076.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142558)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53491, by decide⟩ ⟨53492, by decide⟩ ⟨53493, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142558) = [(53491, 2), (53492, 2), (53493, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum074 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum075 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum076 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum074 (mem267 Elkies28.K28Z006.datum074 hm0) ⟨53491, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum075 (mem267 Elkies28.K28Z006.datum075 hm1) ⟨53492, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum076 (mem267 Elkies28.K28Z006.datum076 hm2) ⟨53493, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142558

namespace Row142559
local instance : Fact (Nat.Prime 661327) := ⟨Elkies28.K28Z006.datum086.prime⟩
noncomputable def split : SplitData 661327 where
  t0 := Elkies28.K28Z006.datum086.translatedRoot
  t1 := Elkies28.K28Z006.datum087.translatedRoot
  t2 := Elkies28.K28Z006.datum088.translatedRoot
  exponent := Elkies28.K28Z006.datum086.exponent
  root0 := Elkies28.K28Z006.datum086.root
  root1 := Elkies28.K28Z006.datum087.root
  root2 := Elkies28.K28Z006.datum088.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142559)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53503, by decide⟩ ⟨53504, by decide⟩ ⟨53505, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142559) = [(53503, 2), (53504, 2), (53505, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum086 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum087 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum088 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum086 (mem267 Elkies28.K28Z006.datum086 hm0) ⟨53503, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum087 (mem267 Elkies28.K28Z006.datum087 hm1) ⟨53504, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum088 (mem267 Elkies28.K28Z006.datum088 hm2) ⟨53505, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142559

namespace Row142560
local instance : Fact (Nat.Prime 661373) := ⟨Elkies28.K28Z006.datum090.prime⟩
noncomputable def split : SplitData 661373 where
  t0 := Elkies28.K28Z006.datum090.translatedRoot
  t1 := Elkies28.K28Z006.datum091.translatedRoot
  t2 := Elkies28.K28Z006.datum092.translatedRoot
  exponent := Elkies28.K28Z006.datum090.exponent
  root0 := Elkies28.K28Z006.datum090.root
  root1 := Elkies28.K28Z006.datum091.root
  root2 := Elkies28.K28Z006.datum092.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142560)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53507, by decide⟩ ⟨53508, by decide⟩ ⟨53509, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142560) = [(53507, 2), (53508, 2), (53509, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum090 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum091 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum092 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum090 (mem267 Elkies28.K28Z006.datum090 hm0) ⟨53507, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum091 (mem267 Elkies28.K28Z006.datum091 hm1) ⟨53508, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum092 (mem267 Elkies28.K28Z006.datum092 hm2) ⟨53509, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142560

namespace Row142561
local instance : Fact (Nat.Prime 661417) := ⟨Elkies28.K28Z006.datum094.prime⟩
noncomputable def split : SplitData 661417 where
  t0 := Elkies28.K28Z006.datum094.translatedRoot
  t1 := Elkies28.K28Z006.datum095.translatedRoot
  t2 := Elkies28.K28Z006.datum096.translatedRoot
  exponent := Elkies28.K28Z006.datum094.exponent
  root0 := Elkies28.K28Z006.datum094.root
  root1 := Elkies28.K28Z006.datum095.root
  root2 := Elkies28.K28Z006.datum096.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142561)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53511, by decide⟩ ⟨53512, by decide⟩ ⟨53513, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142561) = [(53511, 2), (53512, 2), (53513, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum094 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum095 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum096 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum094 (mem267 Elkies28.K28Z006.datum094 hm0) ⟨53511, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum095 (mem267 Elkies28.K28Z006.datum095 hm1) ⟨53512, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum096 (mem267 Elkies28.K28Z006.datum096 hm2) ⟨53513, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142561

namespace Row142562
local instance : Fact (Nat.Prime 661481) := ⟨Elkies28.K28Z006.datum099.prime⟩
noncomputable def split : SplitData 661481 where
  t0 := Elkies28.K28Z006.datum099.translatedRoot
  t1 := Elkies28.K28Z006.datum100.translatedRoot
  t2 := Elkies28.K28Z006.datum101.translatedRoot
  exponent := Elkies28.K28Z006.datum099.exponent
  root0 := Elkies28.K28Z006.datum099.root
  root1 := Elkies28.K28Z006.datum100.root
  root2 := Elkies28.K28Z006.datum101.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142562)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53516, by decide⟩ ⟨53517, by decide⟩ ⟨53518, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142562) = [(53516, 2), (53517, 2), (53518, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum099 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum100 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum101 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum099 (mem267 Elkies28.K28Z006.datum099 hm0) ⟨53516, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum100 (mem267 Elkies28.K28Z006.datum100 hm1) ⟨53517, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum101 (mem267 Elkies28.K28Z006.datum101 hm2) ⟨53518, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142562

namespace Row142563
local instance : Fact (Nat.Prime 661513) := ⟨Elkies28.K28Z006.datum103.prime⟩
noncomputable def split : SplitData 661513 where
  t0 := Elkies28.K28Z006.datum103.translatedRoot
  t1 := Elkies28.K28Z006.datum104.translatedRoot
  t2 := Elkies28.K28Z006.datum105.translatedRoot
  exponent := Elkies28.K28Z006.datum103.exponent
  root0 := Elkies28.K28Z006.datum103.root
  root1 := Elkies28.K28Z006.datum104.root
  root2 := Elkies28.K28Z006.datum105.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142563)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53520, by decide⟩ ⟨53521, by decide⟩ ⟨53522, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142563) = [(53520, 2), (53521, 2), (53522, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum103 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum104 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum105 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum103 (mem267 Elkies28.K28Z006.datum103 hm0) ⟨53520, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum104 (mem267 Elkies28.K28Z006.datum104 hm1) ⟨53521, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum105 (mem267 Elkies28.K28Z006.datum105 hm2) ⟨53522, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142563

namespace Row142564
local instance : Fact (Nat.Prime 661541) := ⟨Elkies28.K28Z006.datum107.prime⟩
noncomputable def split : SplitData 661541 where
  t0 := Elkies28.K28Z006.datum107.translatedRoot
  t1 := Elkies28.K28Z006.datum108.translatedRoot
  t2 := Elkies28.K28Z006.datum109.translatedRoot
  exponent := Elkies28.K28Z006.datum107.exponent
  root0 := Elkies28.K28Z006.datum107.root
  root1 := Elkies28.K28Z006.datum108.root
  root2 := Elkies28.K28Z006.datum109.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142564)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53524, by decide⟩ ⟨53525, by decide⟩ ⟨53526, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142564) = [(53524, 2), (53525, 2), (53526, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum107 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum108 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum109 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum107 (mem267 Elkies28.K28Z006.datum107 hm0) ⟨53524, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum108 (mem267 Elkies28.K28Z006.datum108 hm1) ⟨53525, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum109 (mem267 Elkies28.K28Z006.datum109 hm2) ⟨53526, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142564

namespace Row142565
local instance : Fact (Nat.Prime 661603) := ⟨Elkies28.K28Z006.datum111.prime⟩
noncomputable def split : SplitData 661603 where
  t0 := Elkies28.K28Z006.datum111.translatedRoot
  t1 := Elkies28.K28Z006.datum112.translatedRoot
  t2 := Elkies28.K28Z006.datum113.translatedRoot
  exponent := Elkies28.K28Z006.datum111.exponent
  root0 := Elkies28.K28Z006.datum111.root
  root1 := Elkies28.K28Z006.datum112.root
  root2 := Elkies28.K28Z006.datum113.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142565)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53528, by decide⟩ ⟨53529, by decide⟩ ⟨53530, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142565) = [(53528, 2), (53529, 2), (53530, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum111 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum112 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum113 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum111 (mem267 Elkies28.K28Z006.datum111 hm0) ⟨53528, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum112 (mem267 Elkies28.K28Z006.datum112 hm1) ⟨53529, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum113 (mem267 Elkies28.K28Z006.datum113 hm2) ⟨53530, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142565

namespace Row142566
local instance : Fact (Nat.Prime 661613) := ⟨Elkies28.K28Z006.datum114.prime⟩
noncomputable def split : SplitData 661613 where
  t0 := Elkies28.K28Z006.datum114.translatedRoot
  t1 := Elkies28.K28Z006.datum115.translatedRoot
  t2 := Elkies28.K28Z006.datum116.translatedRoot
  exponent := Elkies28.K28Z006.datum114.exponent
  root0 := Elkies28.K28Z006.datum114.root
  root1 := Elkies28.K28Z006.datum115.root
  root2 := Elkies28.K28Z006.datum116.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142566)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53531, by decide⟩ ⟨53532, by decide⟩ ⟨53533, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142566) = [(53531, 2), (53532, 2), (53533, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum114 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum115 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum116 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum114 (mem267 Elkies28.K28Z006.datum114 hm0) ⟨53531, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum115 (mem267 Elkies28.K28Z006.datum115 hm1) ⟨53532, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum116 (mem267 Elkies28.K28Z006.datum116 hm2) ⟨53533, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142566

namespace Row142567
local instance : Fact (Nat.Prime 661621) := ⟨Elkies28.K28Z006.datum117.prime⟩
noncomputable def split : SplitData 661621 where
  t0 := Elkies28.K28Z006.datum117.translatedRoot
  t1 := Elkies28.K28Z006.datum118.translatedRoot
  t2 := Elkies28.K28Z006.datum119.translatedRoot
  exponent := Elkies28.K28Z006.datum117.exponent
  root0 := Elkies28.K28Z006.datum117.root
  root1 := Elkies28.K28Z006.datum118.root
  root2 := Elkies28.K28Z006.datum119.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142567)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53534, by decide⟩ ⟨53535, by decide⟩ ⟨53536, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142567) = [(53534, 2), (53535, 2), (53536, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum117 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum118 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum119 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum117 (mem267 Elkies28.K28Z006.datum117 hm0) ⟨53534, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum118 (mem267 Elkies28.K28Z006.datum118 hm1) ⟨53535, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum119 (mem267 Elkies28.K28Z006.datum119 hm2) ⟨53536, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142567

namespace Row142568
local instance : Fact (Nat.Prime 661673) := ⟨Elkies28.K28Z006.datum121.prime⟩
noncomputable def split : SplitData 661673 where
  t0 := Elkies28.K28Z006.datum121.translatedRoot
  t1 := Elkies28.K28Z006.datum122.translatedRoot
  t2 := Elkies28.K28Z006.datum123.translatedRoot
  exponent := Elkies28.K28Z006.datum121.exponent
  root0 := Elkies28.K28Z006.datum121.root
  root1 := Elkies28.K28Z006.datum122.root
  root2 := Elkies28.K28Z006.datum123.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142568)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53538, by decide⟩ ⟨53539, by decide⟩ ⟨53540, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142568) = [(53538, 2), (53539, 2), (53540, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum121 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum122 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum123 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum121 (mem267 Elkies28.K28Z006.datum121 hm0) ⟨53538, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum122 (mem267 Elkies28.K28Z006.datum122 hm1) ⟨53539, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum123 (mem267 Elkies28.K28Z006.datum123 hm2) ⟨53540, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142568

namespace Row142569
local instance : Fact (Nat.Prime 661679) := ⟨Elkies28.K28Z006.datum124.prime⟩
noncomputable def split : SplitData 661679 where
  t0 := Elkies28.K28Z006.datum124.translatedRoot
  t1 := Elkies28.K28Z006.datum125.translatedRoot
  t2 := Elkies28.K28Z006.datum126.translatedRoot
  exponent := Elkies28.K28Z006.datum124.exponent
  root0 := Elkies28.K28Z006.datum124.root
  root1 := Elkies28.K28Z006.datum125.root
  root2 := Elkies28.K28Z006.datum126.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142569)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53541, by decide⟩ ⟨53542, by decide⟩ ⟨53543, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142569) = [(53541, 2), (53542, 2), (53543, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum124 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum125 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum126 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum124 (mem267 Elkies28.K28Z006.datum124 hm0) ⟨53541, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum125 (mem267 Elkies28.K28Z006.datum125 hm1) ⟨53542, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum126 (mem267 Elkies28.K28Z006.datum126 hm2) ⟨53543, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142569

namespace Row142570
local instance : Fact (Nat.Prime 661823) := ⟨Elkies28.K28Z006.datum132.prime⟩
noncomputable def split : SplitData 661823 where
  t0 := Elkies28.K28Z006.datum132.translatedRoot
  t1 := Elkies28.K28Z006.datum133.translatedRoot
  t2 := Elkies28.K28Z006.datum134.translatedRoot
  exponent := Elkies28.K28Z006.datum132.exponent
  root0 := Elkies28.K28Z006.datum132.root
  root1 := Elkies28.K28Z006.datum133.root
  root2 := Elkies28.K28Z006.datum134.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142570)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53549, by decide⟩ ⟨53550, by decide⟩ ⟨53551, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142570) = [(53549, 2), (53550, 2), (53551, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum132 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum133 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum134 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum132 (mem267 Elkies28.K28Z006.datum132 hm0) ⟨53549, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum133 (mem267 Elkies28.K28Z006.datum133 hm1) ⟨53550, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum134 (mem267 Elkies28.K28Z006.datum134 hm2) ⟨53551, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142570

namespace Row142571
local instance : Fact (Nat.Prime 661909) := ⟨Elkies28.K28Z006.datum141.prime⟩
noncomputable def split : SplitData 661909 where
  t0 := Elkies28.K28Z006.datum141.translatedRoot
  t1 := Elkies28.K28Z006.datum142.translatedRoot
  t2 := Elkies28.K28Z006.datum143.translatedRoot
  exponent := Elkies28.K28Z006.datum141.exponent
  root0 := Elkies28.K28Z006.datum141.root
  root1 := Elkies28.K28Z006.datum142.root
  root2 := Elkies28.K28Z006.datum143.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142571)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53558, by decide⟩ ⟨53559, by decide⟩ ⟨53560, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142571) = [(53558, 2), (53559, 2), (53560, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum141 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum142 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum143 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum141 (mem267 Elkies28.K28Z006.datum141 hm0) ⟨53558, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum142 (mem267 Elkies28.K28Z006.datum142 hm1) ⟨53559, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum143 (mem267 Elkies28.K28Z006.datum143 hm2) ⟨53560, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142571

namespace Row142572
local instance : Fact (Nat.Prime 662029) := ⟨Elkies28.K28Z006.datum150.prime⟩
noncomputable def split : SplitData 662029 where
  t0 := Elkies28.K28Z006.datum150.translatedRoot
  t1 := Elkies28.K28Z006.datum151.translatedRoot
  t2 := Elkies28.K28Z006.datum152.translatedRoot
  exponent := Elkies28.K28Z006.datum150.exponent
  root0 := Elkies28.K28Z006.datum150.root
  root1 := Elkies28.K28Z006.datum151.root
  root2 := Elkies28.K28Z006.datum152.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142572)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53567, by decide⟩ ⟨53568, by decide⟩ ⟨53569, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142572) = [(53567, 2), (53568, 2), (53569, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum150 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum151 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum152 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum150 (mem267 Elkies28.K28Z006.datum150 hm0) ⟨53567, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum151 (mem267 Elkies28.K28Z006.datum151 hm1) ⟨53568, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum152 (mem267 Elkies28.K28Z006.datum152 hm2) ⟨53569, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142572

namespace Row142573
local instance : Fact (Nat.Prime 662107) := ⟨Elkies28.K28Z006.datum156.prime⟩
noncomputable def split : SplitData 662107 where
  t0 := Elkies28.K28Z006.datum156.translatedRoot
  t1 := Elkies28.K28Z006.datum157.translatedRoot
  t2 := Elkies28.K28Z006.datum158.translatedRoot
  exponent := Elkies28.K28Z006.datum156.exponent
  root0 := Elkies28.K28Z006.datum156.root
  root1 := Elkies28.K28Z006.datum157.root
  root2 := Elkies28.K28Z006.datum158.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142573)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53573, by decide⟩ ⟨53574, by decide⟩ ⟨53575, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142573) = [(53573, 2), (53574, 2), (53575, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum156 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum157 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum158 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum156 (mem267 Elkies28.K28Z006.datum156 hm0) ⟨53573, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum157 (mem267 Elkies28.K28Z006.datum157 hm1) ⟨53574, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum158 (mem267 Elkies28.K28Z006.datum158 hm2) ⟨53575, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142573

namespace Row142574
local instance : Fact (Nat.Prime 662287) := ⟨Elkies28.K28Z006.datum166.prime⟩
noncomputable def split : SplitData 662287 where
  t0 := Elkies28.K28Z006.datum166.translatedRoot
  t1 := Elkies28.K28Z006.datum167.translatedRoot
  t2 := Elkies28.K28Z006.datum168.translatedRoot
  exponent := Elkies28.K28Z006.datum166.exponent
  root0 := Elkies28.K28Z006.datum166.root
  root1 := Elkies28.K28Z006.datum167.root
  root2 := Elkies28.K28Z006.datum168.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142574)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53583, by decide⟩ ⟨53584, by decide⟩ ⟨53585, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142574) = [(53583, 2), (53584, 2), (53585, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum166 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum167 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum168 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum166 (mem267 Elkies28.K28Z006.datum166 hm0) ⟨53583, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum167 (mem267 Elkies28.K28Z006.datum167 hm1) ⟨53584, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum168 (mem267 Elkies28.K28Z006.datum168 hm2) ⟨53585, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142574

namespace Row142575
local instance : Fact (Nat.Prime 662327) := ⟨Elkies28.K28Z006.datum170.prime⟩
noncomputable def split : SplitData 662327 where
  t0 := Elkies28.K28Z006.datum170.translatedRoot
  t1 := Elkies28.K28Z006.datum171.translatedRoot
  t2 := Elkies28.K28Z006.datum172.translatedRoot
  exponent := Elkies28.K28Z006.datum170.exponent
  root0 := Elkies28.K28Z006.datum170.root
  root1 := Elkies28.K28Z006.datum171.root
  root2 := Elkies28.K28Z006.datum172.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142575)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53587, by decide⟩ ⟨53588, by decide⟩ ⟨53589, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142575) = [(53587, 2), (53588, 2), (53589, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum170 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum171 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum172 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum170 (mem267 Elkies28.K28Z006.datum170 hm0) ⟨53587, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum171 (mem267 Elkies28.K28Z006.datum171 hm1) ⟨53588, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum172 (mem267 Elkies28.K28Z006.datum172 hm2) ⟨53589, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142575

namespace Row142576
local instance : Fact (Nat.Prime 662369) := ⟨Elkies28.K28Z006.datum177.prime⟩
noncomputable def split : SplitData 662369 where
  t0 := Elkies28.K28Z006.datum177.translatedRoot
  t1 := Elkies28.K28Z006.datum178.translatedRoot
  t2 := Elkies28.K28Z006.datum179.translatedRoot
  exponent := Elkies28.K28Z006.datum177.exponent
  root0 := Elkies28.K28Z006.datum177.root
  root1 := Elkies28.K28Z006.datum178.root
  root2 := Elkies28.K28Z006.datum179.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142576)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53594, by decide⟩ ⟨53595, by decide⟩ ⟨53596, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142576) = [(53594, 2), (53595, 2), (53596, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum177 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum178 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum179 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum177 (mem267 Elkies28.K28Z006.datum177 hm0) ⟨53594, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum178 (mem267 Elkies28.K28Z006.datum178 hm1) ⟨53595, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum179 (mem267 Elkies28.K28Z006.datum179 hm2) ⟨53596, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142576

namespace Row142577
local instance : Fact (Nat.Prime 662527) := ⟨Elkies28.K28Z006.datum185.prime⟩
noncomputable def split : SplitData 662527 where
  t0 := Elkies28.K28Z006.datum185.translatedRoot
  t1 := Elkies28.K28Z006.datum186.translatedRoot
  t2 := Elkies28.K28Z006.datum187.translatedRoot
  exponent := Elkies28.K28Z006.datum185.exponent
  root0 := Elkies28.K28Z006.datum185.root
  root1 := Elkies28.K28Z006.datum186.root
  root2 := Elkies28.K28Z006.datum187.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142577)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53602, by decide⟩ ⟨53603, by decide⟩ ⟨53604, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142577) = [(53602, 2), (53603, 2), (53604, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum185 ∈ Elkies28.K28C268.rawData := by simp [Elkies28.K28C268.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum186 ∈ Elkies28.K28C268.rawData := by simp [Elkies28.K28C268.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum187 ∈ Elkies28.K28C268.rawData := by simp [Elkies28.K28C268.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum185 (mem268 Elkies28.K28Z006.datum185 hm0) ⟨53602, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum186 (mem268 Elkies28.K28Z006.datum186 hm1) ⟨53603, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum187 (mem268 Elkies28.K28Z006.datum187 hm2) ⟨53604, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142577

namespace Row142578
local instance : Fact (Nat.Prime 662671) := ⟨Elkies28.K28Z006.datum194.prime⟩
noncomputable def split : SplitData 662671 where
  t0 := Elkies28.K28Z006.datum194.translatedRoot
  t1 := Elkies28.K28Z006.datum195.translatedRoot
  t2 := Elkies28.K28Z006.datum196.translatedRoot
  exponent := Elkies28.K28Z006.datum194.exponent
  root0 := Elkies28.K28Z006.datum194.root
  root1 := Elkies28.K28Z006.datum195.root
  root2 := Elkies28.K28Z006.datum196.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142578)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53611, by decide⟩ ⟨53612, by decide⟩ ⟨53613, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142578) = [(53611, 2), (53612, 2), (53613, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum194 ∈ Elkies28.K28C268.rawData := by simp [Elkies28.K28C268.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum195 ∈ Elkies28.K28C268.rawData := by simp [Elkies28.K28C268.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum196 ∈ Elkies28.K28C268.rawData := by simp [Elkies28.K28C268.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum194 (mem268 Elkies28.K28Z006.datum194 hm0) ⟨53611, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum195 (mem268 Elkies28.K28Z006.datum195 hm1) ⟨53612, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum196 (mem268 Elkies28.K28Z006.datum196 hm2) ⟨53613, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142578

namespace Row142579
local instance : Fact (Nat.Prime 662681) := ⟨Elkies28.K28Z006.datum197.prime⟩
noncomputable def split : SplitData 662681 where
  t0 := Elkies28.K28Z006.datum197.translatedRoot
  t1 := Elkies28.K28Z006.datum198.translatedRoot
  t2 := Elkies28.K28Z006.datum199.translatedRoot
  exponent := Elkies28.K28Z006.datum197.exponent
  root0 := Elkies28.K28Z006.datum197.root
  root1 := Elkies28.K28Z006.datum198.root
  root2 := Elkies28.K28Z006.datum199.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142579)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53614, by decide⟩ ⟨53615, by decide⟩ ⟨53616, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142579) = [(53614, 2), (53615, 2), (53616, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum197 ∈ Elkies28.K28C268.rawData := by simp [Elkies28.K28C268.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum198 ∈ Elkies28.K28C268.rawData := by simp [Elkies28.K28C268.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum199 ∈ Elkies28.K28C268.rawData := by simp [Elkies28.K28C268.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum197 (mem268 Elkies28.K28Z006.datum197 hm0) ⟨53614, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum198 (mem268 Elkies28.K28Z006.datum198 hm1) ⟨53615, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum199 (mem268 Elkies28.K28Z006.datum199 hm2) ⟨53616, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142579

namespace Row142580
local instance : Fact (Nat.Prime 662899) := ⟨Elkies28.K28Z006.datum212.prime⟩
noncomputable def split : SplitData 662899 where
  t0 := Elkies28.K28Z006.datum212.translatedRoot
  t1 := Elkies28.K28Z006.datum213.translatedRoot
  t2 := Elkies28.K28Z006.datum214.translatedRoot
  exponent := Elkies28.K28Z006.datum212.exponent
  root0 := Elkies28.K28Z006.datum212.root
  root1 := Elkies28.K28Z006.datum213.root
  root2 := Elkies28.K28Z006.datum214.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142580)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53629, by decide⟩ ⟨53630, by decide⟩ ⟨53631, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142580) = [(53629, 2), (53630, 2), (53631, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum212 ∈ Elkies28.K28C268.rawData := by simp [Elkies28.K28C268.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum213 ∈ Elkies28.K28C268.rawData := by simp [Elkies28.K28C268.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum214 ∈ Elkies28.K28C268.rawData := by simp [Elkies28.K28C268.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum212 (mem268 Elkies28.K28Z006.datum212 hm0) ⟨53629, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum213 (mem268 Elkies28.K28Z006.datum213 hm1) ⟨53630, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum214 (mem268 Elkies28.K28Z006.datum214 hm2) ⟨53631, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142580

namespace Row142581
local instance : Fact (Nat.Prime 662939) := ⟨Elkies28.K28Z006.datum216.prime⟩
noncomputable def split : SplitData 662939 where
  t0 := Elkies28.K28Z006.datum216.translatedRoot
  t1 := Elkies28.K28Z006.datum217.translatedRoot
  t2 := Elkies28.K28Z006.datum218.translatedRoot
  exponent := Elkies28.K28Z006.datum216.exponent
  root0 := Elkies28.K28Z006.datum216.root
  root1 := Elkies28.K28Z006.datum217.root
  root2 := Elkies28.K28Z006.datum218.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142581)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53633, by decide⟩ ⟨53634, by decide⟩ ⟨53635, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142581) = [(53633, 2), (53634, 2), (53635, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum216 ∈ Elkies28.K28C268.rawData := by simp [Elkies28.K28C268.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum217 ∈ Elkies28.K28C268.rawData := by simp [Elkies28.K28C268.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum218 ∈ Elkies28.K28C268.rawData := by simp [Elkies28.K28C268.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum216 (mem268 Elkies28.K28Z006.datum216 hm0) ⟨53633, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum217 (mem268 Elkies28.K28Z006.datum217 hm1) ⟨53634, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum218 (mem268 Elkies28.K28Z006.datum218 hm2) ⟨53635, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142581

namespace Row142582
local instance : Fact (Nat.Prime 662947) := ⟨Elkies28.K28Z006.datum219.prime⟩
noncomputable def split : SplitData 662947 where
  t0 := Elkies28.K28Z006.datum219.translatedRoot
  t1 := Elkies28.K28Z006.datum220.translatedRoot
  t2 := Elkies28.K28Z006.datum221.translatedRoot
  exponent := Elkies28.K28Z006.datum219.exponent
  root0 := Elkies28.K28Z006.datum219.root
  root1 := Elkies28.K28Z006.datum220.root
  root2 := Elkies28.K28Z006.datum221.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142582)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53636, by decide⟩ ⟨53637, by decide⟩ ⟨53638, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142582) = [(53636, 2), (53637, 2), (53638, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum219 ∈ Elkies28.K28C268.rawData := by simp [Elkies28.K28C268.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum220 ∈ Elkies28.K28C268.rawData := by simp [Elkies28.K28C268.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum221 ∈ Elkies28.K28C268.rawData := by simp [Elkies28.K28C268.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum219 (mem268 Elkies28.K28Z006.datum219 hm0) ⟨53636, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum220 (mem268 Elkies28.K28Z006.datum220 hm1) ⟨53637, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum221 (mem268 Elkies28.K28Z006.datum221 hm2) ⟨53638, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142582

namespace Row142583
local instance : Fact (Nat.Prime 662957) := ⟨Elkies28.K28Z006.datum222.prime⟩
noncomputable def split : SplitData 662957 where
  t0 := Elkies28.K28Z006.datum222.translatedRoot
  t1 := Elkies28.K28Z006.datum223.translatedRoot
  t2 := Elkies28.K28Z006.datum224.translatedRoot
  exponent := Elkies28.K28Z006.datum222.exponent
  root0 := Elkies28.K28Z006.datum222.root
  root1 := Elkies28.K28Z006.datum223.root
  root2 := Elkies28.K28Z006.datum224.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142583)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53639, by decide⟩ ⟨53640, by decide⟩ ⟨53641, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142583) = [(53639, 2), (53640, 2), (53641, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum222 ∈ Elkies28.K28C268.rawData := by simp [Elkies28.K28C268.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum223 ∈ Elkies28.K28C268.rawData := by simp [Elkies28.K28C268.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum224 ∈ Elkies28.K28C268.rawData := by simp [Elkies28.K28C268.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum222 (mem268 Elkies28.K28Z006.datum222 hm0) ⟨53639, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum223 (mem268 Elkies28.K28Z006.datum223 hm1) ⟨53640, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum224 (mem268 Elkies28.K28Z006.datum224 hm2) ⟨53641, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142583

namespace Row142584
local instance : Fact (Nat.Prime 663049) := ⟨Elkies28.K28Z006.datum228.prime⟩
noncomputable def split : SplitData 663049 where
  t0 := Elkies28.K28Z006.datum228.translatedRoot
  t1 := Elkies28.K28Z006.datum229.translatedRoot
  t2 := Elkies28.K28Z006.datum230.translatedRoot
  exponent := Elkies28.K28Z006.datum228.exponent
  root0 := Elkies28.K28Z006.datum228.root
  root1 := Elkies28.K28Z006.datum229.root
  root2 := Elkies28.K28Z006.datum230.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142584)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53645, by decide⟩ ⟨53646, by decide⟩ ⟨53647, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142584) = [(53645, 2), (53646, 2), (53647, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum228 ∈ Elkies28.K28C268.rawData := by simp [Elkies28.K28C268.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum229 ∈ Elkies28.K28C268.rawData := by simp [Elkies28.K28C268.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum230 ∈ Elkies28.K28C268.rawData := by simp [Elkies28.K28C268.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum228 (mem268 Elkies28.K28Z006.datum228 hm0) ⟨53645, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum229 (mem268 Elkies28.K28Z006.datum229 hm1) ⟨53646, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum230 (mem268 Elkies28.K28Z006.datum230 hm2) ⟨53647, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142584

namespace Row142585
local instance : Fact (Nat.Prime 663241) := ⟨Elkies28.K28Z006.datum238.prime⟩
noncomputable def split : SplitData 663241 where
  t0 := Elkies28.K28Z006.datum238.translatedRoot
  t1 := Elkies28.K28Z006.datum239.translatedRoot
  t2 := Elkies28.K28Z006.datum240.translatedRoot
  exponent := Elkies28.K28Z006.datum238.exponent
  root0 := Elkies28.K28Z006.datum238.root
  root1 := Elkies28.K28Z006.datum239.root
  root2 := Elkies28.K28Z006.datum240.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142585)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53655, by decide⟩ ⟨53656, by decide⟩ ⟨53657, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142585) = [(53655, 2), (53656, 2), (53657, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum238 ∈ Elkies28.K28C268.rawData := by simp [Elkies28.K28C268.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum239 ∈ Elkies28.K28C268.rawData := by simp [Elkies28.K28C268.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum240 ∈ Elkies28.K28C268.rawData := by simp [Elkies28.K28C268.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum238 (mem268 Elkies28.K28Z006.datum238 hm0) ⟨53655, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum239 (mem268 Elkies28.K28Z006.datum239 hm1) ⟨53656, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum240 (mem268 Elkies28.K28Z006.datum240 hm2) ⟨53657, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142585

namespace Row142586
local instance : Fact (Nat.Prime 663409) := ⟨Elkies28.K28Z006.datum249.prime⟩
noncomputable def split : SplitData 663409 where
  t0 := Elkies28.K28Z006.datum249.translatedRoot
  t1 := Elkies28.K28Z006.datum250.translatedRoot
  t2 := Elkies28.K28Z006.datum251.translatedRoot
  exponent := Elkies28.K28Z006.datum249.exponent
  root0 := Elkies28.K28Z006.datum249.root
  root1 := Elkies28.K28Z006.datum250.root
  root2 := Elkies28.K28Z006.datum251.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142586)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53666, by decide⟩ ⟨53667, by decide⟩ ⟨53668, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142586) = [(53666, 2), (53667, 2), (53668, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum249 ∈ Elkies28.K28C268.rawData := by simp [Elkies28.K28C268.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum250 ∈ Elkies28.K28C268.rawData := by simp [Elkies28.K28C268.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum251 ∈ Elkies28.K28C268.rawData := by simp [Elkies28.K28C268.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum249 (mem268 Elkies28.K28Z006.datum249 hm0) ⟨53666, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum250 (mem268 Elkies28.K28Z006.datum250 hm1) ⟨53667, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum251 (mem268 Elkies28.K28Z006.datum251 hm2) ⟨53668, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142586

namespace Row142587
local instance : Fact (Nat.Prime 663787) := ⟨Elkies28.K28Z006.datum266.prime⟩
noncomputable def split : SplitData 663787 where
  t0 := Elkies28.K28Z006.datum266.translatedRoot
  t1 := Elkies28.K28Z006.datum267.translatedRoot
  t2 := Elkies28.K28Z006.datum268.translatedRoot
  exponent := Elkies28.K28Z006.datum266.exponent
  root0 := Elkies28.K28Z006.datum266.root
  root1 := Elkies28.K28Z006.datum267.root
  root2 := Elkies28.K28Z006.datum268.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142587)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53683, by decide⟩ ⟨53684, by decide⟩ ⟨53685, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142587) = [(53683, 2), (53684, 2), (53685, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum266 ∈ Elkies28.K28C268.rawData := by simp [Elkies28.K28C268.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum267 ∈ Elkies28.K28C268.rawData := by simp [Elkies28.K28C268.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum268 ∈ Elkies28.K28C268.rawData := by simp [Elkies28.K28C268.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum266 (mem268 Elkies28.K28Z006.datum266 hm0) ⟨53683, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum267 (mem268 Elkies28.K28Z006.datum267 hm1) ⟨53684, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum268 (mem268 Elkies28.K28Z006.datum268 hm2) ⟨53685, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142587

namespace Row142588
local instance : Fact (Nat.Prime 663869) := ⟨Elkies28.K28Z006.datum271.prime⟩
noncomputable def split : SplitData 663869 where
  t0 := Elkies28.K28Z006.datum271.translatedRoot
  t1 := Elkies28.K28Z006.datum272.translatedRoot
  t2 := Elkies28.K28Z006.datum273.translatedRoot
  exponent := Elkies28.K28Z006.datum271.exponent
  root0 := Elkies28.K28Z006.datum271.root
  root1 := Elkies28.K28Z006.datum272.root
  root2 := Elkies28.K28Z006.datum273.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142588)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53688, by decide⟩ ⟨53689, by decide⟩ ⟨53690, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142588) = [(53688, 2), (53689, 2), (53690, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum271 ∈ Elkies28.K28C268.rawData := by simp [Elkies28.K28C268.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum272 ∈ Elkies28.K28C268.rawData := by simp [Elkies28.K28C268.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum273 ∈ Elkies28.K28C268.rawData := by simp [Elkies28.K28C268.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum271 (mem268 Elkies28.K28Z006.datum271 hm0) ⟨53688, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum272 (mem268 Elkies28.K28Z006.datum272 hm1) ⟨53689, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum273 (mem268 Elkies28.K28Z006.datum273 hm2) ⟨53690, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142588

namespace Row142589
local instance : Fact (Nat.Prime 664123) := ⟨Elkies28.K28Z006.datum287.prime⟩
noncomputable def split : SplitData 664123 where
  t0 := Elkies28.K28Z006.datum287.translatedRoot
  t1 := Elkies28.K28Z006.datum288.translatedRoot
  t2 := Elkies28.K28Z006.datum289.translatedRoot
  exponent := Elkies28.K28Z006.datum287.exponent
  root0 := Elkies28.K28Z006.datum287.root
  root1 := Elkies28.K28Z006.datum288.root
  root2 := Elkies28.K28Z006.datum289.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142589)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53704, by decide⟩ ⟨53705, by decide⟩ ⟨53706, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142589) = [(53704, 2), (53705, 2), (53706, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum287 ∈ Elkies28.K28C268.rawData := by simp [Elkies28.K28C268.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum288 ∈ Elkies28.K28C268.rawData := by simp [Elkies28.K28C268.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum289 ∈ Elkies28.K28C268.rawData := by simp [Elkies28.K28C268.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum287 (mem268 Elkies28.K28Z006.datum287 hm0) ⟨53704, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum288 (mem268 Elkies28.K28Z006.datum288 hm1) ⟨53705, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum289 (mem268 Elkies28.K28Z006.datum289 hm2) ⟨53706, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142589

namespace Row142590
local instance : Fact (Nat.Prime 664427) := ⟨Elkies28.K28Z006.datum300.prime⟩
noncomputable def split : SplitData 664427 where
  t0 := Elkies28.K28Z006.datum300.translatedRoot
  t1 := Elkies28.K28Z006.datum301.translatedRoot
  t2 := Elkies28.K28Z006.datum302.translatedRoot
  exponent := Elkies28.K28Z006.datum300.exponent
  root0 := Elkies28.K28Z006.datum300.root
  root1 := Elkies28.K28Z006.datum301.root
  root2 := Elkies28.K28Z006.datum302.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142590)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53717, by decide⟩ ⟨53718, by decide⟩ ⟨53719, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142590) = [(53717, 2), (53718, 2), (53719, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum300 ∈ Elkies28.K28C268.rawData := by simp [Elkies28.K28C268.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum301 ∈ Elkies28.K28C268.rawData := by simp [Elkies28.K28C268.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum302 ∈ Elkies28.K28C268.rawData := by simp [Elkies28.K28C268.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum300 (mem268 Elkies28.K28Z006.datum300 hm0) ⟨53717, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum301 (mem268 Elkies28.K28Z006.datum301 hm1) ⟨53718, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum302 (mem268 Elkies28.K28Z006.datum302 hm2) ⟨53719, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142590

namespace Row142591
local instance : Fact (Nat.Prime 664459) := ⟨Elkies28.K28Z006.datum303.prime⟩
noncomputable def split : SplitData 664459 where
  t0 := Elkies28.K28Z006.datum303.translatedRoot
  t1 := Elkies28.K28Z006.datum304.translatedRoot
  t2 := Elkies28.K28Z006.datum305.translatedRoot
  exponent := Elkies28.K28Z006.datum303.exponent
  root0 := Elkies28.K28Z006.datum303.root
  root1 := Elkies28.K28Z006.datum304.root
  root2 := Elkies28.K28Z006.datum305.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142591)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53720, by decide⟩ ⟨53721, by decide⟩ ⟨53722, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142591) = [(53720, 2), (53721, 2), (53722, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum303 ∈ Elkies28.K28C268.rawData := by simp [Elkies28.K28C268.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum304 ∈ Elkies28.K28C268.rawData := by simp [Elkies28.K28C268.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum305 ∈ Elkies28.K28C268.rawData := by simp [Elkies28.K28C268.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum303 (mem268 Elkies28.K28Z006.datum303 hm0) ⟨53720, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum304 (mem268 Elkies28.K28Z006.datum304 hm1) ⟨53721, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum305 (mem268 Elkies28.K28Z006.datum305 hm2) ⟨53722, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142591

namespace Row142592
local instance : Fact (Nat.Prime 664471) := ⟨Elkies28.K28Z006.datum306.prime⟩
noncomputable def split : SplitData 664471 where
  t0 := Elkies28.K28Z006.datum306.translatedRoot
  t1 := Elkies28.K28Z006.datum307.translatedRoot
  t2 := Elkies28.K28Z006.datum308.translatedRoot
  exponent := Elkies28.K28Z006.datum306.exponent
  root0 := Elkies28.K28Z006.datum306.root
  root1 := Elkies28.K28Z006.datum307.root
  root2 := Elkies28.K28Z006.datum308.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142592)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53723, by decide⟩ ⟨53724, by decide⟩ ⟨53725, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142592) = [(53723, 2), (53724, 2), (53725, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum306 ∈ Elkies28.K28C268.rawData := by simp [Elkies28.K28C268.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum307 ∈ Elkies28.K28C268.rawData := by simp [Elkies28.K28C268.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum308 ∈ Elkies28.K28C268.rawData := by simp [Elkies28.K28C268.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum306 (mem268 Elkies28.K28Z006.datum306 hm0) ⟨53723, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum307 (mem268 Elkies28.K28Z006.datum307 hm1) ⟨53724, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum308 (mem268 Elkies28.K28Z006.datum308 hm2) ⟨53725, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142592

namespace Row142593
local instance : Fact (Nat.Prime 664511) := ⟨Elkies28.K28Z006.datum310.prime⟩
noncomputable def split : SplitData 664511 where
  t0 := Elkies28.K28Z006.datum310.translatedRoot
  t1 := Elkies28.K28Z006.datum311.translatedRoot
  t2 := Elkies28.K28Z006.datum312.translatedRoot
  exponent := Elkies28.K28Z006.datum310.exponent
  root0 := Elkies28.K28Z006.datum310.root
  root1 := Elkies28.K28Z006.datum311.root
  root2 := Elkies28.K28Z006.datum312.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142593)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53727, by decide⟩ ⟨53728, by decide⟩ ⟨53729, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142593) = [(53727, 2), (53728, 2), (53729, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum310 ∈ Elkies28.K28C268.rawData := by simp [Elkies28.K28C268.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum311 ∈ Elkies28.K28C268.rawData := by simp [Elkies28.K28C268.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum312 ∈ Elkies28.K28C268.rawData := by simp [Elkies28.K28C268.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum310 (mem268 Elkies28.K28Z006.datum310 hm0) ⟨53727, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum311 (mem268 Elkies28.K28Z006.datum311 hm1) ⟨53728, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum312 (mem268 Elkies28.K28Z006.datum312 hm2) ⟨53729, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142593

namespace Row142594
local instance : Fact (Nat.Prime 664613) := ⟨Elkies28.K28Z006.datum317.prime⟩
noncomputable def split : SplitData 664613 where
  t0 := Elkies28.K28Z006.datum317.translatedRoot
  t1 := Elkies28.K28Z006.datum318.translatedRoot
  t2 := Elkies28.K28Z006.datum319.translatedRoot
  exponent := Elkies28.K28Z006.datum317.exponent
  root0 := Elkies28.K28Z006.datum317.root
  root1 := Elkies28.K28Z006.datum318.root
  root2 := Elkies28.K28Z006.datum319.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142594)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53734, by decide⟩ ⟨53735, by decide⟩ ⟨53736, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142594) = [(53734, 2), (53735, 2), (53736, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum317 ∈ Elkies28.K28C268.rawData := by simp [Elkies28.K28C268.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum318 ∈ Elkies28.K28C268.rawData := by simp [Elkies28.K28C268.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum319 ∈ Elkies28.K28C268.rawData := by simp [Elkies28.K28C268.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum317 (mem268 Elkies28.K28Z006.datum317 hm0) ⟨53734, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum318 (mem268 Elkies28.K28Z006.datum318 hm1) ⟨53735, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum319 (mem268 Elkies28.K28Z006.datum319 hm2) ⟨53736, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142594

namespace Row142595
local instance : Fact (Nat.Prime 664667) := ⟨Elkies28.K28Z006.datum323.prime⟩
noncomputable def split : SplitData 664667 where
  t0 := Elkies28.K28Z006.datum323.translatedRoot
  t1 := Elkies28.K28Z006.datum324.translatedRoot
  t2 := Elkies28.K28Z006.datum325.translatedRoot
  exponent := Elkies28.K28Z006.datum323.exponent
  root0 := Elkies28.K28Z006.datum323.root
  root1 := Elkies28.K28Z006.datum324.root
  root2 := Elkies28.K28Z006.datum325.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142595)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53740, by decide⟩ ⟨53741, by decide⟩ ⟨53742, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142595) = [(53740, 2), (53741, 2), (53742, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum323 ∈ Elkies28.K28C268.rawData := by simp [Elkies28.K28C268.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum324 ∈ Elkies28.K28C268.rawData := by simp [Elkies28.K28C268.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum325 ∈ Elkies28.K28C268.rawData := by simp [Elkies28.K28C268.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum323 (mem268 Elkies28.K28Z006.datum323 hm0) ⟨53740, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum324 (mem268 Elkies28.K28Z006.datum324 hm1) ⟨53741, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum325 (mem268 Elkies28.K28Z006.datum325 hm2) ⟨53742, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142595

namespace Row142596
local instance : Fact (Nat.Prime 664757) := ⟨Elkies28.K28Z006.datum328.prime⟩
noncomputable def split : SplitData 664757 where
  t0 := Elkies28.K28Z006.datum328.translatedRoot
  t1 := Elkies28.K28Z006.datum329.translatedRoot
  t2 := Elkies28.K28Z006.datum330.translatedRoot
  exponent := Elkies28.K28Z006.datum328.exponent
  root0 := Elkies28.K28Z006.datum328.root
  root1 := Elkies28.K28Z006.datum329.root
  root2 := Elkies28.K28Z006.datum330.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142596)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53745, by decide⟩ ⟨53746, by decide⟩ ⟨53747, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142596) = [(53745, 2), (53746, 2), (53747, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum328 ∈ Elkies28.K28C268.rawData := by simp [Elkies28.K28C268.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum329 ∈ Elkies28.K28C268.rawData := by simp [Elkies28.K28C268.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum330 ∈ Elkies28.K28C268.rawData := by simp [Elkies28.K28C268.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum328 (mem268 Elkies28.K28Z006.datum328 hm0) ⟨53745, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum329 (mem268 Elkies28.K28Z006.datum329 hm1) ⟨53746, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum330 (mem268 Elkies28.K28Z006.datum330 hm2) ⟨53747, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142596

namespace Row142597
local instance : Fact (Nat.Prime 665051) := ⟨Elkies28.K28Z006.datum339.prime⟩
noncomputable def split : SplitData 665051 where
  t0 := Elkies28.K28Z006.datum339.translatedRoot
  t1 := Elkies28.K28Z006.datum340.translatedRoot
  t2 := Elkies28.K28Z006.datum341.translatedRoot
  exponent := Elkies28.K28Z006.datum339.exponent
  root0 := Elkies28.K28Z006.datum339.root
  root1 := Elkies28.K28Z006.datum340.root
  root2 := Elkies28.K28Z006.datum341.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142597)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53756, by decide⟩ ⟨53757, by decide⟩ ⟨53758, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142597) = [(53756, 2), (53757, 2), (53758, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum339 ∈ Elkies28.K28C268.rawData := by simp [Elkies28.K28C268.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum340 ∈ Elkies28.K28C268.rawData := by simp [Elkies28.K28C268.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum341 ∈ Elkies28.K28C268.rawData := by simp [Elkies28.K28C268.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum339 (mem268 Elkies28.K28Z006.datum339 hm0) ⟨53756, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum340 (mem268 Elkies28.K28Z006.datum340 hm1) ⟨53757, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum341 (mem268 Elkies28.K28Z006.datum341 hm2) ⟨53758, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142597

namespace Row142598
local instance : Fact (Nat.Prime 665177) := ⟨Elkies28.K28Z006.datum348.prime⟩
noncomputable def split : SplitData 665177 where
  t0 := Elkies28.K28Z006.datum348.translatedRoot
  t1 := Elkies28.K28Z006.datum349.translatedRoot
  t2 := Elkies28.K28Z006.datum350.translatedRoot
  exponent := Elkies28.K28Z006.datum348.exponent
  root0 := Elkies28.K28Z006.datum348.root
  root1 := Elkies28.K28Z006.datum349.root
  root2 := Elkies28.K28Z006.datum350.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142598)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53765, by decide⟩ ⟨53766, by decide⟩ ⟨53767, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142598) = [(53765, 2), (53766, 2), (53767, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum348 ∈ Elkies28.K28C268.rawData := by simp [Elkies28.K28C268.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum349 ∈ Elkies28.K28C268.rawData := by simp [Elkies28.K28C268.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum350 ∈ Elkies28.K28C268.rawData := by simp [Elkies28.K28C268.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum348 (mem268 Elkies28.K28Z006.datum348 hm0) ⟨53765, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum349 (mem268 Elkies28.K28Z006.datum349 hm1) ⟨53766, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum350 (mem268 Elkies28.K28Z006.datum350 hm2) ⟨53767, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142598

namespace Row142599
local instance : Fact (Nat.Prime 665179) := ⟨Elkies28.K28Z006.datum351.prime⟩
noncomputable def split : SplitData 665179 where
  t0 := Elkies28.K28Z006.datum351.translatedRoot
  t1 := Elkies28.K28Z006.datum352.translatedRoot
  t2 := Elkies28.K28Z006.datum353.translatedRoot
  exponent := Elkies28.K28Z006.datum351.exponent
  root0 := Elkies28.K28Z006.datum351.root
  root1 := Elkies28.K28Z006.datum352.root
  root2 := Elkies28.K28Z006.datum353.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142599)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53768, by decide⟩ ⟨53769, by decide⟩ ⟨53770, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142599) = [(53768, 2), (53769, 2), (53770, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum351 ∈ Elkies28.K28C268.rawData := by simp [Elkies28.K28C268.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum352 ∈ Elkies28.K28C268.rawData := by simp [Elkies28.K28C268.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum353 ∈ Elkies28.K28C268.rawData := by simp [Elkies28.K28C268.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum351 (mem268 Elkies28.K28Z006.datum351 hm0) ⟨53768, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum352 (mem268 Elkies28.K28Z006.datum352 hm1) ⟨53769, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum353 (mem268 Elkies28.K28Z006.datum353 hm2) ⟨53770, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142599

namespace Row142600
local instance : Fact (Nat.Prime 665207) := ⟨Elkies28.K28Z006.datum355.prime⟩
noncomputable def split : SplitData 665207 where
  t0 := Elkies28.K28Z006.datum355.translatedRoot
  t1 := Elkies28.K28Z006.datum356.translatedRoot
  t2 := Elkies28.K28Z006.datum357.translatedRoot
  exponent := Elkies28.K28Z006.datum355.exponent
  root0 := Elkies28.K28Z006.datum355.root
  root1 := Elkies28.K28Z006.datum356.root
  root2 := Elkies28.K28Z006.datum357.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142600)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53772, by decide⟩ ⟨53773, by decide⟩ ⟨53774, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142600) = [(53772, 2), (53773, 2), (53774, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum355 ∈ Elkies28.K28C268.rawData := by simp [Elkies28.K28C268.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum356 ∈ Elkies28.K28C268.rawData := by simp [Elkies28.K28C268.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum357 ∈ Elkies28.K28C268.rawData := by simp [Elkies28.K28C268.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum355 (mem268 Elkies28.K28Z006.datum355 hm0) ⟨53772, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum356 (mem268 Elkies28.K28Z006.datum356 hm1) ⟨53773, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum357 (mem268 Elkies28.K28Z006.datum357 hm2) ⟨53774, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142600

namespace Row142601
local instance : Fact (Nat.Prime 665303) := ⟨Elkies28.K28Z006.datum364.prime⟩
noncomputable def split : SplitData 665303 where
  t0 := Elkies28.K28Z006.datum364.translatedRoot
  t1 := Elkies28.K28Z006.datum365.translatedRoot
  t2 := Elkies28.K28Z006.datum366.translatedRoot
  exponent := Elkies28.K28Z006.datum364.exponent
  root0 := Elkies28.K28Z006.datum364.root
  root1 := Elkies28.K28Z006.datum365.root
  root2 := Elkies28.K28Z006.datum366.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142601)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53781, by decide⟩ ⟨53782, by decide⟩ ⟨53783, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142601) = [(53781, 2), (53782, 2), (53783, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum364 ∈ Elkies28.K28C268.rawData := by simp [Elkies28.K28C268.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum365 ∈ Elkies28.K28C268.rawData := by simp [Elkies28.K28C268.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum366 ∈ Elkies28.K28C268.rawData := by simp [Elkies28.K28C268.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum364 (mem268 Elkies28.K28Z006.datum364 hm0) ⟨53781, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum365 (mem268 Elkies28.K28Z006.datum365 hm1) ⟨53782, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum366 (mem268 Elkies28.K28Z006.datum366 hm2) ⟨53783, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142601

namespace Row142602
local instance : Fact (Nat.Prime 665351) := ⟨Elkies28.K28Z006.datum368.prime⟩
noncomputable def split : SplitData 665351 where
  t0 := Elkies28.K28Z006.datum368.translatedRoot
  t1 := Elkies28.K28Z006.datum369.translatedRoot
  t2 := Elkies28.K28Z006.datum370.translatedRoot
  exponent := Elkies28.K28Z006.datum368.exponent
  root0 := Elkies28.K28Z006.datum368.root
  root1 := Elkies28.K28Z006.datum369.root
  root2 := Elkies28.K28Z006.datum370.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142602)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53785, by decide⟩ ⟨53786, by decide⟩ ⟨53787, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142602) = [(53785, 2), (53786, 2), (53787, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum368 ∈ Elkies28.K28C268.rawData := by simp [Elkies28.K28C268.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum369 ∈ Elkies28.K28C268.rawData := by simp [Elkies28.K28C268.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum370 ∈ Elkies28.K28C268.rawData := by simp [Elkies28.K28C268.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum368 (mem268 Elkies28.K28Z006.datum368 hm0) ⟨53785, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum369 (mem268 Elkies28.K28Z006.datum369 hm1) ⟨53786, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum370 (mem268 Elkies28.K28Z006.datum370 hm2) ⟨53787, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142602

namespace Row142603
local instance : Fact (Nat.Prime 665381) := ⟨Elkies28.K28Z006.datum372.prime⟩
noncomputable def split : SplitData 665381 where
  t0 := Elkies28.K28Z006.datum372.translatedRoot
  t1 := Elkies28.K28Z006.datum373.translatedRoot
  t2 := Elkies28.K28Z006.datum374.translatedRoot
  exponent := Elkies28.K28Z006.datum372.exponent
  root0 := Elkies28.K28Z006.datum372.root
  root1 := Elkies28.K28Z006.datum373.root
  root2 := Elkies28.K28Z006.datum374.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142603)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53789, by decide⟩ ⟨53790, by decide⟩ ⟨53791, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142603) = [(53789, 2), (53790, 2), (53791, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum372 ∈ Elkies28.K28C268.rawData := by simp [Elkies28.K28C268.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum373 ∈ Elkies28.K28C268.rawData := by simp [Elkies28.K28C268.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum374 ∈ Elkies28.K28C268.rawData := by simp [Elkies28.K28C268.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum372 (mem268 Elkies28.K28Z006.datum372 hm0) ⟨53789, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum373 (mem268 Elkies28.K28Z006.datum373 hm1) ⟨53790, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum374 (mem268 Elkies28.K28Z006.datum374 hm2) ⟨53791, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142603

namespace Row142604
local instance : Fact (Nat.Prime 665479) := ⟨Elkies28.K28Z006.datum378.prime⟩
noncomputable def split : SplitData 665479 where
  t0 := Elkies28.K28Z006.datum378.translatedRoot
  t1 := Elkies28.K28Z006.datum379.translatedRoot
  t2 := Elkies28.K28Z006.datum380.translatedRoot
  exponent := Elkies28.K28Z006.datum378.exponent
  root0 := Elkies28.K28Z006.datum378.root
  root1 := Elkies28.K28Z006.datum379.root
  root2 := Elkies28.K28Z006.datum380.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142604)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53795, by decide⟩ ⟨53796, by decide⟩ ⟨53797, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142604) = [(53795, 2), (53796, 2), (53797, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum378 ∈ Elkies28.K28C268.rawData := by simp [Elkies28.K28C268.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum379 ∈ Elkies28.K28C268.rawData := by simp [Elkies28.K28C268.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum380 ∈ Elkies28.K28C268.rawData := by simp [Elkies28.K28C268.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum378 (mem268 Elkies28.K28Z006.datum378 hm0) ⟨53795, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum379 (mem268 Elkies28.K28Z006.datum379 hm1) ⟨53796, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum380 (mem268 Elkies28.K28Z006.datum380 hm2) ⟨53797, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142604

namespace Row142605
local instance : Fact (Nat.Prime 665527) := ⟨Elkies28.K28Z006.datum381.prime⟩
noncomputable def split : SplitData 665527 where
  t0 := Elkies28.K28Z006.datum381.translatedRoot
  t1 := Elkies28.K28Z006.datum382.translatedRoot
  t2 := Elkies28.K28Z006.datum383.translatedRoot
  exponent := Elkies28.K28Z006.datum381.exponent
  root0 := Elkies28.K28Z006.datum381.root
  root1 := Elkies28.K28Z006.datum382.root
  root2 := Elkies28.K28Z006.datum383.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142605)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53798, by decide⟩ ⟨53799, by decide⟩ ⟨53800, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142605) = [(53798, 2), (53799, 2), (53800, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum381 ∈ Elkies28.K28C268.rawData := by simp [Elkies28.K28C268.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum382 ∈ Elkies28.K28C268.rawData := by simp [Elkies28.K28C268.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum383 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum381 (mem268 Elkies28.K28Z006.datum381 hm0) ⟨53798, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum382 (mem268 Elkies28.K28Z006.datum382 hm1) ⟨53799, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum383 (mem269 Elkies28.K28Z006.datum383 hm2) ⟨53800, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142605

namespace Row142606
local instance : Fact (Nat.Prime 665659) := ⟨Elkies28.K28Z006.datum386.prime⟩
noncomputable def split : SplitData 665659 where
  t0 := Elkies28.K28Z006.datum386.translatedRoot
  t1 := Elkies28.K28Z006.datum387.translatedRoot
  t2 := Elkies28.K28Z006.datum388.translatedRoot
  exponent := Elkies28.K28Z006.datum386.exponent
  root0 := Elkies28.K28Z006.datum386.root
  root1 := Elkies28.K28Z006.datum387.root
  root2 := Elkies28.K28Z006.datum388.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142606)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53803, by decide⟩ ⟨53804, by decide⟩ ⟨53805, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142606) = [(53803, 2), (53804, 2), (53805, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum386 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum387 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum388 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum386 (mem269 Elkies28.K28Z006.datum386 hm0) ⟨53803, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum387 (mem269 Elkies28.K28Z006.datum387 hm1) ⟨53804, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum388 (mem269 Elkies28.K28Z006.datum388 hm2) ⟨53805, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142606

namespace Row142607
local instance : Fact (Nat.Prime 665747) := ⟨Elkies28.K28Z006.datum392.prime⟩
noncomputable def split : SplitData 665747 where
  t0 := Elkies28.K28Z006.datum392.translatedRoot
  t1 := Elkies28.K28Z006.datum393.translatedRoot
  t2 := Elkies28.K28Z006.datum394.translatedRoot
  exponent := Elkies28.K28Z006.datum392.exponent
  root0 := Elkies28.K28Z006.datum392.root
  root1 := Elkies28.K28Z006.datum393.root
  root2 := Elkies28.K28Z006.datum394.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142607)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53809, by decide⟩ ⟨53810, by decide⟩ ⟨53811, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142607) = [(53809, 2), (53810, 2), (53811, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum392 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum393 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum394 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum392 (mem269 Elkies28.K28Z006.datum392 hm0) ⟨53809, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum393 (mem269 Elkies28.K28Z006.datum393 hm1) ⟨53810, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum394 (mem269 Elkies28.K28Z006.datum394 hm2) ⟨53811, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142607

namespace Row142608
local instance : Fact (Nat.Prime 665857) := ⟨Elkies28.K28Z006.datum400.prime⟩
noncomputable def split : SplitData 665857 where
  t0 := Elkies28.K28Z006.datum400.translatedRoot
  t1 := Elkies28.K28Z006.datum401.translatedRoot
  t2 := Elkies28.K28Z006.datum402.translatedRoot
  exponent := Elkies28.K28Z006.datum400.exponent
  root0 := Elkies28.K28Z006.datum400.root
  root1 := Elkies28.K28Z006.datum401.root
  root2 := Elkies28.K28Z006.datum402.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142608)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53817, by decide⟩ ⟨53818, by decide⟩ ⟨53819, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142608) = [(53817, 2), (53818, 2), (53819, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum400 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum401 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum402 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum400 (mem269 Elkies28.K28Z006.datum400 hm0) ⟨53817, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum401 (mem269 Elkies28.K28Z006.datum401 hm1) ⟨53818, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum402 (mem269 Elkies28.K28Z006.datum402 hm2) ⟨53819, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142608

namespace Row142609
local instance : Fact (Nat.Prime 665921) := ⟨Elkies28.K28Z006.datum403.prime⟩
noncomputable def split : SplitData 665921 where
  t0 := Elkies28.K28Z006.datum403.translatedRoot
  t1 := Elkies28.K28Z006.datum404.translatedRoot
  t2 := Elkies28.K28Z006.datum405.translatedRoot
  exponent := Elkies28.K28Z006.datum403.exponent
  root0 := Elkies28.K28Z006.datum403.root
  root1 := Elkies28.K28Z006.datum404.root
  root2 := Elkies28.K28Z006.datum405.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142609)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53820, by decide⟩ ⟨53821, by decide⟩ ⟨53822, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142609) = [(53820, 2), (53821, 2), (53822, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum403 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum404 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum405 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum403 (mem269 Elkies28.K28Z006.datum403 hm0) ⟨53820, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum404 (mem269 Elkies28.K28Z006.datum404 hm1) ⟨53821, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum405 (mem269 Elkies28.K28Z006.datum405 hm2) ⟨53822, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142609

namespace Row142610
local instance : Fact (Nat.Prime 666023) := ⟨Elkies28.K28Z006.datum409.prime⟩
noncomputable def split : SplitData 666023 where
  t0 := Elkies28.K28Z006.datum409.translatedRoot
  t1 := Elkies28.K28Z006.datum410.translatedRoot
  t2 := Elkies28.K28Z006.datum411.translatedRoot
  exponent := Elkies28.K28Z006.datum409.exponent
  root0 := Elkies28.K28Z006.datum409.root
  root1 := Elkies28.K28Z006.datum410.root
  root2 := Elkies28.K28Z006.datum411.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142610)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53826, by decide⟩ ⟨53827, by decide⟩ ⟨53828, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142610) = [(53826, 2), (53827, 2), (53828, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum409 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum410 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum411 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum409 (mem269 Elkies28.K28Z006.datum409 hm0) ⟨53826, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum410 (mem269 Elkies28.K28Z006.datum410 hm1) ⟨53827, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum411 (mem269 Elkies28.K28Z006.datum411 hm2) ⟨53828, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142610

namespace Row142611
local instance : Fact (Nat.Prime 666089) := ⟨Elkies28.K28Z006.datum416.prime⟩
noncomputable def split : SplitData 666089 where
  t0 := Elkies28.K28Z006.datum416.translatedRoot
  t1 := Elkies28.K28Z006.datum417.translatedRoot
  t2 := Elkies28.K28Z006.datum418.translatedRoot
  exponent := Elkies28.K28Z006.datum416.exponent
  root0 := Elkies28.K28Z006.datum416.root
  root1 := Elkies28.K28Z006.datum417.root
  root2 := Elkies28.K28Z006.datum418.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142611)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53833, by decide⟩ ⟨53834, by decide⟩ ⟨53835, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142611) = [(53833, 2), (53834, 2), (53835, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum416 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum417 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum418 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum416 (mem269 Elkies28.K28Z006.datum416 hm0) ⟨53833, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum417 (mem269 Elkies28.K28Z006.datum417 hm1) ⟨53834, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum418 (mem269 Elkies28.K28Z006.datum418 hm2) ⟨53835, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142611

namespace Row142612
local instance : Fact (Nat.Prime 666109) := ⟨Elkies28.K28Z006.datum420.prime⟩
noncomputable def split : SplitData 666109 where
  t0 := Elkies28.K28Z006.datum420.translatedRoot
  t1 := Elkies28.K28Z006.datum421.translatedRoot
  t2 := Elkies28.K28Z006.datum422.translatedRoot
  exponent := Elkies28.K28Z006.datum420.exponent
  root0 := Elkies28.K28Z006.datum420.root
  root1 := Elkies28.K28Z006.datum421.root
  root2 := Elkies28.K28Z006.datum422.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142612)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53837, by decide⟩ ⟨53838, by decide⟩ ⟨53839, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142612) = [(53837, 2), (53838, 2), (53839, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum420 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum421 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum422 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum420 (mem269 Elkies28.K28Z006.datum420 hm0) ⟨53837, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum421 (mem269 Elkies28.K28Z006.datum421 hm1) ⟨53838, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum422 (mem269 Elkies28.K28Z006.datum422 hm2) ⟨53839, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142612

namespace Row142613
local instance : Fact (Nat.Prime 666191) := ⟨Elkies28.K28Z006.datum426.prime⟩
noncomputable def split : SplitData 666191 where
  t0 := Elkies28.K28Z006.datum426.translatedRoot
  t1 := Elkies28.K28Z006.datum427.translatedRoot
  t2 := Elkies28.K28Z006.datum428.translatedRoot
  exponent := Elkies28.K28Z006.datum426.exponent
  root0 := Elkies28.K28Z006.datum426.root
  root1 := Elkies28.K28Z006.datum427.root
  root2 := Elkies28.K28Z006.datum428.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142613)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53843, by decide⟩ ⟨53844, by decide⟩ ⟨53845, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142613) = [(53843, 2), (53844, 2), (53845, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum426 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum427 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum428 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum426 (mem269 Elkies28.K28Z006.datum426 hm0) ⟨53843, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum427 (mem269 Elkies28.K28Z006.datum427 hm1) ⟨53844, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum428 (mem269 Elkies28.K28Z006.datum428 hm2) ⟨53845, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142613

namespace Row142614
local instance : Fact (Nat.Prime 666277) := ⟨Elkies28.K28Z006.datum432.prime⟩
noncomputable def split : SplitData 666277 where
  t0 := Elkies28.K28Z006.datum432.translatedRoot
  t1 := Elkies28.K28Z006.datum433.translatedRoot
  t2 := Elkies28.K28Z006.datum434.translatedRoot
  exponent := Elkies28.K28Z006.datum432.exponent
  root0 := Elkies28.K28Z006.datum432.root
  root1 := Elkies28.K28Z006.datum433.root
  root2 := Elkies28.K28Z006.datum434.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142614)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53849, by decide⟩ ⟨53850, by decide⟩ ⟨53851, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142614) = [(53849, 2), (53850, 2), (53851, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum432 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum433 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum434 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum432 (mem269 Elkies28.K28Z006.datum432 hm0) ⟨53849, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum433 (mem269 Elkies28.K28Z006.datum433 hm1) ⟨53850, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum434 (mem269 Elkies28.K28Z006.datum434 hm2) ⟨53851, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142614

namespace Row142615
local instance : Fact (Nat.Prime 666329) := ⟨Elkies28.K28Z006.datum436.prime⟩
noncomputable def split : SplitData 666329 where
  t0 := Elkies28.K28Z006.datum436.translatedRoot
  t1 := Elkies28.K28Z006.datum437.translatedRoot
  t2 := Elkies28.K28Z006.datum438.translatedRoot
  exponent := Elkies28.K28Z006.datum436.exponent
  root0 := Elkies28.K28Z006.datum436.root
  root1 := Elkies28.K28Z006.datum437.root
  root2 := Elkies28.K28Z006.datum438.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142615)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53853, by decide⟩ ⟨53854, by decide⟩ ⟨53855, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142615) = [(53853, 2), (53854, 2), (53855, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum436 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum437 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum438 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum436 (mem269 Elkies28.K28Z006.datum436 hm0) ⟨53853, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum437 (mem269 Elkies28.K28Z006.datum437 hm1) ⟨53854, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum438 (mem269 Elkies28.K28Z006.datum438 hm2) ⟨53855, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142615

namespace Row142616
local instance : Fact (Nat.Prime 666461) := ⟨Elkies28.K28Z006.datum445.prime⟩
noncomputable def split : SplitData 666461 where
  t0 := Elkies28.K28Z006.datum445.translatedRoot
  t1 := Elkies28.K28Z006.datum446.translatedRoot
  t2 := Elkies28.K28Z006.datum447.translatedRoot
  exponent := Elkies28.K28Z006.datum445.exponent
  root0 := Elkies28.K28Z006.datum445.root
  root1 := Elkies28.K28Z006.datum446.root
  root2 := Elkies28.K28Z006.datum447.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142616)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53862, by decide⟩ ⟨53863, by decide⟩ ⟨53864, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142616) = [(53862, 2), (53863, 2), (53864, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum445 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum446 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum447 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum445 (mem269 Elkies28.K28Z006.datum445 hm0) ⟨53862, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum446 (mem269 Elkies28.K28Z006.datum446 hm1) ⟨53863, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum447 (mem269 Elkies28.K28Z006.datum447 hm2) ⟨53864, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142616

namespace Row142617
local instance : Fact (Nat.Prime 666527) := ⟨Elkies28.K28Z006.datum450.prime⟩
noncomputable def split : SplitData 666527 where
  t0 := Elkies28.K28Z006.datum450.translatedRoot
  t1 := Elkies28.K28Z006.datum451.translatedRoot
  t2 := Elkies28.K28Z006.datum452.translatedRoot
  exponent := Elkies28.K28Z006.datum450.exponent
  root0 := Elkies28.K28Z006.datum450.root
  root1 := Elkies28.K28Z006.datum451.root
  root2 := Elkies28.K28Z006.datum452.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142617)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53867, by decide⟩ ⟨53868, by decide⟩ ⟨53869, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142617) = [(53867, 2), (53868, 2), (53869, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum450 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum451 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum452 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum450 (mem269 Elkies28.K28Z006.datum450 hm0) ⟨53867, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum451 (mem269 Elkies28.K28Z006.datum451 hm1) ⟨53868, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum452 (mem269 Elkies28.K28Z006.datum452 hm2) ⟨53869, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142617

namespace Row142618
local instance : Fact (Nat.Prime 666599) := ⟨Elkies28.K28Z006.datum456.prime⟩
noncomputable def split : SplitData 666599 where
  t0 := Elkies28.K28Z006.datum456.translatedRoot
  t1 := Elkies28.K28Z006.datum457.translatedRoot
  t2 := Elkies28.K28Z006.datum458.translatedRoot
  exponent := Elkies28.K28Z006.datum456.exponent
  root0 := Elkies28.K28Z006.datum456.root
  root1 := Elkies28.K28Z006.datum457.root
  root2 := Elkies28.K28Z006.datum458.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142618)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53873, by decide⟩ ⟨53874, by decide⟩ ⟨53875, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142618) = [(53873, 2), (53874, 2), (53875, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum456 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum457 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum458 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum456 (mem269 Elkies28.K28Z006.datum456 hm0) ⟨53873, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum457 (mem269 Elkies28.K28Z006.datum457 hm1) ⟨53874, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum458 (mem269 Elkies28.K28Z006.datum458 hm2) ⟨53875, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142618

namespace Row142619
local instance : Fact (Nat.Prime 666607) := ⟨Elkies28.K28Z006.datum459.prime⟩
noncomputable def split : SplitData 666607 where
  t0 := Elkies28.K28Z006.datum459.translatedRoot
  t1 := Elkies28.K28Z006.datum460.translatedRoot
  t2 := Elkies28.K28Z006.datum461.translatedRoot
  exponent := Elkies28.K28Z006.datum459.exponent
  root0 := Elkies28.K28Z006.datum459.root
  root1 := Elkies28.K28Z006.datum460.root
  root2 := Elkies28.K28Z006.datum461.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142619)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53876, by decide⟩ ⟨53877, by decide⟩ ⟨53878, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142619) = [(53876, 2), (53877, 2), (53878, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum459 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum460 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum461 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum459 (mem269 Elkies28.K28Z006.datum459 hm0) ⟨53876, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum460 (mem269 Elkies28.K28Z006.datum460 hm1) ⟨53877, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum461 (mem269 Elkies28.K28Z006.datum461 hm2) ⟨53878, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142619

namespace Row142620
local instance : Fact (Nat.Prime 666733) := ⟨Elkies28.K28Z006.datum470.prime⟩
noncomputable def split : SplitData 666733 where
  t0 := Elkies28.K28Z006.datum470.translatedRoot
  t1 := Elkies28.K28Z006.datum471.translatedRoot
  t2 := Elkies28.K28Z006.datum472.translatedRoot
  exponent := Elkies28.K28Z006.datum470.exponent
  root0 := Elkies28.K28Z006.datum470.root
  root1 := Elkies28.K28Z006.datum471.root
  root2 := Elkies28.K28Z006.datum472.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142620)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53887, by decide⟩ ⟨53888, by decide⟩ ⟨53889, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142620) = [(53887, 2), (53888, 2), (53889, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum470 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum471 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum472 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum470 (mem269 Elkies28.K28Z006.datum470 hm0) ⟨53887, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum471 (mem269 Elkies28.K28Z006.datum471 hm1) ⟨53888, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum472 (mem269 Elkies28.K28Z006.datum472 hm2) ⟨53889, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142620

namespace Row142621
local instance : Fact (Nat.Prime 666737) := ⟨Elkies28.K28Z006.datum473.prime⟩
noncomputable def split : SplitData 666737 where
  t0 := Elkies28.K28Z006.datum473.translatedRoot
  t1 := Elkies28.K28Z006.datum474.translatedRoot
  t2 := Elkies28.K28Z006.datum475.translatedRoot
  exponent := Elkies28.K28Z006.datum473.exponent
  root0 := Elkies28.K28Z006.datum473.root
  root1 := Elkies28.K28Z006.datum474.root
  root2 := Elkies28.K28Z006.datum475.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142621)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53890, by decide⟩ ⟨53891, by decide⟩ ⟨53892, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142621) = [(53890, 2), (53891, 2), (53892, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum473 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum474 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum475 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum473 (mem269 Elkies28.K28Z006.datum473 hm0) ⟨53890, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum474 (mem269 Elkies28.K28Z006.datum474 hm1) ⟨53891, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum475 (mem269 Elkies28.K28Z006.datum475 hm2) ⟨53892, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142621

namespace Row142622
local instance : Fact (Nat.Prime 667013) := ⟨Elkies28.K28Z006.datum485.prime⟩
noncomputable def split : SplitData 667013 where
  t0 := Elkies28.K28Z006.datum485.translatedRoot
  t1 := Elkies28.K28Z006.datum486.translatedRoot
  t2 := Elkies28.K28Z006.datum487.translatedRoot
  exponent := Elkies28.K28Z006.datum485.exponent
  root0 := Elkies28.K28Z006.datum485.root
  root1 := Elkies28.K28Z006.datum486.root
  root2 := Elkies28.K28Z006.datum487.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142622)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53902, by decide⟩ ⟨53903, by decide⟩ ⟨53904, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142622) = [(53902, 2), (53903, 2), (53904, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum485 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum486 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum487 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum485 (mem269 Elkies28.K28Z006.datum485 hm0) ⟨53902, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum486 (mem269 Elkies28.K28Z006.datum486 hm1) ⟨53903, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum487 (mem269 Elkies28.K28Z006.datum487 hm2) ⟨53904, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142622

namespace Row142623
local instance : Fact (Nat.Prime 667021) := ⟨Elkies28.K28Z006.datum488.prime⟩
noncomputable def split : SplitData 667021 where
  t0 := Elkies28.K28Z006.datum488.translatedRoot
  t1 := Elkies28.K28Z006.datum489.translatedRoot
  t2 := Elkies28.K28Z006.datum490.translatedRoot
  exponent := Elkies28.K28Z006.datum488.exponent
  root0 := Elkies28.K28Z006.datum488.root
  root1 := Elkies28.K28Z006.datum489.root
  root2 := Elkies28.K28Z006.datum490.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142623)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53905, by decide⟩ ⟨53906, by decide⟩ ⟨53907, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142623) = [(53905, 2), (53906, 2), (53907, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum488 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum489 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum490 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum488 (mem269 Elkies28.K28Z006.datum488 hm0) ⟨53905, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum489 (mem269 Elkies28.K28Z006.datum489 hm1) ⟨53906, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum490 (mem269 Elkies28.K28Z006.datum490 hm2) ⟨53907, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142623

namespace Row142624
local instance : Fact (Nat.Prime 667123) := ⟨Elkies28.K28Z006.datum493.prime⟩
noncomputable def split : SplitData 667123 where
  t0 := Elkies28.K28Z006.datum493.translatedRoot
  t1 := Elkies28.K28Z006.datum494.translatedRoot
  t2 := Elkies28.K28Z006.datum495.translatedRoot
  exponent := Elkies28.K28Z006.datum493.exponent
  root0 := Elkies28.K28Z006.datum493.root
  root1 := Elkies28.K28Z006.datum494.root
  root2 := Elkies28.K28Z006.datum495.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142624)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53910, by decide⟩ ⟨53911, by decide⟩ ⟨53912, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142624) = [(53910, 2), (53911, 2), (53912, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum493 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum494 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum495 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum493 (mem269 Elkies28.K28Z006.datum493 hm0) ⟨53910, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum494 (mem269 Elkies28.K28Z006.datum494 hm1) ⟨53911, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum495 (mem269 Elkies28.K28Z006.datum495 hm2) ⟨53912, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142624

namespace Row142625
local instance : Fact (Nat.Prime 667129) := ⟨Elkies28.K28Z006.datum497.prime⟩
noncomputable def split : SplitData 667129 where
  t0 := Elkies28.K28Z006.datum497.translatedRoot
  t1 := Elkies28.K28Z006.datum498.translatedRoot
  t2 := Elkies28.K28Z006.datum499.translatedRoot
  exponent := Elkies28.K28Z006.datum497.exponent
  root0 := Elkies28.K28Z006.datum497.root
  root1 := Elkies28.K28Z006.datum498.root
  root2 := Elkies28.K28Z006.datum499.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142625)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53914, by decide⟩ ⟨53915, by decide⟩ ⟨53916, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142625) = [(53914, 2), (53915, 2), (53916, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum497 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum498 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum499 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum497 (mem269 Elkies28.K28Z006.datum497 hm0) ⟨53914, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum498 (mem269 Elkies28.K28Z006.datum498 hm1) ⟨53915, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum499 (mem269 Elkies28.K28Z006.datum499 hm2) ⟨53916, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142625

namespace Row142626
local instance : Fact (Nat.Prime 667141) := ⟨Elkies28.K28Z006.datum500.prime⟩
noncomputable def split : SplitData 667141 where
  t0 := Elkies28.K28Z006.datum500.translatedRoot
  t1 := Elkies28.K28Z006.datum501.translatedRoot
  t2 := Elkies28.K28Z006.datum502.translatedRoot
  exponent := Elkies28.K28Z006.datum500.exponent
  root0 := Elkies28.K28Z006.datum500.root
  root1 := Elkies28.K28Z006.datum501.root
  root2 := Elkies28.K28Z006.datum502.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142626)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53917, by decide⟩ ⟨53918, by decide⟩ ⟨53919, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142626) = [(53917, 2), (53918, 2), (53919, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum500 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum501 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum502 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum500 (mem269 Elkies28.K28Z006.datum500 hm0) ⟨53917, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum501 (mem269 Elkies28.K28Z006.datum501 hm1) ⟨53918, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum502 (mem269 Elkies28.K28Z006.datum502 hm2) ⟨53919, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142626

namespace Row142627
local instance : Fact (Nat.Prime 667363) := ⟨Elkies28.K28Z006.datum513.prime⟩
noncomputable def split : SplitData 667363 where
  t0 := Elkies28.K28Z006.datum513.translatedRoot
  t1 := Elkies28.K28Z006.datum514.translatedRoot
  t2 := Elkies28.K28Z006.datum515.translatedRoot
  exponent := Elkies28.K28Z006.datum513.exponent
  root0 := Elkies28.K28Z006.datum513.root
  root1 := Elkies28.K28Z006.datum514.root
  root2 := Elkies28.K28Z006.datum515.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142627)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53930, by decide⟩ ⟨53931, by decide⟩ ⟨53932, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142627) = [(53930, 2), (53931, 2), (53932, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum513 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum514 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum515 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum513 (mem269 Elkies28.K28Z006.datum513 hm0) ⟨53930, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum514 (mem269 Elkies28.K28Z006.datum514 hm1) ⟨53931, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum515 (mem269 Elkies28.K28Z006.datum515 hm2) ⟨53932, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142627

namespace Row142628
local instance : Fact (Nat.Prime 667427) := ⟨Elkies28.K28Z006.datum521.prime⟩
noncomputable def split : SplitData 667427 where
  t0 := Elkies28.K28Z006.datum521.translatedRoot
  t1 := Elkies28.K28Z006.datum522.translatedRoot
  t2 := Elkies28.K28Z006.datum523.translatedRoot
  exponent := Elkies28.K28Z006.datum521.exponent
  root0 := Elkies28.K28Z006.datum521.root
  root1 := Elkies28.K28Z006.datum522.root
  root2 := Elkies28.K28Z006.datum523.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142628)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53938, by decide⟩ ⟨53939, by decide⟩ ⟨53940, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142628) = [(53938, 2), (53939, 2), (53940, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum521 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum522 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum523 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum521 (mem269 Elkies28.K28Z006.datum521 hm0) ⟨53938, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum522 (mem269 Elkies28.K28Z006.datum522 hm1) ⟨53939, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum523 (mem269 Elkies28.K28Z006.datum523 hm2) ⟨53940, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142628

namespace Row142629
local instance : Fact (Nat.Prime 667501) := ⟨Elkies28.K28Z006.datum527.prime⟩
noncomputable def split : SplitData 667501 where
  t0 := Elkies28.K28Z006.datum527.translatedRoot
  t1 := Elkies28.K28Z006.datum528.translatedRoot
  t2 := Elkies28.K28Z006.datum529.translatedRoot
  exponent := Elkies28.K28Z006.datum527.exponent
  root0 := Elkies28.K28Z006.datum527.root
  root1 := Elkies28.K28Z006.datum528.root
  root2 := Elkies28.K28Z006.datum529.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142629)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53944, by decide⟩ ⟨53945, by decide⟩ ⟨53946, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142629) = [(53944, 2), (53945, 2), (53946, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum527 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum528 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum529 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum527 (mem269 Elkies28.K28Z006.datum527 hm0) ⟨53944, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum528 (mem269 Elkies28.K28Z006.datum528 hm1) ⟨53945, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum529 (mem269 Elkies28.K28Z006.datum529 hm2) ⟨53946, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142629

namespace Row142630
local instance : Fact (Nat.Prime 667559) := ⟨Elkies28.K28Z006.datum535.prime⟩
noncomputable def split : SplitData 667559 where
  t0 := Elkies28.K28Z006.datum535.translatedRoot
  t1 := Elkies28.K28Z006.datum536.translatedRoot
  t2 := Elkies28.K28Z006.datum537.translatedRoot
  exponent := Elkies28.K28Z006.datum535.exponent
  root0 := Elkies28.K28Z006.datum535.root
  root1 := Elkies28.K28Z006.datum536.root
  root2 := Elkies28.K28Z006.datum537.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142630)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53952, by decide⟩ ⟨53953, by decide⟩ ⟨53954, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142630) = [(53952, 2), (53953, 2), (53954, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum535 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum536 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum537 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum535 (mem269 Elkies28.K28Z006.datum535 hm0) ⟨53952, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum536 (mem269 Elkies28.K28Z006.datum536 hm1) ⟨53953, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum537 (mem269 Elkies28.K28Z006.datum537 hm2) ⟨53954, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142630

namespace Row142631
local instance : Fact (Nat.Prime 667649) := ⟨Elkies28.K28Z006.datum541.prime⟩
noncomputable def split : SplitData 667649 where
  t0 := Elkies28.K28Z006.datum541.translatedRoot
  t1 := Elkies28.K28Z006.datum542.translatedRoot
  t2 := Elkies28.K28Z006.datum543.translatedRoot
  exponent := Elkies28.K28Z006.datum541.exponent
  root0 := Elkies28.K28Z006.datum541.root
  root1 := Elkies28.K28Z006.datum542.root
  root2 := Elkies28.K28Z006.datum543.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142631)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53958, by decide⟩ ⟨53959, by decide⟩ ⟨53960, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142631) = [(53958, 2), (53959, 2), (53960, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum541 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum542 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum543 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum541 (mem269 Elkies28.K28Z006.datum541 hm0) ⟨53958, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum542 (mem269 Elkies28.K28Z006.datum542 hm1) ⟨53959, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum543 (mem269 Elkies28.K28Z006.datum543 hm2) ⟨53960, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142631

namespace Row142632
local instance : Fact (Nat.Prime 667673) := ⟨Elkies28.K28Z006.datum545.prime⟩
noncomputable def split : SplitData 667673 where
  t0 := Elkies28.K28Z006.datum545.translatedRoot
  t1 := Elkies28.K28Z006.datum546.translatedRoot
  t2 := Elkies28.K28Z006.datum547.translatedRoot
  exponent := Elkies28.K28Z006.datum545.exponent
  root0 := Elkies28.K28Z006.datum545.root
  root1 := Elkies28.K28Z006.datum546.root
  root2 := Elkies28.K28Z006.datum547.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142632)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53962, by decide⟩ ⟨53963, by decide⟩ ⟨53964, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142632) = [(53962, 2), (53963, 2), (53964, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum545 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum546 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum547 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum545 (mem269 Elkies28.K28Z006.datum545 hm0) ⟨53962, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum546 (mem269 Elkies28.K28Z006.datum546 hm1) ⟨53963, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum547 (mem269 Elkies28.K28Z006.datum547 hm2) ⟨53964, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142632

namespace Row142633
local instance : Fact (Nat.Prime 667687) := ⟨Elkies28.K28Z006.datum548.prime⟩
noncomputable def split : SplitData 667687 where
  t0 := Elkies28.K28Z006.datum548.translatedRoot
  t1 := Elkies28.K28Z006.datum549.translatedRoot
  t2 := Elkies28.K28Z006.datum550.translatedRoot
  exponent := Elkies28.K28Z006.datum548.exponent
  root0 := Elkies28.K28Z006.datum548.root
  root1 := Elkies28.K28Z006.datum549.root
  root2 := Elkies28.K28Z006.datum550.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142633)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53965, by decide⟩ ⟨53966, by decide⟩ ⟨53967, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142633) = [(53965, 2), (53966, 2), (53967, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum548 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum549 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum550 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum548 (mem269 Elkies28.K28Z006.datum548 hm0) ⟨53965, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum549 (mem269 Elkies28.K28Z006.datum549 hm1) ⟨53966, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum550 (mem269 Elkies28.K28Z006.datum550 hm2) ⟨53967, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142633

namespace Row142634
local instance : Fact (Nat.Prime 667753) := ⟨Elkies28.K28Z006.datum553.prime⟩
noncomputable def split : SplitData 667753 where
  t0 := Elkies28.K28Z006.datum553.translatedRoot
  t1 := Elkies28.K28Z006.datum554.translatedRoot
  t2 := Elkies28.K28Z006.datum555.translatedRoot
  exponent := Elkies28.K28Z006.datum553.exponent
  root0 := Elkies28.K28Z006.datum553.root
  root1 := Elkies28.K28Z006.datum554.root
  root2 := Elkies28.K28Z006.datum555.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142634)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53970, by decide⟩ ⟨53971, by decide⟩ ⟨53972, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142634) = [(53970, 2), (53971, 2), (53972, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum553 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum554 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum555 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum553 (mem269 Elkies28.K28Z006.datum553 hm0) ⟨53970, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum554 (mem269 Elkies28.K28Z006.datum554 hm1) ⟨53971, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum555 (mem269 Elkies28.K28Z006.datum555 hm2) ⟨53972, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142634

namespace Row142635
local instance : Fact (Nat.Prime 668009) := ⟨Elkies28.K28Z006.datum564.prime⟩
noncomputable def split : SplitData 668009 where
  t0 := Elkies28.K28Z006.datum564.translatedRoot
  t1 := Elkies28.K28Z006.datum565.translatedRoot
  t2 := Elkies28.K28Z006.datum566.translatedRoot
  exponent := Elkies28.K28Z006.datum564.exponent
  root0 := Elkies28.K28Z006.datum564.root
  root1 := Elkies28.K28Z006.datum565.root
  root2 := Elkies28.K28Z006.datum566.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142635)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53981, by decide⟩ ⟨53982, by decide⟩ ⟨53983, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142635) = [(53981, 2), (53982, 2), (53983, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum564 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum565 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum566 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum564 (mem269 Elkies28.K28Z006.datum564 hm0) ⟨53981, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum565 (mem269 Elkies28.K28Z006.datum565 hm1) ⟨53982, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum566 (mem269 Elkies28.K28Z006.datum566 hm2) ⟨53983, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142635

namespace Row142636
local instance : Fact (Nat.Prime 668047) := ⟨Elkies28.K28Z006.datum568.prime⟩
noncomputable def split : SplitData 668047 where
  t0 := Elkies28.K28Z006.datum568.translatedRoot
  t1 := Elkies28.K28Z006.datum569.translatedRoot
  t2 := Elkies28.K28Z006.datum570.translatedRoot
  exponent := Elkies28.K28Z006.datum568.exponent
  root0 := Elkies28.K28Z006.datum568.root
  root1 := Elkies28.K28Z006.datum569.root
  root2 := Elkies28.K28Z006.datum570.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142636)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53985, by decide⟩ ⟨53986, by decide⟩ ⟨53987, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142636) = [(53985, 2), (53986, 2), (53987, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum568 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum569 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum570 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum568 (mem269 Elkies28.K28Z006.datum568 hm0) ⟨53985, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum569 (mem269 Elkies28.K28Z006.datum569 hm1) ⟨53986, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum570 (mem269 Elkies28.K28Z006.datum570 hm2) ⟨53987, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142636

namespace Row142637
local instance : Fact (Nat.Prime 668153) := ⟨Elkies28.K28Z006.datum575.prime⟩
noncomputable def split : SplitData 668153 where
  t0 := Elkies28.K28Z006.datum575.translatedRoot
  t1 := Elkies28.K28Z006.datum576.translatedRoot
  t2 := Elkies28.K28Z006.datum577.translatedRoot
  exponent := Elkies28.K28Z006.datum575.exponent
  root0 := Elkies28.K28Z006.datum575.root
  root1 := Elkies28.K28Z006.datum576.root
  root2 := Elkies28.K28Z006.datum577.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142637)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53992, by decide⟩ ⟨53993, by decide⟩ ⟨53994, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142637) = [(53992, 2), (53993, 2), (53994, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum575 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum576 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum577 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum575 (mem269 Elkies28.K28Z006.datum575 hm0) ⟨53992, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum576 (mem269 Elkies28.K28Z006.datum576 hm1) ⟨53993, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum577 (mem269 Elkies28.K28Z006.datum577 hm2) ⟨53994, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142637

namespace Row142638
local instance : Fact (Nat.Prime 668159) := ⟨Elkies28.K28Z006.datum578.prime⟩
noncomputable def split : SplitData 668159 where
  t0 := Elkies28.K28Z006.datum578.translatedRoot
  t1 := Elkies28.K28Z006.datum579.translatedRoot
  t2 := Elkies28.K28Z006.datum580.translatedRoot
  exponent := Elkies28.K28Z006.datum578.exponent
  root0 := Elkies28.K28Z006.datum578.root
  root1 := Elkies28.K28Z006.datum579.root
  root2 := Elkies28.K28Z006.datum580.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142638)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53995, by decide⟩ ⟨53996, by decide⟩ ⟨53997, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142638) = [(53995, 2), (53996, 2), (53997, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum578 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum579 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum580 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum578 (mem269 Elkies28.K28Z006.datum578 hm0) ⟨53995, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum579 (mem269 Elkies28.K28Z006.datum579 hm1) ⟨53996, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum580 (mem269 Elkies28.K28Z006.datum580 hm2) ⟨53997, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142638

namespace Row142639
local instance : Fact (Nat.Prime 668209) := ⟨Elkies28.K28Z006.datum581.prime⟩
noncomputable def split : SplitData 668209 where
  t0 := Elkies28.K28Z006.datum581.translatedRoot
  t1 := Elkies28.K28Z006.datum582.translatedRoot
  t2 := Elkies28.K28Z006.datum583.translatedRoot
  exponent := Elkies28.K28Z006.datum581.exponent
  root0 := Elkies28.K28Z006.datum581.root
  root1 := Elkies28.K28Z006.datum582.root
  root2 := Elkies28.K28Z006.datum583.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142639)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53998, by decide⟩ ⟨53999, by decide⟩ ⟨54000, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142639) = [(53998, 2), (53999, 2), (54000, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum581 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum582 ∈ Elkies28.K28C269.rawData := by simp [Elkies28.K28C269.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum583 ∈ Elkies28.K28C270.rawData := by simp [Elkies28.K28C270.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum581 (mem269 Elkies28.K28Z006.datum581 hm0) ⟨53998, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum582 (mem269 Elkies28.K28Z006.datum582 hm1) ⟨53999, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum583 (mem270 Elkies28.K28Z006.datum583 hm2) ⟨54000, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142639

namespace Row142640
local instance : Fact (Nat.Prime 668509) := ⟨Elkies28.K28Z006.datum587.prime⟩
noncomputable def split : SplitData 668509 where
  t0 := Elkies28.K28Z006.datum587.translatedRoot
  t1 := Elkies28.K28Z006.datum588.translatedRoot
  t2 := Elkies28.K28Z006.datum589.translatedRoot
  exponent := Elkies28.K28Z006.datum587.exponent
  root0 := Elkies28.K28Z006.datum587.root
  root1 := Elkies28.K28Z006.datum588.root
  root2 := Elkies28.K28Z006.datum589.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142640)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54004, by decide⟩ ⟨54005, by decide⟩ ⟨54006, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142640) = [(54004, 2), (54005, 2), (54006, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum587 ∈ Elkies28.K28C270.rawData := by simp [Elkies28.K28C270.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum588 ∈ Elkies28.K28C270.rawData := by simp [Elkies28.K28C270.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum589 ∈ Elkies28.K28C270.rawData := by simp [Elkies28.K28C270.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum587 (mem270 Elkies28.K28Z006.datum587 hm0) ⟨54004, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum588 (mem270 Elkies28.K28Z006.datum588 hm1) ⟨54005, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum589 (mem270 Elkies28.K28Z006.datum589 hm2) ⟨54006, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142640

namespace Row142641
local instance : Fact (Nat.Prime 668543) := ⟨Elkies28.K28Z006.datum590.prime⟩
noncomputable def split : SplitData 668543 where
  t0 := Elkies28.K28Z006.datum590.translatedRoot
  t1 := Elkies28.K28Z006.datum591.translatedRoot
  t2 := Elkies28.K28Z006.datum592.translatedRoot
  exponent := Elkies28.K28Z006.datum590.exponent
  root0 := Elkies28.K28Z006.datum590.root
  root1 := Elkies28.K28Z006.datum591.root
  root2 := Elkies28.K28Z006.datum592.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142641)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54007, by decide⟩ ⟨54008, by decide⟩ ⟨54009, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142641) = [(54007, 2), (54008, 2), (54009, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum590 ∈ Elkies28.K28C270.rawData := by simp [Elkies28.K28C270.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum591 ∈ Elkies28.K28C270.rawData := by simp [Elkies28.K28C270.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum592 ∈ Elkies28.K28C270.rawData := by simp [Elkies28.K28C270.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum590 (mem270 Elkies28.K28Z006.datum590 hm0) ⟨54007, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum591 (mem270 Elkies28.K28Z006.datum591 hm1) ⟨54008, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum592 (mem270 Elkies28.K28Z006.datum592 hm2) ⟨54009, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142641

namespace Row142642
local instance : Fact (Nat.Prime 668599) := ⟨Elkies28.K28Z006.datum595.prime⟩
noncomputable def split : SplitData 668599 where
  t0 := Elkies28.K28Z006.datum595.translatedRoot
  t1 := Elkies28.K28Z006.datum596.translatedRoot
  t2 := Elkies28.K28Z006.datum597.translatedRoot
  exponent := Elkies28.K28Z006.datum595.exponent
  root0 := Elkies28.K28Z006.datum595.root
  root1 := Elkies28.K28Z006.datum596.root
  root2 := Elkies28.K28Z006.datum597.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142642)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54012, by decide⟩ ⟨54013, by decide⟩ ⟨54014, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142642) = [(54012, 2), (54013, 2), (54014, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum595 ∈ Elkies28.K28C270.rawData := by simp [Elkies28.K28C270.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum596 ∈ Elkies28.K28C270.rawData := by simp [Elkies28.K28C270.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum597 ∈ Elkies28.K28C270.rawData := by simp [Elkies28.K28C270.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum595 (mem270 Elkies28.K28Z006.datum595 hm0) ⟨54012, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum596 (mem270 Elkies28.K28Z006.datum596 hm1) ⟨54013, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum597 (mem270 Elkies28.K28Z006.datum597 hm2) ⟨54014, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142642

namespace Row142643
local instance : Fact (Nat.Prime 668687) := ⟨Elkies28.K28Z006.datum601.prime⟩
noncomputable def split : SplitData 668687 where
  t0 := Elkies28.K28Z006.datum601.translatedRoot
  t1 := Elkies28.K28Z006.datum602.translatedRoot
  t2 := Elkies28.K28Z006.datum603.translatedRoot
  exponent := Elkies28.K28Z006.datum601.exponent
  root0 := Elkies28.K28Z006.datum601.root
  root1 := Elkies28.K28Z006.datum602.root
  root2 := Elkies28.K28Z006.datum603.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142643)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54018, by decide⟩ ⟨54019, by decide⟩ ⟨54020, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142643) = [(54018, 2), (54019, 2), (54020, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum601 ∈ Elkies28.K28C270.rawData := by simp [Elkies28.K28C270.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum602 ∈ Elkies28.K28C270.rawData := by simp [Elkies28.K28C270.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum603 ∈ Elkies28.K28C270.rawData := by simp [Elkies28.K28C270.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum601 (mem270 Elkies28.K28Z006.datum601 hm0) ⟨54018, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum602 (mem270 Elkies28.K28Z006.datum602 hm1) ⟨54019, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum603 (mem270 Elkies28.K28Z006.datum603 hm2) ⟨54020, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142643

namespace Row142644
local instance : Fact (Nat.Prime 668869) := ⟨Elkies28.K28Z006.datum615.prime⟩
noncomputable def split : SplitData 668869 where
  t0 := Elkies28.K28Z006.datum615.translatedRoot
  t1 := Elkies28.K28Z006.datum616.translatedRoot
  t2 := Elkies28.K28Z006.datum617.translatedRoot
  exponent := Elkies28.K28Z006.datum615.exponent
  root0 := Elkies28.K28Z006.datum615.root
  root1 := Elkies28.K28Z006.datum616.root
  root2 := Elkies28.K28Z006.datum617.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142644)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54032, by decide⟩ ⟨54033, by decide⟩ ⟨54034, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142644) = [(54032, 2), (54033, 2), (54034, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum615 ∈ Elkies28.K28C270.rawData := by simp [Elkies28.K28C270.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum616 ∈ Elkies28.K28C270.rawData := by simp [Elkies28.K28C270.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum617 ∈ Elkies28.K28C270.rawData := by simp [Elkies28.K28C270.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum615 (mem270 Elkies28.K28Z006.datum615 hm0) ⟨54032, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum616 (mem270 Elkies28.K28Z006.datum616 hm1) ⟨54033, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum617 (mem270 Elkies28.K28Z006.datum617 hm2) ⟨54034, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142644

namespace Row142645
local instance : Fact (Nat.Prime 668963) := ⟨Elkies28.K28Z006.datum622.prime⟩
noncomputable def split : SplitData 668963 where
  t0 := Elkies28.K28Z006.datum622.translatedRoot
  t1 := Elkies28.K28Z006.datum623.translatedRoot
  t2 := Elkies28.K28Z006.datum624.translatedRoot
  exponent := Elkies28.K28Z006.datum622.exponent
  root0 := Elkies28.K28Z006.datum622.root
  root1 := Elkies28.K28Z006.datum623.root
  root2 := Elkies28.K28Z006.datum624.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142645)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54039, by decide⟩ ⟨54040, by decide⟩ ⟨54041, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142645) = [(54039, 2), (54040, 2), (54041, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum622 ∈ Elkies28.K28C270.rawData := by simp [Elkies28.K28C270.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum623 ∈ Elkies28.K28C270.rawData := by simp [Elkies28.K28C270.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum624 ∈ Elkies28.K28C270.rawData := by simp [Elkies28.K28C270.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum622 (mem270 Elkies28.K28Z006.datum622 hm0) ⟨54039, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum623 (mem270 Elkies28.K28Z006.datum623 hm1) ⟨54040, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum624 (mem270 Elkies28.K28Z006.datum624 hm2) ⟨54041, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142645

namespace Row142646
local instance : Fact (Nat.Prime 668989) := ⟨Elkies28.K28Z006.datum625.prime⟩
noncomputable def split : SplitData 668989 where
  t0 := Elkies28.K28Z006.datum625.translatedRoot
  t1 := Elkies28.K28Z006.datum626.translatedRoot
  t2 := Elkies28.K28Z006.datum627.translatedRoot
  exponent := Elkies28.K28Z006.datum625.exponent
  root0 := Elkies28.K28Z006.datum625.root
  root1 := Elkies28.K28Z006.datum626.root
  root2 := Elkies28.K28Z006.datum627.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142646)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54042, by decide⟩ ⟨54043, by decide⟩ ⟨54044, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142646) = [(54042, 2), (54043, 2), (54044, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum625 ∈ Elkies28.K28C270.rawData := by simp [Elkies28.K28C270.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum626 ∈ Elkies28.K28C270.rawData := by simp [Elkies28.K28C270.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum627 ∈ Elkies28.K28C270.rawData := by simp [Elkies28.K28C270.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum625 (mem270 Elkies28.K28Z006.datum625 hm0) ⟨54042, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum626 (mem270 Elkies28.K28Z006.datum626 hm1) ⟨54043, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum627 (mem270 Elkies28.K28Z006.datum627 hm2) ⟨54044, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142646

namespace Row142647
local instance : Fact (Nat.Prime 669023) := ⟨Elkies28.K28Z006.datum629.prime⟩
noncomputable def split : SplitData 669023 where
  t0 := Elkies28.K28Z006.datum629.translatedRoot
  t1 := Elkies28.K28Z006.datum630.translatedRoot
  t2 := Elkies28.K28Z006.datum631.translatedRoot
  exponent := Elkies28.K28Z006.datum629.exponent
  root0 := Elkies28.K28Z006.datum629.root
  root1 := Elkies28.K28Z006.datum630.root
  root2 := Elkies28.K28Z006.datum631.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142647)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54046, by decide⟩ ⟨54047, by decide⟩ ⟨54048, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142647) = [(54046, 2), (54047, 2), (54048, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum629 ∈ Elkies28.K28C270.rawData := by simp [Elkies28.K28C270.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum630 ∈ Elkies28.K28C270.rawData := by simp [Elkies28.K28C270.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum631 ∈ Elkies28.K28C270.rawData := by simp [Elkies28.K28C270.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum629 (mem270 Elkies28.K28Z006.datum629 hm0) ⟨54046, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum630 (mem270 Elkies28.K28Z006.datum630 hm1) ⟨54047, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum631 (mem270 Elkies28.K28Z006.datum631 hm2) ⟨54048, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142647

def part000 : List (Fin 149155) := [rowFin 142548, rowFin 142549, rowFin 142550, rowFin 142551, rowFin 142552, rowFin 142553, rowFin 142554, rowFin 142555, rowFin 142556, rowFin 142557]

def part001 : List (Fin 149155) := [rowFin 142558, rowFin 142559, rowFin 142560, rowFin 142561, rowFin 142562, rowFin 142563, rowFin 142564, rowFin 142565, rowFin 142566, rowFin 142567]

def part002 : List (Fin 149155) := [rowFin 142568, rowFin 142569, rowFin 142570, rowFin 142571, rowFin 142572, rowFin 142573, rowFin 142574, rowFin 142575, rowFin 142576, rowFin 142577]

def part003 : List (Fin 149155) := [rowFin 142578, rowFin 142579, rowFin 142580, rowFin 142581, rowFin 142582, rowFin 142583, rowFin 142584, rowFin 142585, rowFin 142586, rowFin 142587]

def part004 : List (Fin 149155) := [rowFin 142588, rowFin 142589, rowFin 142590, rowFin 142591, rowFin 142592, rowFin 142593, rowFin 142594, rowFin 142595, rowFin 142596, rowFin 142597]

def part005 : List (Fin 149155) := [rowFin 142598, rowFin 142599, rowFin 142600, rowFin 142601, rowFin 142602, rowFin 142603, rowFin 142604, rowFin 142605, rowFin 142606, rowFin 142607]

def part006 : List (Fin 149155) := [rowFin 142608, rowFin 142609, rowFin 142610, rowFin 142611, rowFin 142612, rowFin 142613, rowFin 142614, rowFin 142615, rowFin 142616, rowFin 142617]

def part007 : List (Fin 149155) := [rowFin 142618, rowFin 142619, rowFin 142620, rowFin 142621, rowFin 142622, rowFin 142623, rowFin 142624, rowFin 142625, rowFin 142626, rowFin 142627]

def part008 : List (Fin 149155) := [rowFin 142628, rowFin 142629, rowFin 142630, rowFin 142631, rowFin 142632, rowFin 142633, rowFin 142634, rowFin 142635, rowFin 142636, rowFin 142637]

def part009 : List (Fin 149155) := [rowFin 142638, rowFin 142639, rowFin 142640, rowFin 142641, rowFin 142642, rowFin 142643, rowFin 142644, rowFin 142645, rowFin 142646, rowFin 142647]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142548.done (And.intro Row142549.done (And.intro Row142550.done (And.intro Row142551.done (And.intro Row142552.done (And.intro Row142553.done (And.intro Row142554.done (And.intro Row142555.done (And.intro Row142556.done (Row142557.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142558.done (And.intro Row142559.done (And.intro Row142560.done (And.intro Row142561.done (And.intro Row142562.done (And.intro Row142563.done (And.intro Row142564.done (And.intro Row142565.done (And.intro Row142566.done (Row142567.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142568.done (And.intro Row142569.done (And.intro Row142570.done (And.intro Row142571.done (And.intro Row142572.done (And.intro Row142573.done (And.intro Row142574.done (And.intro Row142575.done (And.intro Row142576.done (Row142577.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142578.done (And.intro Row142579.done (And.intro Row142580.done (And.intro Row142581.done (And.intro Row142582.done (And.intro Row142583.done (And.intro Row142584.done (And.intro Row142585.done (And.intro Row142586.done (Row142587.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142588.done (And.intro Row142589.done (And.intro Row142590.done (And.intro Row142591.done (And.intro Row142592.done (And.intro Row142593.done (And.intro Row142594.done (And.intro Row142595.done (And.intro Row142596.done (Row142597.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142598.done (And.intro Row142599.done (And.intro Row142600.done (And.intro Row142601.done (And.intro Row142602.done (And.intro Row142603.done (And.intro Row142604.done (And.intro Row142605.done (And.intro Row142606.done (Row142607.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142608.done (And.intro Row142609.done (And.intro Row142610.done (And.intro Row142611.done (And.intro Row142612.done (And.intro Row142613.done (And.intro Row142614.done (And.intro Row142615.done (And.intro Row142616.done (Row142617.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142618.done (And.intro Row142619.done (And.intro Row142620.done (And.intro Row142621.done (And.intro Row142622.done (And.intro Row142623.done (And.intro Row142624.done (And.intro Row142625.done (And.intro Row142626.done (Row142627.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142628.done (And.intro Row142629.done (And.intro Row142630.done (And.intro Row142631.done (And.intro Row142632.done (And.intro Row142633.done (And.intro Row142634.done (And.intro Row142635.done (And.intro Row142636.done (Row142637.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142638.done (And.intro Row142639.done (And.intro Row142640.done (And.intro Row142641.done (And.intro Row142642.done (And.intro Row142643.done (And.intro Row142644.done (And.intro Row142645.done (And.intro Row142646.done (Row142647.done)))))))))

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
end Elkies28.ScalarShards.G090
