import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Q067
import roots.K28Q068

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G075
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem221 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C221.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N003.rawData,
    Elkies28.K28T00N027.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))

private lemma mem222 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C222.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N003.rawData,
    Elkies28.K28T00N027.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr h)))))))))))))))

private lemma mem223 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C223.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N003.rawData,
    Elkies28.K28T00N027.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr h))))))))))))))

private lemma mem224 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C224.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N003.rawData,
    Elkies28.K28T00N028.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))))))))))))))))

namespace Row141048
local instance : Fact (Nat.Prime 537079) := ⟨Elkies28.K28Q067.datum044.prime⟩
noncomputable def split : SplitData 537079 where
  t0 := Elkies28.K28Q067.datum044.translatedRoot
  t1 := Elkies28.K28Q067.datum045.translatedRoot
  t2 := Elkies28.K28Q067.datum046.translatedRoot
  exponent := Elkies28.K28Q067.datum044.exponent
  root0 := Elkies28.K28Q067.datum044.root
  root1 := Elkies28.K28Q067.datum045.root
  root2 := Elkies28.K28Q067.datum046.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141048)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44261, by decide⟩ ⟨44262, by decide⟩ ⟨44263, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141048) = [(44261, 2), (44262, 2), (44263, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum044 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum045 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum046 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q067.datum044 (mem221 Elkies28.K28Q067.datum044 hm0) ⟨44261, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum045 (mem221 Elkies28.K28Q067.datum045 hm1) ⟨44262, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum046 (mem221 Elkies28.K28Q067.datum046 hm2) ⟨44263, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141048

namespace Row141049
local instance : Fact (Nat.Prime 537091) := ⟨Elkies28.K28Q067.datum047.prime⟩
noncomputable def split : SplitData 537091 where
  t0 := Elkies28.K28Q067.datum047.translatedRoot
  t1 := Elkies28.K28Q067.datum048.translatedRoot
  t2 := Elkies28.K28Q067.datum049.translatedRoot
  exponent := Elkies28.K28Q067.datum047.exponent
  root0 := Elkies28.K28Q067.datum047.root
  root1 := Elkies28.K28Q067.datum048.root
  root2 := Elkies28.K28Q067.datum049.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141049)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44264, by decide⟩ ⟨44265, by decide⟩ ⟨44266, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141049) = [(44264, 2), (44265, 2), (44266, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum047 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum048 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum049 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q067.datum047 (mem221 Elkies28.K28Q067.datum047 hm0) ⟨44264, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum048 (mem221 Elkies28.K28Q067.datum048 hm1) ⟨44265, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum049 (mem221 Elkies28.K28Q067.datum049 hm2) ⟨44266, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141049

namespace Row141050
local instance : Fact (Nat.Prime 537133) := ⟨Elkies28.K28Q067.datum050.prime⟩
noncomputable def split : SplitData 537133 where
  t0 := Elkies28.K28Q067.datum050.translatedRoot
  t1 := Elkies28.K28Q067.datum051.translatedRoot
  t2 := Elkies28.K28Q067.datum052.translatedRoot
  exponent := Elkies28.K28Q067.datum050.exponent
  root0 := Elkies28.K28Q067.datum050.root
  root1 := Elkies28.K28Q067.datum051.root
  root2 := Elkies28.K28Q067.datum052.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141050)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44267, by decide⟩ ⟨44268, by decide⟩ ⟨44269, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141050) = [(44267, 2), (44268, 2), (44269, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum050 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum051 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum052 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q067.datum050 (mem221 Elkies28.K28Q067.datum050 hm0) ⟨44267, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum051 (mem221 Elkies28.K28Q067.datum051 hm1) ⟨44268, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum052 (mem221 Elkies28.K28Q067.datum052 hm2) ⟨44269, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141050

namespace Row141051
local instance : Fact (Nat.Prime 537169) := ⟨Elkies28.K28Q067.datum055.prime⟩
noncomputable def split : SplitData 537169 where
  t0 := Elkies28.K28Q067.datum055.translatedRoot
  t1 := Elkies28.K28Q067.datum056.translatedRoot
  t2 := Elkies28.K28Q067.datum057.translatedRoot
  exponent := Elkies28.K28Q067.datum055.exponent
  root0 := Elkies28.K28Q067.datum055.root
  root1 := Elkies28.K28Q067.datum056.root
  root2 := Elkies28.K28Q067.datum057.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141051)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44272, by decide⟩ ⟨44273, by decide⟩ ⟨44274, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141051) = [(44272, 2), (44273, 2), (44274, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum055 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum056 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum057 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q067.datum055 (mem221 Elkies28.K28Q067.datum055 hm0) ⟨44272, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum056 (mem221 Elkies28.K28Q067.datum056 hm1) ⟨44273, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum057 (mem221 Elkies28.K28Q067.datum057 hm2) ⟨44274, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141051

namespace Row141052
local instance : Fact (Nat.Prime 537181) := ⟨Elkies28.K28Q067.datum058.prime⟩
noncomputable def split : SplitData 537181 where
  t0 := Elkies28.K28Q067.datum058.translatedRoot
  t1 := Elkies28.K28Q067.datum059.translatedRoot
  t2 := Elkies28.K28Q067.datum060.translatedRoot
  exponent := Elkies28.K28Q067.datum058.exponent
  root0 := Elkies28.K28Q067.datum058.root
  root1 := Elkies28.K28Q067.datum059.root
  root2 := Elkies28.K28Q067.datum060.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141052)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44275, by decide⟩ ⟨44276, by decide⟩ ⟨44277, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141052) = [(44275, 2), (44276, 2), (44277, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum058 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum059 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum060 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q067.datum058 (mem221 Elkies28.K28Q067.datum058 hm0) ⟨44275, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum059 (mem221 Elkies28.K28Q067.datum059 hm1) ⟨44276, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum060 (mem221 Elkies28.K28Q067.datum060 hm2) ⟨44277, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141052

namespace Row141053
local instance : Fact (Nat.Prime 537197) := ⟨Elkies28.K28Q067.datum061.prime⟩
noncomputable def split : SplitData 537197 where
  t0 := Elkies28.K28Q067.datum061.translatedRoot
  t1 := Elkies28.K28Q067.datum062.translatedRoot
  t2 := Elkies28.K28Q067.datum063.translatedRoot
  exponent := Elkies28.K28Q067.datum061.exponent
  root0 := Elkies28.K28Q067.datum061.root
  root1 := Elkies28.K28Q067.datum062.root
  root2 := Elkies28.K28Q067.datum063.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141053)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44278, by decide⟩ ⟨44279, by decide⟩ ⟨44280, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141053) = [(44278, 2), (44279, 2), (44280, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum061 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum062 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum063 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q067.datum061 (mem221 Elkies28.K28Q067.datum061 hm0) ⟨44278, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum062 (mem221 Elkies28.K28Q067.datum062 hm1) ⟨44279, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum063 (mem221 Elkies28.K28Q067.datum063 hm2) ⟨44280, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141053

namespace Row141054
local instance : Fact (Nat.Prime 537241) := ⟨Elkies28.K28Q067.datum065.prime⟩
noncomputable def split : SplitData 537241 where
  t0 := Elkies28.K28Q067.datum065.translatedRoot
  t1 := Elkies28.K28Q067.datum066.translatedRoot
  t2 := Elkies28.K28Q067.datum067.translatedRoot
  exponent := Elkies28.K28Q067.datum065.exponent
  root0 := Elkies28.K28Q067.datum065.root
  root1 := Elkies28.K28Q067.datum066.root
  root2 := Elkies28.K28Q067.datum067.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141054)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44282, by decide⟩ ⟨44283, by decide⟩ ⟨44284, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141054) = [(44282, 2), (44283, 2), (44284, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum065 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum066 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum067 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q067.datum065 (mem221 Elkies28.K28Q067.datum065 hm0) ⟨44282, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum066 (mem221 Elkies28.K28Q067.datum066 hm1) ⟨44283, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum067 (mem221 Elkies28.K28Q067.datum067 hm2) ⟨44284, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141054

namespace Row141055
local instance : Fact (Nat.Prime 537269) := ⟨Elkies28.K28Q067.datum068.prime⟩
noncomputable def split : SplitData 537269 where
  t0 := Elkies28.K28Q067.datum068.translatedRoot
  t1 := Elkies28.K28Q067.datum069.translatedRoot
  t2 := Elkies28.K28Q067.datum070.translatedRoot
  exponent := Elkies28.K28Q067.datum068.exponent
  root0 := Elkies28.K28Q067.datum068.root
  root1 := Elkies28.K28Q067.datum069.root
  root2 := Elkies28.K28Q067.datum070.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141055)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44285, by decide⟩ ⟨44286, by decide⟩ ⟨44287, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141055) = [(44285, 2), (44286, 2), (44287, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum068 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum069 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum070 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q067.datum068 (mem221 Elkies28.K28Q067.datum068 hm0) ⟨44285, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum069 (mem221 Elkies28.K28Q067.datum069 hm1) ⟨44286, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum070 (mem221 Elkies28.K28Q067.datum070 hm2) ⟨44287, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141055

namespace Row141056
local instance : Fact (Nat.Prime 537281) := ⟨Elkies28.K28Q067.datum071.prime⟩
noncomputable def split : SplitData 537281 where
  t0 := Elkies28.K28Q067.datum071.translatedRoot
  t1 := Elkies28.K28Q067.datum072.translatedRoot
  t2 := Elkies28.K28Q067.datum073.translatedRoot
  exponent := Elkies28.K28Q067.datum071.exponent
  root0 := Elkies28.K28Q067.datum071.root
  root1 := Elkies28.K28Q067.datum072.root
  root2 := Elkies28.K28Q067.datum073.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141056)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44288, by decide⟩ ⟨44289, by decide⟩ ⟨44290, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141056) = [(44288, 2), (44289, 2), (44290, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum071 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum072 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum073 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q067.datum071 (mem221 Elkies28.K28Q067.datum071 hm0) ⟨44288, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum072 (mem221 Elkies28.K28Q067.datum072 hm1) ⟨44289, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum073 (mem221 Elkies28.K28Q067.datum073 hm2) ⟨44290, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141056

namespace Row141057
local instance : Fact (Nat.Prime 537307) := ⟨Elkies28.K28Q067.datum074.prime⟩
noncomputable def split : SplitData 537307 where
  t0 := Elkies28.K28Q067.datum074.translatedRoot
  t1 := Elkies28.K28Q067.datum075.translatedRoot
  t2 := Elkies28.K28Q067.datum076.translatedRoot
  exponent := Elkies28.K28Q067.datum074.exponent
  root0 := Elkies28.K28Q067.datum074.root
  root1 := Elkies28.K28Q067.datum075.root
  root2 := Elkies28.K28Q067.datum076.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141057)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44291, by decide⟩ ⟨44292, by decide⟩ ⟨44293, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141057) = [(44291, 2), (44292, 2), (44293, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum074 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum075 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum076 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q067.datum074 (mem221 Elkies28.K28Q067.datum074 hm0) ⟨44291, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum075 (mem221 Elkies28.K28Q067.datum075 hm1) ⟨44292, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum076 (mem221 Elkies28.K28Q067.datum076 hm2) ⟨44293, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141057

namespace Row141058
local instance : Fact (Nat.Prime 537569) := ⟨Elkies28.K28Q067.datum085.prime⟩
noncomputable def split : SplitData 537569 where
  t0 := Elkies28.K28Q067.datum085.translatedRoot
  t1 := Elkies28.K28Q067.datum086.translatedRoot
  t2 := Elkies28.K28Q067.datum087.translatedRoot
  exponent := Elkies28.K28Q067.datum085.exponent
  root0 := Elkies28.K28Q067.datum085.root
  root1 := Elkies28.K28Q067.datum086.root
  root2 := Elkies28.K28Q067.datum087.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141058)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44302, by decide⟩ ⟨44303, by decide⟩ ⟨44304, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141058) = [(44302, 2), (44303, 2), (44304, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum085 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum086 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum087 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q067.datum085 (mem221 Elkies28.K28Q067.datum085 hm0) ⟨44302, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum086 (mem221 Elkies28.K28Q067.datum086 hm1) ⟨44303, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum087 (mem221 Elkies28.K28Q067.datum087 hm2) ⟨44304, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141058

namespace Row141059
local instance : Fact (Nat.Prime 537673) := ⟨Elkies28.K28Q067.datum092.prime⟩
noncomputable def split : SplitData 537673 where
  t0 := Elkies28.K28Q067.datum092.translatedRoot
  t1 := Elkies28.K28Q067.datum093.translatedRoot
  t2 := Elkies28.K28Q067.datum094.translatedRoot
  exponent := Elkies28.K28Q067.datum092.exponent
  root0 := Elkies28.K28Q067.datum092.root
  root1 := Elkies28.K28Q067.datum093.root
  root2 := Elkies28.K28Q067.datum094.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141059)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44309, by decide⟩ ⟨44310, by decide⟩ ⟨44311, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141059) = [(44309, 2), (44310, 2), (44311, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum092 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum093 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum094 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q067.datum092 (mem221 Elkies28.K28Q067.datum092 hm0) ⟨44309, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum093 (mem221 Elkies28.K28Q067.datum093 hm1) ⟨44310, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum094 (mem221 Elkies28.K28Q067.datum094 hm2) ⟨44311, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141059

namespace Row141060
local instance : Fact (Nat.Prime 537703) := ⟨Elkies28.K28Q067.datum096.prime⟩
noncomputable def split : SplitData 537703 where
  t0 := Elkies28.K28Q067.datum096.translatedRoot
  t1 := Elkies28.K28Q067.datum097.translatedRoot
  t2 := Elkies28.K28Q067.datum098.translatedRoot
  exponent := Elkies28.K28Q067.datum096.exponent
  root0 := Elkies28.K28Q067.datum096.root
  root1 := Elkies28.K28Q067.datum097.root
  root2 := Elkies28.K28Q067.datum098.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141060)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44313, by decide⟩ ⟨44314, by decide⟩ ⟨44315, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141060) = [(44313, 2), (44314, 2), (44315, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum096 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum097 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum098 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q067.datum096 (mem221 Elkies28.K28Q067.datum096 hm0) ⟨44313, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum097 (mem221 Elkies28.K28Q067.datum097 hm1) ⟨44314, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum098 (mem221 Elkies28.K28Q067.datum098 hm2) ⟨44315, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141060

namespace Row141061
local instance : Fact (Nat.Prime 537743) := ⟨Elkies28.K28Q067.datum100.prime⟩
noncomputable def split : SplitData 537743 where
  t0 := Elkies28.K28Q067.datum100.translatedRoot
  t1 := Elkies28.K28Q067.datum101.translatedRoot
  t2 := Elkies28.K28Q067.datum102.translatedRoot
  exponent := Elkies28.K28Q067.datum100.exponent
  root0 := Elkies28.K28Q067.datum100.root
  root1 := Elkies28.K28Q067.datum101.root
  root2 := Elkies28.K28Q067.datum102.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141061)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44317, by decide⟩ ⟨44318, by decide⟩ ⟨44319, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141061) = [(44317, 2), (44318, 2), (44319, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum100 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum101 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum102 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q067.datum100 (mem221 Elkies28.K28Q067.datum100 hm0) ⟨44317, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum101 (mem221 Elkies28.K28Q067.datum101 hm1) ⟨44318, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum102 (mem221 Elkies28.K28Q067.datum102 hm2) ⟨44319, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141061

namespace Row141062
local instance : Fact (Nat.Prime 537769) := ⟨Elkies28.K28Q067.datum104.prime⟩
noncomputable def split : SplitData 537769 where
  t0 := Elkies28.K28Q067.datum104.translatedRoot
  t1 := Elkies28.K28Q067.datum105.translatedRoot
  t2 := Elkies28.K28Q067.datum106.translatedRoot
  exponent := Elkies28.K28Q067.datum104.exponent
  root0 := Elkies28.K28Q067.datum104.root
  root1 := Elkies28.K28Q067.datum105.root
  root2 := Elkies28.K28Q067.datum106.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141062)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44321, by decide⟩ ⟨44322, by decide⟩ ⟨44323, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141062) = [(44321, 2), (44322, 2), (44323, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum104 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum105 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum106 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q067.datum104 (mem221 Elkies28.K28Q067.datum104 hm0) ⟨44321, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum105 (mem221 Elkies28.K28Q067.datum105 hm1) ⟨44322, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum106 (mem221 Elkies28.K28Q067.datum106 hm2) ⟨44323, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141062

namespace Row141063
local instance : Fact (Nat.Prime 537781) := ⟨Elkies28.K28Q067.datum108.prime⟩
noncomputable def split : SplitData 537781 where
  t0 := Elkies28.K28Q067.datum108.translatedRoot
  t1 := Elkies28.K28Q067.datum109.translatedRoot
  t2 := Elkies28.K28Q067.datum110.translatedRoot
  exponent := Elkies28.K28Q067.datum108.exponent
  root0 := Elkies28.K28Q067.datum108.root
  root1 := Elkies28.K28Q067.datum109.root
  root2 := Elkies28.K28Q067.datum110.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141063)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44325, by decide⟩ ⟨44326, by decide⟩ ⟨44327, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141063) = [(44325, 2), (44326, 2), (44327, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum108 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum109 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum110 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q067.datum108 (mem221 Elkies28.K28Q067.datum108 hm0) ⟨44325, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum109 (mem221 Elkies28.K28Q067.datum109 hm1) ⟨44326, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum110 (mem221 Elkies28.K28Q067.datum110 hm2) ⟨44327, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141063

namespace Row141064
local instance : Fact (Nat.Prime 537841) := ⟨Elkies28.K28Q067.datum112.prime⟩
noncomputable def split : SplitData 537841 where
  t0 := Elkies28.K28Q067.datum112.translatedRoot
  t1 := Elkies28.K28Q067.datum113.translatedRoot
  t2 := Elkies28.K28Q067.datum114.translatedRoot
  exponent := Elkies28.K28Q067.datum112.exponent
  root0 := Elkies28.K28Q067.datum112.root
  root1 := Elkies28.K28Q067.datum113.root
  root2 := Elkies28.K28Q067.datum114.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141064)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44329, by decide⟩ ⟨44330, by decide⟩ ⟨44331, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141064) = [(44329, 2), (44330, 2), (44331, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum112 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum113 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum114 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q067.datum112 (mem221 Elkies28.K28Q067.datum112 hm0) ⟨44329, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum113 (mem221 Elkies28.K28Q067.datum113 hm1) ⟨44330, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum114 (mem221 Elkies28.K28Q067.datum114 hm2) ⟨44331, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141064

namespace Row141065
local instance : Fact (Nat.Prime 537883) := ⟨Elkies28.K28Q067.datum116.prime⟩
noncomputable def split : SplitData 537883 where
  t0 := Elkies28.K28Q067.datum116.translatedRoot
  t1 := Elkies28.K28Q067.datum117.translatedRoot
  t2 := Elkies28.K28Q067.datum118.translatedRoot
  exponent := Elkies28.K28Q067.datum116.exponent
  root0 := Elkies28.K28Q067.datum116.root
  root1 := Elkies28.K28Q067.datum117.root
  root2 := Elkies28.K28Q067.datum118.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141065)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44333, by decide⟩ ⟨44334, by decide⟩ ⟨44335, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141065) = [(44333, 2), (44334, 2), (44335, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum116 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum117 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum118 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q067.datum116 (mem221 Elkies28.K28Q067.datum116 hm0) ⟨44333, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum117 (mem221 Elkies28.K28Q067.datum117 hm1) ⟨44334, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum118 (mem221 Elkies28.K28Q067.datum118 hm2) ⟨44335, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141065

namespace Row141066
local instance : Fact (Nat.Prime 537913) := ⟨Elkies28.K28Q067.datum120.prime⟩
noncomputable def split : SplitData 537913 where
  t0 := Elkies28.K28Q067.datum120.translatedRoot
  t1 := Elkies28.K28Q067.datum121.translatedRoot
  t2 := Elkies28.K28Q067.datum122.translatedRoot
  exponent := Elkies28.K28Q067.datum120.exponent
  root0 := Elkies28.K28Q067.datum120.root
  root1 := Elkies28.K28Q067.datum121.root
  root2 := Elkies28.K28Q067.datum122.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141066)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44337, by decide⟩ ⟨44338, by decide⟩ ⟨44339, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141066) = [(44337, 2), (44338, 2), (44339, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum120 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum121 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum122 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q067.datum120 (mem221 Elkies28.K28Q067.datum120 hm0) ⟨44337, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum121 (mem221 Elkies28.K28Q067.datum121 hm1) ⟨44338, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum122 (mem221 Elkies28.K28Q067.datum122 hm2) ⟨44339, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141066

namespace Row141067
local instance : Fact (Nat.Prime 538001) := ⟨Elkies28.K28Q067.datum125.prime⟩
noncomputable def split : SplitData 538001 where
  t0 := Elkies28.K28Q067.datum125.translatedRoot
  t1 := Elkies28.K28Q067.datum126.translatedRoot
  t2 := Elkies28.K28Q067.datum127.translatedRoot
  exponent := Elkies28.K28Q067.datum125.exponent
  root0 := Elkies28.K28Q067.datum125.root
  root1 := Elkies28.K28Q067.datum126.root
  root2 := Elkies28.K28Q067.datum127.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141067)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44342, by decide⟩ ⟨44343, by decide⟩ ⟨44344, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141067) = [(44342, 2), (44343, 2), (44344, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum125 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum126 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum127 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q067.datum125 (mem221 Elkies28.K28Q067.datum125 hm0) ⟨44342, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum126 (mem221 Elkies28.K28Q067.datum126 hm1) ⟨44343, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum127 (mem221 Elkies28.K28Q067.datum127 hm2) ⟨44344, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141067

namespace Row141068
local instance : Fact (Nat.Prime 538259) := ⟨Elkies28.K28Q067.datum137.prime⟩
noncomputable def split : SplitData 538259 where
  t0 := Elkies28.K28Q067.datum137.translatedRoot
  t1 := Elkies28.K28Q067.datum138.translatedRoot
  t2 := Elkies28.K28Q067.datum139.translatedRoot
  exponent := Elkies28.K28Q067.datum137.exponent
  root0 := Elkies28.K28Q067.datum137.root
  root1 := Elkies28.K28Q067.datum138.root
  root2 := Elkies28.K28Q067.datum139.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141068)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44354, by decide⟩ ⟨44355, by decide⟩ ⟨44356, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141068) = [(44354, 2), (44355, 2), (44356, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum137 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum138 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum139 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q067.datum137 (mem221 Elkies28.K28Q067.datum137 hm0) ⟨44354, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum138 (mem221 Elkies28.K28Q067.datum138 hm1) ⟨44355, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum139 (mem221 Elkies28.K28Q067.datum139 hm2) ⟨44356, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141068

namespace Row141069
local instance : Fact (Nat.Prime 538267) := ⟨Elkies28.K28Q067.datum140.prime⟩
noncomputable def split : SplitData 538267 where
  t0 := Elkies28.K28Q067.datum140.translatedRoot
  t1 := Elkies28.K28Q067.datum141.translatedRoot
  t2 := Elkies28.K28Q067.datum142.translatedRoot
  exponent := Elkies28.K28Q067.datum140.exponent
  root0 := Elkies28.K28Q067.datum140.root
  root1 := Elkies28.K28Q067.datum141.root
  root2 := Elkies28.K28Q067.datum142.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141069)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44357, by decide⟩ ⟨44358, by decide⟩ ⟨44359, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141069) = [(44357, 2), (44358, 2), (44359, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum140 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum141 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum142 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q067.datum140 (mem221 Elkies28.K28Q067.datum140 hm0) ⟨44357, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum141 (mem221 Elkies28.K28Q067.datum141 hm1) ⟨44358, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum142 (mem221 Elkies28.K28Q067.datum142 hm2) ⟨44359, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141069

namespace Row141070
local instance : Fact (Nat.Prime 538297) := ⟨Elkies28.K28Q067.datum143.prime⟩
noncomputable def split : SplitData 538297 where
  t0 := Elkies28.K28Q067.datum143.translatedRoot
  t1 := Elkies28.K28Q067.datum144.translatedRoot
  t2 := Elkies28.K28Q067.datum145.translatedRoot
  exponent := Elkies28.K28Q067.datum143.exponent
  root0 := Elkies28.K28Q067.datum143.root
  root1 := Elkies28.K28Q067.datum144.root
  root2 := Elkies28.K28Q067.datum145.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141070)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44360, by decide⟩ ⟨44361, by decide⟩ ⟨44362, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141070) = [(44360, 2), (44361, 2), (44362, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum143 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum144 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum145 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q067.datum143 (mem221 Elkies28.K28Q067.datum143 hm0) ⟨44360, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum144 (mem221 Elkies28.K28Q067.datum144 hm1) ⟨44361, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum145 (mem221 Elkies28.K28Q067.datum145 hm2) ⟨44362, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141070

namespace Row141071
local instance : Fact (Nat.Prime 538481) := ⟨Elkies28.K28Q067.datum152.prime⟩
noncomputable def split : SplitData 538481 where
  t0 := Elkies28.K28Q067.datum152.translatedRoot
  t1 := Elkies28.K28Q067.datum153.translatedRoot
  t2 := Elkies28.K28Q067.datum154.translatedRoot
  exponent := Elkies28.K28Q067.datum152.exponent
  root0 := Elkies28.K28Q067.datum152.root
  root1 := Elkies28.K28Q067.datum153.root
  root2 := Elkies28.K28Q067.datum154.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141071)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44369, by decide⟩ ⟨44370, by decide⟩ ⟨44371, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141071) = [(44369, 2), (44370, 2), (44371, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum152 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum153 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum154 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q067.datum152 (mem221 Elkies28.K28Q067.datum152 hm0) ⟨44369, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum153 (mem221 Elkies28.K28Q067.datum153 hm1) ⟨44370, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum154 (mem221 Elkies28.K28Q067.datum154 hm2) ⟨44371, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141071

namespace Row141072
local instance : Fact (Nat.Prime 538513) := ⟨Elkies28.K28Q067.datum156.prime⟩
noncomputable def split : SplitData 538513 where
  t0 := Elkies28.K28Q067.datum156.translatedRoot
  t1 := Elkies28.K28Q067.datum157.translatedRoot
  t2 := Elkies28.K28Q067.datum158.translatedRoot
  exponent := Elkies28.K28Q067.datum156.exponent
  root0 := Elkies28.K28Q067.datum156.root
  root1 := Elkies28.K28Q067.datum157.root
  root2 := Elkies28.K28Q067.datum158.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141072)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44373, by decide⟩ ⟨44374, by decide⟩ ⟨44375, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141072) = [(44373, 2), (44374, 2), (44375, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum156 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum157 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum158 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q067.datum156 (mem221 Elkies28.K28Q067.datum156 hm0) ⟨44373, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum157 (mem221 Elkies28.K28Q067.datum157 hm1) ⟨44374, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum158 (mem221 Elkies28.K28Q067.datum158 hm2) ⟨44375, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141072

namespace Row141073
local instance : Fact (Nat.Prime 538519) := ⟨Elkies28.K28Q067.datum159.prime⟩
noncomputable def split : SplitData 538519 where
  t0 := Elkies28.K28Q067.datum159.translatedRoot
  t1 := Elkies28.K28Q067.datum160.translatedRoot
  t2 := Elkies28.K28Q067.datum161.translatedRoot
  exponent := Elkies28.K28Q067.datum159.exponent
  root0 := Elkies28.K28Q067.datum159.root
  root1 := Elkies28.K28Q067.datum160.root
  root2 := Elkies28.K28Q067.datum161.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141073)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44376, by decide⟩ ⟨44377, by decide⟩ ⟨44378, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141073) = [(44376, 2), (44377, 2), (44378, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum159 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum160 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum161 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q067.datum159 (mem221 Elkies28.K28Q067.datum159 hm0) ⟨44376, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum160 (mem221 Elkies28.K28Q067.datum160 hm1) ⟨44377, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum161 (mem221 Elkies28.K28Q067.datum161 hm2) ⟨44378, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141073

namespace Row141074
local instance : Fact (Nat.Prime 538649) := ⟨Elkies28.K28Q067.datum168.prime⟩
noncomputable def split : SplitData 538649 where
  t0 := Elkies28.K28Q067.datum168.translatedRoot
  t1 := Elkies28.K28Q067.datum169.translatedRoot
  t2 := Elkies28.K28Q067.datum170.translatedRoot
  exponent := Elkies28.K28Q067.datum168.exponent
  root0 := Elkies28.K28Q067.datum168.root
  root1 := Elkies28.K28Q067.datum169.root
  root2 := Elkies28.K28Q067.datum170.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141074)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44385, by decide⟩ ⟨44386, by decide⟩ ⟨44387, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141074) = [(44385, 2), (44386, 2), (44387, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum168 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum169 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum170 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q067.datum168 (mem221 Elkies28.K28Q067.datum168 hm0) ⟨44385, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum169 (mem221 Elkies28.K28Q067.datum169 hm1) ⟨44386, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum170 (mem221 Elkies28.K28Q067.datum170 hm2) ⟨44387, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141074

namespace Row141075
local instance : Fact (Nat.Prime 538763) := ⟨Elkies28.K28Q067.datum174.prime⟩
noncomputable def split : SplitData 538763 where
  t0 := Elkies28.K28Q067.datum174.translatedRoot
  t1 := Elkies28.K28Q067.datum175.translatedRoot
  t2 := Elkies28.K28Q067.datum176.translatedRoot
  exponent := Elkies28.K28Q067.datum174.exponent
  root0 := Elkies28.K28Q067.datum174.root
  root1 := Elkies28.K28Q067.datum175.root
  root2 := Elkies28.K28Q067.datum176.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141075)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44391, by decide⟩ ⟨44392, by decide⟩ ⟨44393, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141075) = [(44391, 2), (44392, 2), (44393, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum174 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum175 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum176 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q067.datum174 (mem221 Elkies28.K28Q067.datum174 hm0) ⟨44391, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum175 (mem221 Elkies28.K28Q067.datum175 hm1) ⟨44392, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum176 (mem221 Elkies28.K28Q067.datum176 hm2) ⟨44393, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141075

namespace Row141076
local instance : Fact (Nat.Prime 538771) := ⟨Elkies28.K28Q067.datum177.prime⟩
noncomputable def split : SplitData 538771 where
  t0 := Elkies28.K28Q067.datum177.translatedRoot
  t1 := Elkies28.K28Q067.datum178.translatedRoot
  t2 := Elkies28.K28Q067.datum179.translatedRoot
  exponent := Elkies28.K28Q067.datum177.exponent
  root0 := Elkies28.K28Q067.datum177.root
  root1 := Elkies28.K28Q067.datum178.root
  root2 := Elkies28.K28Q067.datum179.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141076)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44394, by decide⟩ ⟨44395, by decide⟩ ⟨44396, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141076) = [(44394, 2), (44395, 2), (44396, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum177 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum178 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum179 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q067.datum177 (mem221 Elkies28.K28Q067.datum177 hm0) ⟨44394, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum178 (mem221 Elkies28.K28Q067.datum178 hm1) ⟨44395, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum179 (mem221 Elkies28.K28Q067.datum179 hm2) ⟨44396, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141076

namespace Row141077
local instance : Fact (Nat.Prime 538841) := ⟨Elkies28.K28Q067.datum185.prime⟩
noncomputable def split : SplitData 538841 where
  t0 := Elkies28.K28Q067.datum185.translatedRoot
  t1 := Elkies28.K28Q067.datum186.translatedRoot
  t2 := Elkies28.K28Q067.datum187.translatedRoot
  exponent := Elkies28.K28Q067.datum185.exponent
  root0 := Elkies28.K28Q067.datum185.root
  root1 := Elkies28.K28Q067.datum186.root
  root2 := Elkies28.K28Q067.datum187.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141077)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44402, by decide⟩ ⟨44403, by decide⟩ ⟨44404, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141077) = [(44402, 2), (44403, 2), (44404, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum185 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum186 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum187 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q067.datum185 (mem222 Elkies28.K28Q067.datum185 hm0) ⟨44402, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum186 (mem222 Elkies28.K28Q067.datum186 hm1) ⟨44403, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum187 (mem222 Elkies28.K28Q067.datum187 hm2) ⟨44404, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141077

namespace Row141078
local instance : Fact (Nat.Prime 538927) := ⟨Elkies28.K28Q067.datum191.prime⟩
noncomputable def split : SplitData 538927 where
  t0 := Elkies28.K28Q067.datum191.translatedRoot
  t1 := Elkies28.K28Q067.datum192.translatedRoot
  t2 := Elkies28.K28Q067.datum193.translatedRoot
  exponent := Elkies28.K28Q067.datum191.exponent
  root0 := Elkies28.K28Q067.datum191.root
  root1 := Elkies28.K28Q067.datum192.root
  root2 := Elkies28.K28Q067.datum193.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141078)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44408, by decide⟩ ⟨44409, by decide⟩ ⟨44410, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141078) = [(44408, 2), (44409, 2), (44410, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum191 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum192 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum193 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q067.datum191 (mem222 Elkies28.K28Q067.datum191 hm0) ⟨44408, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum192 (mem222 Elkies28.K28Q067.datum192 hm1) ⟨44409, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum193 (mem222 Elkies28.K28Q067.datum193 hm2) ⟨44410, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141078

namespace Row141079
local instance : Fact (Nat.Prime 539047) := ⟨Elkies28.K28Q067.datum199.prime⟩
noncomputable def split : SplitData 539047 where
  t0 := Elkies28.K28Q067.datum199.translatedRoot
  t1 := Elkies28.K28Q067.datum200.translatedRoot
  t2 := Elkies28.K28Q067.datum201.translatedRoot
  exponent := Elkies28.K28Q067.datum199.exponent
  root0 := Elkies28.K28Q067.datum199.root
  root1 := Elkies28.K28Q067.datum200.root
  root2 := Elkies28.K28Q067.datum201.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141079)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44416, by decide⟩ ⟨44417, by decide⟩ ⟨44418, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141079) = [(44416, 2), (44417, 2), (44418, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum199 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum200 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum201 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q067.datum199 (mem222 Elkies28.K28Q067.datum199 hm0) ⟨44416, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum200 (mem222 Elkies28.K28Q067.datum200 hm1) ⟨44417, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum201 (mem222 Elkies28.K28Q067.datum201 hm2) ⟨44418, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141079

namespace Row141080
local instance : Fact (Nat.Prime 539093) := ⟨Elkies28.K28Q067.datum203.prime⟩
noncomputable def split : SplitData 539093 where
  t0 := Elkies28.K28Q067.datum203.translatedRoot
  t1 := Elkies28.K28Q067.datum204.translatedRoot
  t2 := Elkies28.K28Q067.datum205.translatedRoot
  exponent := Elkies28.K28Q067.datum203.exponent
  root0 := Elkies28.K28Q067.datum203.root
  root1 := Elkies28.K28Q067.datum204.root
  root2 := Elkies28.K28Q067.datum205.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141080)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44420, by decide⟩ ⟨44421, by decide⟩ ⟨44422, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141080) = [(44420, 2), (44421, 2), (44422, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum203 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum204 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum205 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q067.datum203 (mem222 Elkies28.K28Q067.datum203 hm0) ⟨44420, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum204 (mem222 Elkies28.K28Q067.datum204 hm1) ⟨44421, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum205 (mem222 Elkies28.K28Q067.datum205 hm2) ⟨44422, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141080

namespace Row141081
local instance : Fact (Nat.Prime 539113) := ⟨Elkies28.K28Q067.datum209.prime⟩
noncomputable def split : SplitData 539113 where
  t0 := Elkies28.K28Q067.datum209.translatedRoot
  t1 := Elkies28.K28Q067.datum210.translatedRoot
  t2 := Elkies28.K28Q067.datum211.translatedRoot
  exponent := Elkies28.K28Q067.datum209.exponent
  root0 := Elkies28.K28Q067.datum209.root
  root1 := Elkies28.K28Q067.datum210.root
  root2 := Elkies28.K28Q067.datum211.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141081)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44426, by decide⟩ ⟨44427, by decide⟩ ⟨44428, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141081) = [(44426, 2), (44427, 2), (44428, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum209 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum210 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum211 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q067.datum209 (mem222 Elkies28.K28Q067.datum209 hm0) ⟨44426, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum210 (mem222 Elkies28.K28Q067.datum210 hm1) ⟨44427, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum211 (mem222 Elkies28.K28Q067.datum211 hm2) ⟨44428, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141081

namespace Row141082
local instance : Fact (Nat.Prime 539141) := ⟨Elkies28.K28Q067.datum212.prime⟩
noncomputable def split : SplitData 539141 where
  t0 := Elkies28.K28Q067.datum212.translatedRoot
  t1 := Elkies28.K28Q067.datum213.translatedRoot
  t2 := Elkies28.K28Q067.datum214.translatedRoot
  exponent := Elkies28.K28Q067.datum212.exponent
  root0 := Elkies28.K28Q067.datum212.root
  root1 := Elkies28.K28Q067.datum213.root
  root2 := Elkies28.K28Q067.datum214.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141082)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44429, by decide⟩ ⟨44430, by decide⟩ ⟨44431, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141082) = [(44429, 2), (44430, 2), (44431, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum212 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum213 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum214 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q067.datum212 (mem222 Elkies28.K28Q067.datum212 hm0) ⟨44429, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum213 (mem222 Elkies28.K28Q067.datum213 hm1) ⟨44430, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum214 (mem222 Elkies28.K28Q067.datum214 hm2) ⟨44431, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141082

namespace Row141083
local instance : Fact (Nat.Prime 539159) := ⟨Elkies28.K28Q067.datum216.prime⟩
noncomputable def split : SplitData 539159 where
  t0 := Elkies28.K28Q067.datum216.translatedRoot
  t1 := Elkies28.K28Q067.datum217.translatedRoot
  t2 := Elkies28.K28Q067.datum218.translatedRoot
  exponent := Elkies28.K28Q067.datum216.exponent
  root0 := Elkies28.K28Q067.datum216.root
  root1 := Elkies28.K28Q067.datum217.root
  root2 := Elkies28.K28Q067.datum218.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141083)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44433, by decide⟩ ⟨44434, by decide⟩ ⟨44435, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141083) = [(44433, 2), (44434, 2), (44435, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum216 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum217 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum218 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q067.datum216 (mem222 Elkies28.K28Q067.datum216 hm0) ⟨44433, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum217 (mem222 Elkies28.K28Q067.datum217 hm1) ⟨44434, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum218 (mem222 Elkies28.K28Q067.datum218 hm2) ⟨44435, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141083

namespace Row141084
local instance : Fact (Nat.Prime 539237) := ⟨Elkies28.K28Q067.datum224.prime⟩
noncomputable def split : SplitData 539237 where
  t0 := Elkies28.K28Q067.datum224.translatedRoot
  t1 := Elkies28.K28Q067.datum225.translatedRoot
  t2 := Elkies28.K28Q067.datum226.translatedRoot
  exponent := Elkies28.K28Q067.datum224.exponent
  root0 := Elkies28.K28Q067.datum224.root
  root1 := Elkies28.K28Q067.datum225.root
  root2 := Elkies28.K28Q067.datum226.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141084)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44441, by decide⟩ ⟨44442, by decide⟩ ⟨44443, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141084) = [(44441, 2), (44442, 2), (44443, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum224 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum225 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum226 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q067.datum224 (mem222 Elkies28.K28Q067.datum224 hm0) ⟨44441, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum225 (mem222 Elkies28.K28Q067.datum225 hm1) ⟨44442, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum226 (mem222 Elkies28.K28Q067.datum226 hm2) ⟨44443, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141084

namespace Row141085
local instance : Fact (Nat.Prime 539321) := ⟨Elkies28.K28Q067.datum232.prime⟩
noncomputable def split : SplitData 539321 where
  t0 := Elkies28.K28Q067.datum232.translatedRoot
  t1 := Elkies28.K28Q067.datum233.translatedRoot
  t2 := Elkies28.K28Q067.datum234.translatedRoot
  exponent := Elkies28.K28Q067.datum232.exponent
  root0 := Elkies28.K28Q067.datum232.root
  root1 := Elkies28.K28Q067.datum233.root
  root2 := Elkies28.K28Q067.datum234.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141085)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44449, by decide⟩ ⟨44450, by decide⟩ ⟨44451, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141085) = [(44449, 2), (44450, 2), (44451, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum232 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum233 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum234 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q067.datum232 (mem222 Elkies28.K28Q067.datum232 hm0) ⟨44449, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum233 (mem222 Elkies28.K28Q067.datum233 hm1) ⟨44450, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum234 (mem222 Elkies28.K28Q067.datum234 hm2) ⟨44451, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141085

namespace Row141086
local instance : Fact (Nat.Prime 539347) := ⟨Elkies28.K28Q067.datum236.prime⟩
noncomputable def split : SplitData 539347 where
  t0 := Elkies28.K28Q067.datum236.translatedRoot
  t1 := Elkies28.K28Q067.datum237.translatedRoot
  t2 := Elkies28.K28Q067.datum238.translatedRoot
  exponent := Elkies28.K28Q067.datum236.exponent
  root0 := Elkies28.K28Q067.datum236.root
  root1 := Elkies28.K28Q067.datum237.root
  root2 := Elkies28.K28Q067.datum238.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141086)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44453, by decide⟩ ⟨44454, by decide⟩ ⟨44455, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141086) = [(44453, 2), (44454, 2), (44455, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum236 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum237 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum238 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q067.datum236 (mem222 Elkies28.K28Q067.datum236 hm0) ⟨44453, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum237 (mem222 Elkies28.K28Q067.datum237 hm1) ⟨44454, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum238 (mem222 Elkies28.K28Q067.datum238 hm2) ⟨44455, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141086

namespace Row141087
local instance : Fact (Nat.Prime 539479) := ⟨Elkies28.K28Q067.datum244.prime⟩
noncomputable def split : SplitData 539479 where
  t0 := Elkies28.K28Q067.datum244.translatedRoot
  t1 := Elkies28.K28Q067.datum245.translatedRoot
  t2 := Elkies28.K28Q067.datum246.translatedRoot
  exponent := Elkies28.K28Q067.datum244.exponent
  root0 := Elkies28.K28Q067.datum244.root
  root1 := Elkies28.K28Q067.datum245.root
  root2 := Elkies28.K28Q067.datum246.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141087)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44461, by decide⟩ ⟨44462, by decide⟩ ⟨44463, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141087) = [(44461, 2), (44462, 2), (44463, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum244 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum245 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum246 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q067.datum244 (mem222 Elkies28.K28Q067.datum244 hm0) ⟨44461, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum245 (mem222 Elkies28.K28Q067.datum245 hm1) ⟨44462, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum246 (mem222 Elkies28.K28Q067.datum246 hm2) ⟨44463, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141087

namespace Row141088
local instance : Fact (Nat.Prime 539501) := ⟨Elkies28.K28Q067.datum247.prime⟩
noncomputable def split : SplitData 539501 where
  t0 := Elkies28.K28Q067.datum247.translatedRoot
  t1 := Elkies28.K28Q067.datum248.translatedRoot
  t2 := Elkies28.K28Q067.datum249.translatedRoot
  exponent := Elkies28.K28Q067.datum247.exponent
  root0 := Elkies28.K28Q067.datum247.root
  root1 := Elkies28.K28Q067.datum248.root
  root2 := Elkies28.K28Q067.datum249.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141088)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44464, by decide⟩ ⟨44465, by decide⟩ ⟨44466, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141088) = [(44464, 2), (44465, 2), (44466, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum247 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum248 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum249 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q067.datum247 (mem222 Elkies28.K28Q067.datum247 hm0) ⟨44464, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum248 (mem222 Elkies28.K28Q067.datum248 hm1) ⟨44465, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum249 (mem222 Elkies28.K28Q067.datum249 hm2) ⟨44466, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141088

namespace Row141089
local instance : Fact (Nat.Prime 539507) := ⟨Elkies28.K28Q067.datum250.prime⟩
noncomputable def split : SplitData 539507 where
  t0 := Elkies28.K28Q067.datum250.translatedRoot
  t1 := Elkies28.K28Q067.datum251.translatedRoot
  t2 := Elkies28.K28Q067.datum252.translatedRoot
  exponent := Elkies28.K28Q067.datum250.exponent
  root0 := Elkies28.K28Q067.datum250.root
  root1 := Elkies28.K28Q067.datum251.root
  root2 := Elkies28.K28Q067.datum252.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141089)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44467, by decide⟩ ⟨44468, by decide⟩ ⟨44469, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141089) = [(44467, 2), (44468, 2), (44469, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum250 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum251 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum252 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q067.datum250 (mem222 Elkies28.K28Q067.datum250 hm0) ⟨44467, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum251 (mem222 Elkies28.K28Q067.datum251 hm1) ⟨44468, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum252 (mem222 Elkies28.K28Q067.datum252 hm2) ⟨44469, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141089

namespace Row141090
local instance : Fact (Nat.Prime 539509) := ⟨Elkies28.K28Q067.datum253.prime⟩
noncomputable def split : SplitData 539509 where
  t0 := Elkies28.K28Q067.datum253.translatedRoot
  t1 := Elkies28.K28Q067.datum254.translatedRoot
  t2 := Elkies28.K28Q067.datum255.translatedRoot
  exponent := Elkies28.K28Q067.datum253.exponent
  root0 := Elkies28.K28Q067.datum253.root
  root1 := Elkies28.K28Q067.datum254.root
  root2 := Elkies28.K28Q067.datum255.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141090)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44470, by decide⟩ ⟨44471, by decide⟩ ⟨44472, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141090) = [(44470, 2), (44471, 2), (44472, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum253 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum254 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum255 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q067.datum253 (mem222 Elkies28.K28Q067.datum253 hm0) ⟨44470, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum254 (mem222 Elkies28.K28Q067.datum254 hm1) ⟨44471, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum255 (mem222 Elkies28.K28Q067.datum255 hm2) ⟨44472, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141090

namespace Row141091
local instance : Fact (Nat.Prime 539573) := ⟨Elkies28.K28Q067.datum256.prime⟩
noncomputable def split : SplitData 539573 where
  t0 := Elkies28.K28Q067.datum256.translatedRoot
  t1 := Elkies28.K28Q067.datum257.translatedRoot
  t2 := Elkies28.K28Q067.datum258.translatedRoot
  exponent := Elkies28.K28Q067.datum256.exponent
  root0 := Elkies28.K28Q067.datum256.root
  root1 := Elkies28.K28Q067.datum257.root
  root2 := Elkies28.K28Q067.datum258.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141091)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44473, by decide⟩ ⟨44474, by decide⟩ ⟨44475, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141091) = [(44473, 2), (44474, 2), (44475, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum256 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum257 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum258 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q067.datum256 (mem222 Elkies28.K28Q067.datum256 hm0) ⟨44473, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum257 (mem222 Elkies28.K28Q067.datum257 hm1) ⟨44474, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum258 (mem222 Elkies28.K28Q067.datum258 hm2) ⟨44475, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141091

namespace Row141092
local instance : Fact (Nat.Prime 539687) := ⟨Elkies28.K28Q067.datum264.prime⟩
noncomputable def split : SplitData 539687 where
  t0 := Elkies28.K28Q067.datum264.translatedRoot
  t1 := Elkies28.K28Q067.datum265.translatedRoot
  t2 := Elkies28.K28Q067.datum266.translatedRoot
  exponent := Elkies28.K28Q067.datum264.exponent
  root0 := Elkies28.K28Q067.datum264.root
  root1 := Elkies28.K28Q067.datum265.root
  root2 := Elkies28.K28Q067.datum266.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141092)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44481, by decide⟩ ⟨44482, by decide⟩ ⟨44483, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141092) = [(44481, 2), (44482, 2), (44483, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum264 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum265 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum266 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q067.datum264 (mem222 Elkies28.K28Q067.datum264 hm0) ⟨44481, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum265 (mem222 Elkies28.K28Q067.datum265 hm1) ⟨44482, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum266 (mem222 Elkies28.K28Q067.datum266 hm2) ⟨44483, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141092

namespace Row141093
local instance : Fact (Nat.Prime 539713) := ⟨Elkies28.K28Q067.datum268.prime⟩
noncomputable def split : SplitData 539713 where
  t0 := Elkies28.K28Q067.datum268.translatedRoot
  t1 := Elkies28.K28Q067.datum269.translatedRoot
  t2 := Elkies28.K28Q067.datum270.translatedRoot
  exponent := Elkies28.K28Q067.datum268.exponent
  root0 := Elkies28.K28Q067.datum268.root
  root1 := Elkies28.K28Q067.datum269.root
  root2 := Elkies28.K28Q067.datum270.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141093)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44485, by decide⟩ ⟨44486, by decide⟩ ⟨44487, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141093) = [(44485, 2), (44486, 2), (44487, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum268 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum269 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum270 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q067.datum268 (mem222 Elkies28.K28Q067.datum268 hm0) ⟨44485, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum269 (mem222 Elkies28.K28Q067.datum269 hm1) ⟨44486, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum270 (mem222 Elkies28.K28Q067.datum270 hm2) ⟨44487, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141093

namespace Row141094
local instance : Fact (Nat.Prime 539761) := ⟨Elkies28.K28Q067.datum273.prime⟩
noncomputable def split : SplitData 539761 where
  t0 := Elkies28.K28Q067.datum273.translatedRoot
  t1 := Elkies28.K28Q067.datum274.translatedRoot
  t2 := Elkies28.K28Q067.datum275.translatedRoot
  exponent := Elkies28.K28Q067.datum273.exponent
  root0 := Elkies28.K28Q067.datum273.root
  root1 := Elkies28.K28Q067.datum274.root
  root2 := Elkies28.K28Q067.datum275.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141094)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44490, by decide⟩ ⟨44491, by decide⟩ ⟨44492, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141094) = [(44490, 2), (44491, 2), (44492, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum273 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum274 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum275 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q067.datum273 (mem222 Elkies28.K28Q067.datum273 hm0) ⟨44490, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum274 (mem222 Elkies28.K28Q067.datum274 hm1) ⟨44491, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum275 (mem222 Elkies28.K28Q067.datum275 hm2) ⟨44492, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141094

namespace Row141095
local instance : Fact (Nat.Prime 539899) := ⟨Elkies28.K28Q067.datum282.prime⟩
noncomputable def split : SplitData 539899 where
  t0 := Elkies28.K28Q067.datum282.translatedRoot
  t1 := Elkies28.K28Q067.datum283.translatedRoot
  t2 := Elkies28.K28Q067.datum284.translatedRoot
  exponent := Elkies28.K28Q067.datum282.exponent
  root0 := Elkies28.K28Q067.datum282.root
  root1 := Elkies28.K28Q067.datum283.root
  root2 := Elkies28.K28Q067.datum284.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141095)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44499, by decide⟩ ⟨44500, by decide⟩ ⟨44501, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141095) = [(44499, 2), (44500, 2), (44501, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum282 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum283 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum284 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q067.datum282 (mem222 Elkies28.K28Q067.datum282 hm0) ⟨44499, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum283 (mem222 Elkies28.K28Q067.datum283 hm1) ⟨44500, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum284 (mem222 Elkies28.K28Q067.datum284 hm2) ⟨44501, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141095

namespace Row141096
local instance : Fact (Nat.Prime 539993) := ⟨Elkies28.K28Q067.datum287.prime⟩
noncomputable def split : SplitData 539993 where
  t0 := Elkies28.K28Q067.datum287.translatedRoot
  t1 := Elkies28.K28Q067.datum288.translatedRoot
  t2 := Elkies28.K28Q067.datum289.translatedRoot
  exponent := Elkies28.K28Q067.datum287.exponent
  root0 := Elkies28.K28Q067.datum287.root
  root1 := Elkies28.K28Q067.datum288.root
  root2 := Elkies28.K28Q067.datum289.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141096)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44504, by decide⟩ ⟨44505, by decide⟩ ⟨44506, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141096) = [(44504, 2), (44505, 2), (44506, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum287 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum288 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum289 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q067.datum287 (mem222 Elkies28.K28Q067.datum287 hm0) ⟨44504, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum288 (mem222 Elkies28.K28Q067.datum288 hm1) ⟨44505, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum289 (mem222 Elkies28.K28Q067.datum289 hm2) ⟨44506, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141096

namespace Row141097
local instance : Fact (Nat.Prime 540041) := ⟨Elkies28.K28Q067.datum290.prime⟩
noncomputable def split : SplitData 540041 where
  t0 := Elkies28.K28Q067.datum290.translatedRoot
  t1 := Elkies28.K28Q067.datum291.translatedRoot
  t2 := Elkies28.K28Q067.datum292.translatedRoot
  exponent := Elkies28.K28Q067.datum290.exponent
  root0 := Elkies28.K28Q067.datum290.root
  root1 := Elkies28.K28Q067.datum291.root
  root2 := Elkies28.K28Q067.datum292.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141097)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44507, by decide⟩ ⟨44508, by decide⟩ ⟨44509, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141097) = [(44507, 2), (44508, 2), (44509, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum290 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum291 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum292 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q067.datum290 (mem222 Elkies28.K28Q067.datum290 hm0) ⟨44507, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum291 (mem222 Elkies28.K28Q067.datum291 hm1) ⟨44508, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum292 (mem222 Elkies28.K28Q067.datum292 hm2) ⟨44509, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141097

namespace Row141098
local instance : Fact (Nat.Prime 540061) := ⟨Elkies28.K28Q067.datum293.prime⟩
noncomputable def split : SplitData 540061 where
  t0 := Elkies28.K28Q067.datum293.translatedRoot
  t1 := Elkies28.K28Q067.datum294.translatedRoot
  t2 := Elkies28.K28Q067.datum295.translatedRoot
  exponent := Elkies28.K28Q067.datum293.exponent
  root0 := Elkies28.K28Q067.datum293.root
  root1 := Elkies28.K28Q067.datum294.root
  root2 := Elkies28.K28Q067.datum295.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141098)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44510, by decide⟩ ⟨44511, by decide⟩ ⟨44512, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141098) = [(44510, 2), (44511, 2), (44512, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum293 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum294 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum295 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q067.datum293 (mem222 Elkies28.K28Q067.datum293 hm0) ⟨44510, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum294 (mem222 Elkies28.K28Q067.datum294 hm1) ⟨44511, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum295 (mem222 Elkies28.K28Q067.datum295 hm2) ⟨44512, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141098

namespace Row141099
local instance : Fact (Nat.Prime 540139) := ⟨Elkies28.K28Q067.datum298.prime⟩
noncomputable def split : SplitData 540139 where
  t0 := Elkies28.K28Q067.datum298.translatedRoot
  t1 := Elkies28.K28Q067.datum299.translatedRoot
  t2 := Elkies28.K28Q067.datum300.translatedRoot
  exponent := Elkies28.K28Q067.datum298.exponent
  root0 := Elkies28.K28Q067.datum298.root
  root1 := Elkies28.K28Q067.datum299.root
  root2 := Elkies28.K28Q067.datum300.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141099)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44515, by decide⟩ ⟨44516, by decide⟩ ⟨44517, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141099) = [(44515, 2), (44516, 2), (44517, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum298 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum299 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum300 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q067.datum298 (mem222 Elkies28.K28Q067.datum298 hm0) ⟨44515, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum299 (mem222 Elkies28.K28Q067.datum299 hm1) ⟨44516, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum300 (mem222 Elkies28.K28Q067.datum300 hm2) ⟨44517, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141099

namespace Row141100
local instance : Fact (Nat.Prime 540269) := ⟨Elkies28.K28Q067.datum309.prime⟩
noncomputable def split : SplitData 540269 where
  t0 := Elkies28.K28Q067.datum309.translatedRoot
  t1 := Elkies28.K28Q067.datum310.translatedRoot
  t2 := Elkies28.K28Q067.datum311.translatedRoot
  exponent := Elkies28.K28Q067.datum309.exponent
  root0 := Elkies28.K28Q067.datum309.root
  root1 := Elkies28.K28Q067.datum310.root
  root2 := Elkies28.K28Q067.datum311.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141100)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44526, by decide⟩ ⟨44527, by decide⟩ ⟨44528, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141100) = [(44526, 2), (44527, 2), (44528, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum309 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum310 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum311 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q067.datum309 (mem222 Elkies28.K28Q067.datum309 hm0) ⟨44526, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum310 (mem222 Elkies28.K28Q067.datum310 hm1) ⟨44527, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum311 (mem222 Elkies28.K28Q067.datum311 hm2) ⟨44528, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141100

namespace Row141101
local instance : Fact (Nat.Prime 540383) := ⟨Elkies28.K28Q067.datum316.prime⟩
noncomputable def split : SplitData 540383 where
  t0 := Elkies28.K28Q067.datum316.translatedRoot
  t1 := Elkies28.K28Q067.datum317.translatedRoot
  t2 := Elkies28.K28Q067.datum318.translatedRoot
  exponent := Elkies28.K28Q067.datum316.exponent
  root0 := Elkies28.K28Q067.datum316.root
  root1 := Elkies28.K28Q067.datum317.root
  root2 := Elkies28.K28Q067.datum318.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141101)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44533, by decide⟩ ⟨44534, by decide⟩ ⟨44535, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141101) = [(44533, 2), (44534, 2), (44535, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum316 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum317 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum318 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q067.datum316 (mem222 Elkies28.K28Q067.datum316 hm0) ⟨44533, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum317 (mem222 Elkies28.K28Q067.datum317 hm1) ⟨44534, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum318 (mem222 Elkies28.K28Q067.datum318 hm2) ⟨44535, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141101

namespace Row141102
local instance : Fact (Nat.Prime 540461) := ⟨Elkies28.K28Q067.datum322.prime⟩
noncomputable def split : SplitData 540461 where
  t0 := Elkies28.K28Q067.datum322.translatedRoot
  t1 := Elkies28.K28Q067.datum323.translatedRoot
  t2 := Elkies28.K28Q067.datum324.translatedRoot
  exponent := Elkies28.K28Q067.datum322.exponent
  root0 := Elkies28.K28Q067.datum322.root
  root1 := Elkies28.K28Q067.datum323.root
  root2 := Elkies28.K28Q067.datum324.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141102)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44539, by decide⟩ ⟨44540, by decide⟩ ⟨44541, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141102) = [(44539, 2), (44540, 2), (44541, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum322 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum323 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum324 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q067.datum322 (mem222 Elkies28.K28Q067.datum322 hm0) ⟨44539, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum323 (mem222 Elkies28.K28Q067.datum323 hm1) ⟨44540, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum324 (mem222 Elkies28.K28Q067.datum324 hm2) ⟨44541, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141102

namespace Row141103
local instance : Fact (Nat.Prime 540541) := ⟨Elkies28.K28Q067.datum327.prime⟩
noncomputable def split : SplitData 540541 where
  t0 := Elkies28.K28Q067.datum327.translatedRoot
  t1 := Elkies28.K28Q067.datum328.translatedRoot
  t2 := Elkies28.K28Q067.datum329.translatedRoot
  exponent := Elkies28.K28Q067.datum327.exponent
  root0 := Elkies28.K28Q067.datum327.root
  root1 := Elkies28.K28Q067.datum328.root
  root2 := Elkies28.K28Q067.datum329.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141103)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44544, by decide⟩ ⟨44545, by decide⟩ ⟨44546, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141103) = [(44544, 2), (44545, 2), (44546, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum327 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum328 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum329 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q067.datum327 (mem222 Elkies28.K28Q067.datum327 hm0) ⟨44544, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum328 (mem222 Elkies28.K28Q067.datum328 hm1) ⟨44545, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum329 (mem222 Elkies28.K28Q067.datum329 hm2) ⟨44546, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141103

namespace Row141104
local instance : Fact (Nat.Prime 540557) := ⟨Elkies28.K28Q067.datum330.prime⟩
noncomputable def split : SplitData 540557 where
  t0 := Elkies28.K28Q067.datum330.translatedRoot
  t1 := Elkies28.K28Q067.datum331.translatedRoot
  t2 := Elkies28.K28Q067.datum332.translatedRoot
  exponent := Elkies28.K28Q067.datum330.exponent
  root0 := Elkies28.K28Q067.datum330.root
  root1 := Elkies28.K28Q067.datum331.root
  root2 := Elkies28.K28Q067.datum332.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141104)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44547, by decide⟩ ⟨44548, by decide⟩ ⟨44549, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141104) = [(44547, 2), (44548, 2), (44549, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum330 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum331 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum332 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q067.datum330 (mem222 Elkies28.K28Q067.datum330 hm0) ⟨44547, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum331 (mem222 Elkies28.K28Q067.datum331 hm1) ⟨44548, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum332 (mem222 Elkies28.K28Q067.datum332 hm2) ⟨44549, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141104

namespace Row141105
local instance : Fact (Nat.Prime 540559) := ⟨Elkies28.K28Q067.datum333.prime⟩
noncomputable def split : SplitData 540559 where
  t0 := Elkies28.K28Q067.datum333.translatedRoot
  t1 := Elkies28.K28Q067.datum334.translatedRoot
  t2 := Elkies28.K28Q067.datum335.translatedRoot
  exponent := Elkies28.K28Q067.datum333.exponent
  root0 := Elkies28.K28Q067.datum333.root
  root1 := Elkies28.K28Q067.datum334.root
  root2 := Elkies28.K28Q067.datum335.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141105)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44550, by decide⟩ ⟨44551, by decide⟩ ⟨44552, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141105) = [(44550, 2), (44551, 2), (44552, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum333 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum334 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum335 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q067.datum333 (mem222 Elkies28.K28Q067.datum333 hm0) ⟨44550, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum334 (mem222 Elkies28.K28Q067.datum334 hm1) ⟨44551, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum335 (mem222 Elkies28.K28Q067.datum335 hm2) ⟨44552, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141105

namespace Row141106
local instance : Fact (Nat.Prime 540629) := ⟨Elkies28.K28Q067.datum340.prime⟩
noncomputable def split : SplitData 540629 where
  t0 := Elkies28.K28Q067.datum340.translatedRoot
  t1 := Elkies28.K28Q067.datum341.translatedRoot
  t2 := Elkies28.K28Q067.datum342.translatedRoot
  exponent := Elkies28.K28Q067.datum340.exponent
  root0 := Elkies28.K28Q067.datum340.root
  root1 := Elkies28.K28Q067.datum341.root
  root2 := Elkies28.K28Q067.datum342.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141106)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44557, by decide⟩ ⟨44558, by decide⟩ ⟨44559, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141106) = [(44557, 2), (44558, 2), (44559, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum340 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum341 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum342 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q067.datum340 (mem222 Elkies28.K28Q067.datum340 hm0) ⟨44557, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum341 (mem222 Elkies28.K28Q067.datum341 hm1) ⟨44558, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum342 (mem222 Elkies28.K28Q067.datum342 hm2) ⟨44559, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141106

namespace Row141107
local instance : Fact (Nat.Prime 540703) := ⟨Elkies28.K28Q067.datum348.prime⟩
noncomputable def split : SplitData 540703 where
  t0 := Elkies28.K28Q067.datum348.translatedRoot
  t1 := Elkies28.K28Q067.datum349.translatedRoot
  t2 := Elkies28.K28Q067.datum350.translatedRoot
  exponent := Elkies28.K28Q067.datum348.exponent
  root0 := Elkies28.K28Q067.datum348.root
  root1 := Elkies28.K28Q067.datum349.root
  root2 := Elkies28.K28Q067.datum350.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141107)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44565, by decide⟩ ⟨44566, by decide⟩ ⟨44567, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141107) = [(44565, 2), (44566, 2), (44567, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum348 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum349 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum350 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q067.datum348 (mem222 Elkies28.K28Q067.datum348 hm0) ⟨44565, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum349 (mem222 Elkies28.K28Q067.datum349 hm1) ⟨44566, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum350 (mem222 Elkies28.K28Q067.datum350 hm2) ⟨44567, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141107

namespace Row141108
local instance : Fact (Nat.Prime 540751) := ⟨Elkies28.K28Q067.datum352.prime⟩
noncomputable def split : SplitData 540751 where
  t0 := Elkies28.K28Q067.datum352.translatedRoot
  t1 := Elkies28.K28Q067.datum353.translatedRoot
  t2 := Elkies28.K28Q067.datum354.translatedRoot
  exponent := Elkies28.K28Q067.datum352.exponent
  root0 := Elkies28.K28Q067.datum352.root
  root1 := Elkies28.K28Q067.datum353.root
  root2 := Elkies28.K28Q067.datum354.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141108)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44569, by decide⟩ ⟨44570, by decide⟩ ⟨44571, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141108) = [(44569, 2), (44570, 2), (44571, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum352 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum353 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum354 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q067.datum352 (mem222 Elkies28.K28Q067.datum352 hm0) ⟨44569, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum353 (mem222 Elkies28.K28Q067.datum353 hm1) ⟨44570, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum354 (mem222 Elkies28.K28Q067.datum354 hm2) ⟨44571, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141108

namespace Row141109
local instance : Fact (Nat.Prime 540773) := ⟨Elkies28.K28Q067.datum355.prime⟩
noncomputable def split : SplitData 540773 where
  t0 := Elkies28.K28Q067.datum355.translatedRoot
  t1 := Elkies28.K28Q067.datum356.translatedRoot
  t2 := Elkies28.K28Q067.datum357.translatedRoot
  exponent := Elkies28.K28Q067.datum355.exponent
  root0 := Elkies28.K28Q067.datum355.root
  root1 := Elkies28.K28Q067.datum356.root
  root2 := Elkies28.K28Q067.datum357.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141109)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44572, by decide⟩ ⟨44573, by decide⟩ ⟨44574, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141109) = [(44572, 2), (44573, 2), (44574, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum355 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum356 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum357 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q067.datum355 (mem222 Elkies28.K28Q067.datum355 hm0) ⟨44572, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum356 (mem222 Elkies28.K28Q067.datum356 hm1) ⟨44573, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum357 (mem222 Elkies28.K28Q067.datum357 hm2) ⟨44574, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141109

namespace Row141110
local instance : Fact (Nat.Prime 541061) := ⟨Elkies28.K28Q067.datum368.prime⟩
noncomputable def split : SplitData 541061 where
  t0 := Elkies28.K28Q067.datum368.translatedRoot
  t1 := Elkies28.K28Q067.datum369.translatedRoot
  t2 := Elkies28.K28Q067.datum370.translatedRoot
  exponent := Elkies28.K28Q067.datum368.exponent
  root0 := Elkies28.K28Q067.datum368.root
  root1 := Elkies28.K28Q067.datum369.root
  root2 := Elkies28.K28Q067.datum370.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141110)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44585, by decide⟩ ⟨44586, by decide⟩ ⟨44587, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141110) = [(44585, 2), (44586, 2), (44587, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum368 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum369 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum370 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q067.datum368 (mem222 Elkies28.K28Q067.datum368 hm0) ⟨44585, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum369 (mem222 Elkies28.K28Q067.datum369 hm1) ⟨44586, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum370 (mem222 Elkies28.K28Q067.datum370 hm2) ⟨44587, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141110

namespace Row141111
local instance : Fact (Nat.Prime 541129) := ⟨Elkies28.K28Q067.datum372.prime⟩
noncomputable def split : SplitData 541129 where
  t0 := Elkies28.K28Q067.datum372.translatedRoot
  t1 := Elkies28.K28Q067.datum373.translatedRoot
  t2 := Elkies28.K28Q067.datum374.translatedRoot
  exponent := Elkies28.K28Q067.datum372.exponent
  root0 := Elkies28.K28Q067.datum372.root
  root1 := Elkies28.K28Q067.datum373.root
  root2 := Elkies28.K28Q067.datum374.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141111)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44589, by decide⟩ ⟨44590, by decide⟩ ⟨44591, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141111) = [(44589, 2), (44590, 2), (44591, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum372 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum373 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum374 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q067.datum372 (mem222 Elkies28.K28Q067.datum372 hm0) ⟨44589, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum373 (mem222 Elkies28.K28Q067.datum373 hm1) ⟨44590, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum374 (mem222 Elkies28.K28Q067.datum374 hm2) ⟨44591, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141111

namespace Row141112
local instance : Fact (Nat.Prime 541133) := ⟨Elkies28.K28Q067.datum375.prime⟩
noncomputable def split : SplitData 541133 where
  t0 := Elkies28.K28Q067.datum375.translatedRoot
  t1 := Elkies28.K28Q067.datum376.translatedRoot
  t2 := Elkies28.K28Q067.datum377.translatedRoot
  exponent := Elkies28.K28Q067.datum375.exponent
  root0 := Elkies28.K28Q067.datum375.root
  root1 := Elkies28.K28Q067.datum376.root
  root2 := Elkies28.K28Q067.datum377.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141112)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44592, by decide⟩ ⟨44593, by decide⟩ ⟨44594, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141112) = [(44592, 2), (44593, 2), (44594, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum375 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum376 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum377 ∈ Elkies28.K28C222.rawData := by simp [Elkies28.K28C222.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q067.datum375 (mem222 Elkies28.K28Q067.datum375 hm0) ⟨44592, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum376 (mem222 Elkies28.K28Q067.datum376 hm1) ⟨44593, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum377 (mem222 Elkies28.K28Q067.datum377 hm2) ⟨44594, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141112

namespace Row141113
local instance : Fact (Nat.Prime 541361) := ⟨Elkies28.K28Q067.datum384.prime⟩
noncomputable def split : SplitData 541361 where
  t0 := Elkies28.K28Q067.datum384.translatedRoot
  t1 := Elkies28.K28Q067.datum385.translatedRoot
  t2 := Elkies28.K28Q067.datum386.translatedRoot
  exponent := Elkies28.K28Q067.datum384.exponent
  root0 := Elkies28.K28Q067.datum384.root
  root1 := Elkies28.K28Q067.datum385.root
  root2 := Elkies28.K28Q067.datum386.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141113)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44601, by decide⟩ ⟨44602, by decide⟩ ⟨44603, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141113) = [(44601, 2), (44602, 2), (44603, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum384 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum385 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum386 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q067.datum384 (mem223 Elkies28.K28Q067.datum384 hm0) ⟨44601, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum385 (mem223 Elkies28.K28Q067.datum385 hm1) ⟨44602, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum386 (mem223 Elkies28.K28Q067.datum386 hm2) ⟨44603, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141113

namespace Row141114
local instance : Fact (Nat.Prime 541363) := ⟨Elkies28.K28Q067.datum387.prime⟩
noncomputable def split : SplitData 541363 where
  t0 := Elkies28.K28Q067.datum387.translatedRoot
  t1 := Elkies28.K28Q067.datum388.translatedRoot
  t2 := Elkies28.K28Q067.datum389.translatedRoot
  exponent := Elkies28.K28Q067.datum387.exponent
  root0 := Elkies28.K28Q067.datum387.root
  root1 := Elkies28.K28Q067.datum388.root
  root2 := Elkies28.K28Q067.datum389.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141114)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44604, by decide⟩ ⟨44605, by decide⟩ ⟨44606, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141114) = [(44604, 2), (44605, 2), (44606, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum387 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum388 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum389 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q067.datum387 (mem223 Elkies28.K28Q067.datum387 hm0) ⟨44604, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum388 (mem223 Elkies28.K28Q067.datum388 hm1) ⟨44605, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum389 (mem223 Elkies28.K28Q067.datum389 hm2) ⟨44606, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141114

namespace Row141115
local instance : Fact (Nat.Prime 541381) := ⟨Elkies28.K28Q067.datum391.prime⟩
noncomputable def split : SplitData 541381 where
  t0 := Elkies28.K28Q067.datum391.translatedRoot
  t1 := Elkies28.K28Q067.datum392.translatedRoot
  t2 := Elkies28.K28Q067.datum393.translatedRoot
  exponent := Elkies28.K28Q067.datum391.exponent
  root0 := Elkies28.K28Q067.datum391.root
  root1 := Elkies28.K28Q067.datum392.root
  root2 := Elkies28.K28Q067.datum393.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141115)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44608, by decide⟩ ⟨44609, by decide⟩ ⟨44610, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141115) = [(44608, 2), (44609, 2), (44610, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum391 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum392 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum393 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q067.datum391 (mem223 Elkies28.K28Q067.datum391 hm0) ⟨44608, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum392 (mem223 Elkies28.K28Q067.datum392 hm1) ⟨44609, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum393 (mem223 Elkies28.K28Q067.datum393 hm2) ⟨44610, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141115

namespace Row141116
local instance : Fact (Nat.Prime 541507) := ⟨Elkies28.K28Q067.datum398.prime⟩
noncomputable def split : SplitData 541507 where
  t0 := Elkies28.K28Q067.datum398.translatedRoot
  t1 := Elkies28.K28Q067.datum399.translatedRoot
  t2 := Elkies28.K28Q068.datum000.translatedRoot
  exponent := Elkies28.K28Q067.datum398.exponent
  root0 := Elkies28.K28Q067.datum398.root
  root1 := Elkies28.K28Q067.datum399.root
  root2 := Elkies28.K28Q068.datum000.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141116)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44615, by decide⟩ ⟨44616, by decide⟩ ⟨44617, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141116) = [(44615, 2), (44616, 2), (44617, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum398 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum399 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum000 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q067.datum398 (mem223 Elkies28.K28Q067.datum398 hm0) ⟨44615, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum399 (mem223 Elkies28.K28Q067.datum399 hm1) ⟨44616, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum000 (mem223 Elkies28.K28Q068.datum000 hm2) ⟨44617, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141116

namespace Row141117
local instance : Fact (Nat.Prime 541631) := ⟨Elkies28.K28Q068.datum008.prime⟩
noncomputable def split : SplitData 541631 where
  t0 := Elkies28.K28Q068.datum008.translatedRoot
  t1 := Elkies28.K28Q068.datum009.translatedRoot
  t2 := Elkies28.K28Q068.datum010.translatedRoot
  exponent := Elkies28.K28Q068.datum008.exponent
  root0 := Elkies28.K28Q068.datum008.root
  root1 := Elkies28.K28Q068.datum009.root
  root2 := Elkies28.K28Q068.datum010.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141117)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44625, by decide⟩ ⟨44626, by decide⟩ ⟨44627, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141117) = [(44625, 2), (44626, 2), (44627, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum008 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum009 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum010 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q068.datum008 (mem223 Elkies28.K28Q068.datum008 hm0) ⟨44625, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum009 (mem223 Elkies28.K28Q068.datum009 hm1) ⟨44626, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum010 (mem223 Elkies28.K28Q068.datum010 hm2) ⟨44627, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141117

namespace Row141118
local instance : Fact (Nat.Prime 541657) := ⟨Elkies28.K28Q068.datum011.prime⟩
noncomputable def split : SplitData 541657 where
  t0 := Elkies28.K28Q068.datum011.translatedRoot
  t1 := Elkies28.K28Q068.datum012.translatedRoot
  t2 := Elkies28.K28Q068.datum013.translatedRoot
  exponent := Elkies28.K28Q068.datum011.exponent
  root0 := Elkies28.K28Q068.datum011.root
  root1 := Elkies28.K28Q068.datum012.root
  root2 := Elkies28.K28Q068.datum013.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141118)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44628, by decide⟩ ⟨44629, by decide⟩ ⟨44630, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141118) = [(44628, 2), (44629, 2), (44630, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum011 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum012 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum013 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q068.datum011 (mem223 Elkies28.K28Q068.datum011 hm0) ⟨44628, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum012 (mem223 Elkies28.K28Q068.datum012 hm1) ⟨44629, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum013 (mem223 Elkies28.K28Q068.datum013 hm2) ⟨44630, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141118

namespace Row141119
local instance : Fact (Nat.Prime 541763) := ⟨Elkies28.K28Q068.datum020.prime⟩
noncomputable def split : SplitData 541763 where
  t0 := Elkies28.K28Q068.datum020.translatedRoot
  t1 := Elkies28.K28Q068.datum021.translatedRoot
  t2 := Elkies28.K28Q068.datum022.translatedRoot
  exponent := Elkies28.K28Q068.datum020.exponent
  root0 := Elkies28.K28Q068.datum020.root
  root1 := Elkies28.K28Q068.datum021.root
  root2 := Elkies28.K28Q068.datum022.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141119)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44637, by decide⟩ ⟨44638, by decide⟩ ⟨44639, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141119) = [(44637, 2), (44638, 2), (44639, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum020 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum021 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum022 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q068.datum020 (mem223 Elkies28.K28Q068.datum020 hm0) ⟨44637, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum021 (mem223 Elkies28.K28Q068.datum021 hm1) ⟨44638, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum022 (mem223 Elkies28.K28Q068.datum022 hm2) ⟨44639, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141119

namespace Row141120
local instance : Fact (Nat.Prime 541951) := ⟨Elkies28.K28Q068.datum029.prime⟩
noncomputable def split : SplitData 541951 where
  t0 := Elkies28.K28Q068.datum029.translatedRoot
  t1 := Elkies28.K28Q068.datum030.translatedRoot
  t2 := Elkies28.K28Q068.datum031.translatedRoot
  exponent := Elkies28.K28Q068.datum029.exponent
  root0 := Elkies28.K28Q068.datum029.root
  root1 := Elkies28.K28Q068.datum030.root
  root2 := Elkies28.K28Q068.datum031.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141120)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44646, by decide⟩ ⟨44647, by decide⟩ ⟨44648, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141120) = [(44646, 2), (44647, 2), (44648, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum029 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum030 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum031 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q068.datum029 (mem223 Elkies28.K28Q068.datum029 hm0) ⟨44646, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum030 (mem223 Elkies28.K28Q068.datum030 hm1) ⟨44647, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum031 (mem223 Elkies28.K28Q068.datum031 hm2) ⟨44648, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141120

namespace Row141121
local instance : Fact (Nat.Prime 541967) := ⟨Elkies28.K28Q068.datum032.prime⟩
noncomputable def split : SplitData 541967 where
  t0 := Elkies28.K28Q068.datum032.translatedRoot
  t1 := Elkies28.K28Q068.datum033.translatedRoot
  t2 := Elkies28.K28Q068.datum034.translatedRoot
  exponent := Elkies28.K28Q068.datum032.exponent
  root0 := Elkies28.K28Q068.datum032.root
  root1 := Elkies28.K28Q068.datum033.root
  root2 := Elkies28.K28Q068.datum034.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141121)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44649, by decide⟩ ⟨44650, by decide⟩ ⟨44651, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141121) = [(44649, 2), (44650, 2), (44651, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum032 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum033 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum034 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q068.datum032 (mem223 Elkies28.K28Q068.datum032 hm0) ⟨44649, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum033 (mem223 Elkies28.K28Q068.datum033 hm1) ⟨44650, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum034 (mem223 Elkies28.K28Q068.datum034 hm2) ⟨44651, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141121

namespace Row141122
local instance : Fact (Nat.Prime 542131) := ⟨Elkies28.K28Q068.datum044.prime⟩
noncomputable def split : SplitData 542131 where
  t0 := Elkies28.K28Q068.datum044.translatedRoot
  t1 := Elkies28.K28Q068.datum045.translatedRoot
  t2 := Elkies28.K28Q068.datum046.translatedRoot
  exponent := Elkies28.K28Q068.datum044.exponent
  root0 := Elkies28.K28Q068.datum044.root
  root1 := Elkies28.K28Q068.datum045.root
  root2 := Elkies28.K28Q068.datum046.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141122)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44661, by decide⟩ ⟨44662, by decide⟩ ⟨44663, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141122) = [(44661, 2), (44662, 2), (44663, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum044 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum045 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum046 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q068.datum044 (mem223 Elkies28.K28Q068.datum044 hm0) ⟨44661, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum045 (mem223 Elkies28.K28Q068.datum045 hm1) ⟨44662, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum046 (mem223 Elkies28.K28Q068.datum046 hm2) ⟨44663, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141122

namespace Row141123
local instance : Fact (Nat.Prime 542183) := ⟨Elkies28.K28Q068.datum050.prime⟩
noncomputable def split : SplitData 542183 where
  t0 := Elkies28.K28Q068.datum050.translatedRoot
  t1 := Elkies28.K28Q068.datum051.translatedRoot
  t2 := Elkies28.K28Q068.datum052.translatedRoot
  exponent := Elkies28.K28Q068.datum050.exponent
  root0 := Elkies28.K28Q068.datum050.root
  root1 := Elkies28.K28Q068.datum051.root
  root2 := Elkies28.K28Q068.datum052.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141123)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44667, by decide⟩ ⟨44668, by decide⟩ ⟨44669, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141123) = [(44667, 2), (44668, 2), (44669, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum050 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum051 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum052 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q068.datum050 (mem223 Elkies28.K28Q068.datum050 hm0) ⟨44667, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum051 (mem223 Elkies28.K28Q068.datum051 hm1) ⟨44668, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum052 (mem223 Elkies28.K28Q068.datum052 hm2) ⟨44669, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141123

namespace Row141124
local instance : Fact (Nat.Prime 542189) := ⟨Elkies28.K28Q068.datum053.prime⟩
noncomputable def split : SplitData 542189 where
  t0 := Elkies28.K28Q068.datum053.translatedRoot
  t1 := Elkies28.K28Q068.datum054.translatedRoot
  t2 := Elkies28.K28Q068.datum055.translatedRoot
  exponent := Elkies28.K28Q068.datum053.exponent
  root0 := Elkies28.K28Q068.datum053.root
  root1 := Elkies28.K28Q068.datum054.root
  root2 := Elkies28.K28Q068.datum055.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141124)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44670, by decide⟩ ⟨44671, by decide⟩ ⟨44672, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141124) = [(44670, 2), (44671, 2), (44672, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum053 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum054 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum055 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q068.datum053 (mem223 Elkies28.K28Q068.datum053 hm0) ⟨44670, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum054 (mem223 Elkies28.K28Q068.datum054 hm1) ⟨44671, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum055 (mem223 Elkies28.K28Q068.datum055 hm2) ⟨44672, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141124

namespace Row141125
local instance : Fact (Nat.Prime 542299) := ⟨Elkies28.K28Q068.datum063.prime⟩
noncomputable def split : SplitData 542299 where
  t0 := Elkies28.K28Q068.datum063.translatedRoot
  t1 := Elkies28.K28Q068.datum064.translatedRoot
  t2 := Elkies28.K28Q068.datum065.translatedRoot
  exponent := Elkies28.K28Q068.datum063.exponent
  root0 := Elkies28.K28Q068.datum063.root
  root1 := Elkies28.K28Q068.datum064.root
  root2 := Elkies28.K28Q068.datum065.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141125)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44680, by decide⟩ ⟨44681, by decide⟩ ⟨44682, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141125) = [(44680, 2), (44681, 2), (44682, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum063 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum064 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum065 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q068.datum063 (mem223 Elkies28.K28Q068.datum063 hm0) ⟨44680, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum064 (mem223 Elkies28.K28Q068.datum064 hm1) ⟨44681, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum065 (mem223 Elkies28.K28Q068.datum065 hm2) ⟨44682, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141125

namespace Row141126
local instance : Fact (Nat.Prime 542489) := ⟨Elkies28.K28Q068.datum072.prime⟩
noncomputable def split : SplitData 542489 where
  t0 := Elkies28.K28Q068.datum072.translatedRoot
  t1 := Elkies28.K28Q068.datum073.translatedRoot
  t2 := Elkies28.K28Q068.datum074.translatedRoot
  exponent := Elkies28.K28Q068.datum072.exponent
  root0 := Elkies28.K28Q068.datum072.root
  root1 := Elkies28.K28Q068.datum073.root
  root2 := Elkies28.K28Q068.datum074.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141126)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44689, by decide⟩ ⟨44690, by decide⟩ ⟨44691, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141126) = [(44689, 2), (44690, 2), (44691, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum072 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum073 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum074 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q068.datum072 (mem223 Elkies28.K28Q068.datum072 hm0) ⟨44689, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum073 (mem223 Elkies28.K28Q068.datum073 hm1) ⟨44690, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum074 (mem223 Elkies28.K28Q068.datum074 hm2) ⟨44691, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141126

namespace Row141127
local instance : Fact (Nat.Prime 542519) := ⟨Elkies28.K28Q068.datum076.prime⟩
noncomputable def split : SplitData 542519 where
  t0 := Elkies28.K28Q068.datum076.translatedRoot
  t1 := Elkies28.K28Q068.datum077.translatedRoot
  t2 := Elkies28.K28Q068.datum078.translatedRoot
  exponent := Elkies28.K28Q068.datum076.exponent
  root0 := Elkies28.K28Q068.datum076.root
  root1 := Elkies28.K28Q068.datum077.root
  root2 := Elkies28.K28Q068.datum078.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141127)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44693, by decide⟩ ⟨44694, by decide⟩ ⟨44695, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141127) = [(44693, 2), (44694, 2), (44695, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum076 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum077 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum078 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q068.datum076 (mem223 Elkies28.K28Q068.datum076 hm0) ⟨44693, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum077 (mem223 Elkies28.K28Q068.datum077 hm1) ⟨44694, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum078 (mem223 Elkies28.K28Q068.datum078 hm2) ⟨44695, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141127

namespace Row141128
local instance : Fact (Nat.Prime 542567) := ⟨Elkies28.K28Q068.datum083.prime⟩
noncomputable def split : SplitData 542567 where
  t0 := Elkies28.K28Q068.datum083.translatedRoot
  t1 := Elkies28.K28Q068.datum084.translatedRoot
  t2 := Elkies28.K28Q068.datum085.translatedRoot
  exponent := Elkies28.K28Q068.datum083.exponent
  root0 := Elkies28.K28Q068.datum083.root
  root1 := Elkies28.K28Q068.datum084.root
  root2 := Elkies28.K28Q068.datum085.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141128)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44700, by decide⟩ ⟨44701, by decide⟩ ⟨44702, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141128) = [(44700, 2), (44701, 2), (44702, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum083 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum084 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum085 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q068.datum083 (mem223 Elkies28.K28Q068.datum083 hm0) ⟨44700, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum084 (mem223 Elkies28.K28Q068.datum084 hm1) ⟨44701, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum085 (mem223 Elkies28.K28Q068.datum085 hm2) ⟨44702, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141128

namespace Row141129
local instance : Fact (Nat.Prime 542603) := ⟨Elkies28.K28Q068.datum089.prime⟩
noncomputable def split : SplitData 542603 where
  t0 := Elkies28.K28Q068.datum089.translatedRoot
  t1 := Elkies28.K28Q068.datum090.translatedRoot
  t2 := Elkies28.K28Q068.datum091.translatedRoot
  exponent := Elkies28.K28Q068.datum089.exponent
  root0 := Elkies28.K28Q068.datum089.root
  root1 := Elkies28.K28Q068.datum090.root
  root2 := Elkies28.K28Q068.datum091.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141129)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44706, by decide⟩ ⟨44707, by decide⟩ ⟨44708, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141129) = [(44706, 2), (44707, 2), (44708, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum089 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum090 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum091 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q068.datum089 (mem223 Elkies28.K28Q068.datum089 hm0) ⟨44706, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum090 (mem223 Elkies28.K28Q068.datum090 hm1) ⟨44707, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum091 (mem223 Elkies28.K28Q068.datum091 hm2) ⟨44708, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141129

namespace Row141130
local instance : Fact (Nat.Prime 542771) := ⟨Elkies28.K28Q068.datum097.prime⟩
noncomputable def split : SplitData 542771 where
  t0 := Elkies28.K28Q068.datum097.translatedRoot
  t1 := Elkies28.K28Q068.datum098.translatedRoot
  t2 := Elkies28.K28Q068.datum099.translatedRoot
  exponent := Elkies28.K28Q068.datum097.exponent
  root0 := Elkies28.K28Q068.datum097.root
  root1 := Elkies28.K28Q068.datum098.root
  root2 := Elkies28.K28Q068.datum099.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141130)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44714, by decide⟩ ⟨44715, by decide⟩ ⟨44716, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141130) = [(44714, 2), (44715, 2), (44716, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum097 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum098 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum099 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q068.datum097 (mem223 Elkies28.K28Q068.datum097 hm0) ⟨44714, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum098 (mem223 Elkies28.K28Q068.datum098 hm1) ⟨44715, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum099 (mem223 Elkies28.K28Q068.datum099 hm2) ⟨44716, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141130

namespace Row141131
local instance : Fact (Nat.Prime 542783) := ⟨Elkies28.K28Q068.datum100.prime⟩
noncomputable def split : SplitData 542783 where
  t0 := Elkies28.K28Q068.datum100.translatedRoot
  t1 := Elkies28.K28Q068.datum101.translatedRoot
  t2 := Elkies28.K28Q068.datum102.translatedRoot
  exponent := Elkies28.K28Q068.datum100.exponent
  root0 := Elkies28.K28Q068.datum100.root
  root1 := Elkies28.K28Q068.datum101.root
  root2 := Elkies28.K28Q068.datum102.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141131)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44717, by decide⟩ ⟨44718, by decide⟩ ⟨44719, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141131) = [(44717, 2), (44718, 2), (44719, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum100 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum101 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum102 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q068.datum100 (mem223 Elkies28.K28Q068.datum100 hm0) ⟨44717, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum101 (mem223 Elkies28.K28Q068.datum101 hm1) ⟨44718, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum102 (mem223 Elkies28.K28Q068.datum102 hm2) ⟨44719, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141131

namespace Row141132
local instance : Fact (Nat.Prime 542891) := ⟨Elkies28.K28Q068.datum106.prime⟩
noncomputable def split : SplitData 542891 where
  t0 := Elkies28.K28Q068.datum106.translatedRoot
  t1 := Elkies28.K28Q068.datum107.translatedRoot
  t2 := Elkies28.K28Q068.datum108.translatedRoot
  exponent := Elkies28.K28Q068.datum106.exponent
  root0 := Elkies28.K28Q068.datum106.root
  root1 := Elkies28.K28Q068.datum107.root
  root2 := Elkies28.K28Q068.datum108.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141132)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44723, by decide⟩ ⟨44724, by decide⟩ ⟨44725, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141132) = [(44723, 2), (44724, 2), (44725, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum106 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum107 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum108 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q068.datum106 (mem223 Elkies28.K28Q068.datum106 hm0) ⟨44723, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum107 (mem223 Elkies28.K28Q068.datum107 hm1) ⟨44724, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum108 (mem223 Elkies28.K28Q068.datum108 hm2) ⟨44725, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141132

namespace Row141133
local instance : Fact (Nat.Prime 542933) := ⟨Elkies28.K28Q068.datum110.prime⟩
noncomputable def split : SplitData 542933 where
  t0 := Elkies28.K28Q068.datum110.translatedRoot
  t1 := Elkies28.K28Q068.datum111.translatedRoot
  t2 := Elkies28.K28Q068.datum112.translatedRoot
  exponent := Elkies28.K28Q068.datum110.exponent
  root0 := Elkies28.K28Q068.datum110.root
  root1 := Elkies28.K28Q068.datum111.root
  root2 := Elkies28.K28Q068.datum112.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141133)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44727, by decide⟩ ⟨44728, by decide⟩ ⟨44729, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141133) = [(44727, 2), (44728, 2), (44729, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum110 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum111 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum112 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q068.datum110 (mem223 Elkies28.K28Q068.datum110 hm0) ⟨44727, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum111 (mem223 Elkies28.K28Q068.datum111 hm1) ⟨44728, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum112 (mem223 Elkies28.K28Q068.datum112 hm2) ⟨44729, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141133

namespace Row141134
local instance : Fact (Nat.Prime 543097) := ⟨Elkies28.K28Q068.datum120.prime⟩
noncomputable def split : SplitData 543097 where
  t0 := Elkies28.K28Q068.datum120.translatedRoot
  t1 := Elkies28.K28Q068.datum121.translatedRoot
  t2 := Elkies28.K28Q068.datum122.translatedRoot
  exponent := Elkies28.K28Q068.datum120.exponent
  root0 := Elkies28.K28Q068.datum120.root
  root1 := Elkies28.K28Q068.datum121.root
  root2 := Elkies28.K28Q068.datum122.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141134)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44737, by decide⟩ ⟨44738, by decide⟩ ⟨44739, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141134) = [(44737, 2), (44738, 2), (44739, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum120 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum121 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum122 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q068.datum120 (mem223 Elkies28.K28Q068.datum120 hm0) ⟨44737, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum121 (mem223 Elkies28.K28Q068.datum121 hm1) ⟨44738, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum122 (mem223 Elkies28.K28Q068.datum122 hm2) ⟨44739, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141134

namespace Row141135
local instance : Fact (Nat.Prime 543113) := ⟨Elkies28.K28Q068.datum123.prime⟩
noncomputable def split : SplitData 543113 where
  t0 := Elkies28.K28Q068.datum123.translatedRoot
  t1 := Elkies28.K28Q068.datum124.translatedRoot
  t2 := Elkies28.K28Q068.datum125.translatedRoot
  exponent := Elkies28.K28Q068.datum123.exponent
  root0 := Elkies28.K28Q068.datum123.root
  root1 := Elkies28.K28Q068.datum124.root
  root2 := Elkies28.K28Q068.datum125.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141135)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44740, by decide⟩ ⟨44741, by decide⟩ ⟨44742, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141135) = [(44740, 2), (44741, 2), (44742, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum123 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum124 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum125 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q068.datum123 (mem223 Elkies28.K28Q068.datum123 hm0) ⟨44740, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum124 (mem223 Elkies28.K28Q068.datum124 hm1) ⟨44741, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum125 (mem223 Elkies28.K28Q068.datum125 hm2) ⟨44742, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141135

namespace Row141136
local instance : Fact (Nat.Prime 543139) := ⟨Elkies28.K28Q068.datum127.prime⟩
noncomputable def split : SplitData 543139 where
  t0 := Elkies28.K28Q068.datum127.translatedRoot
  t1 := Elkies28.K28Q068.datum128.translatedRoot
  t2 := Elkies28.K28Q068.datum129.translatedRoot
  exponent := Elkies28.K28Q068.datum127.exponent
  root0 := Elkies28.K28Q068.datum127.root
  root1 := Elkies28.K28Q068.datum128.root
  root2 := Elkies28.K28Q068.datum129.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141136)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44744, by decide⟩ ⟨44745, by decide⟩ ⟨44746, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141136) = [(44744, 2), (44745, 2), (44746, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum127 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum128 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum129 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q068.datum127 (mem223 Elkies28.K28Q068.datum127 hm0) ⟨44744, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum128 (mem223 Elkies28.K28Q068.datum128 hm1) ⟨44745, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum129 (mem223 Elkies28.K28Q068.datum129 hm2) ⟨44746, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141136

namespace Row141137
local instance : Fact (Nat.Prime 543149) := ⟨Elkies28.K28Q068.datum131.prime⟩
noncomputable def split : SplitData 543149 where
  t0 := Elkies28.K28Q068.datum131.translatedRoot
  t1 := Elkies28.K28Q068.datum132.translatedRoot
  t2 := Elkies28.K28Q068.datum133.translatedRoot
  exponent := Elkies28.K28Q068.datum131.exponent
  root0 := Elkies28.K28Q068.datum131.root
  root1 := Elkies28.K28Q068.datum132.root
  root2 := Elkies28.K28Q068.datum133.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141137)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44748, by decide⟩ ⟨44749, by decide⟩ ⟨44750, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141137) = [(44748, 2), (44749, 2), (44750, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum131 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum132 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum133 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q068.datum131 (mem223 Elkies28.K28Q068.datum131 hm0) ⟨44748, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum132 (mem223 Elkies28.K28Q068.datum132 hm1) ⟨44749, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum133 (mem223 Elkies28.K28Q068.datum133 hm2) ⟨44750, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141137

namespace Row141138
local instance : Fact (Nat.Prime 543161) := ⟨Elkies28.K28Q068.datum135.prime⟩
noncomputable def split : SplitData 543161 where
  t0 := Elkies28.K28Q068.datum135.translatedRoot
  t1 := Elkies28.K28Q068.datum136.translatedRoot
  t2 := Elkies28.K28Q068.datum137.translatedRoot
  exponent := Elkies28.K28Q068.datum135.exponent
  root0 := Elkies28.K28Q068.datum135.root
  root1 := Elkies28.K28Q068.datum136.root
  root2 := Elkies28.K28Q068.datum137.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141138)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44752, by decide⟩ ⟨44753, by decide⟩ ⟨44754, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141138) = [(44752, 2), (44753, 2), (44754, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum135 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum136 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum137 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q068.datum135 (mem223 Elkies28.K28Q068.datum135 hm0) ⟨44752, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum136 (mem223 Elkies28.K28Q068.datum136 hm1) ⟨44753, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum137 (mem223 Elkies28.K28Q068.datum137 hm2) ⟨44754, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141138

namespace Row141139
local instance : Fact (Nat.Prime 543311) := ⟨Elkies28.K28Q068.datum148.prime⟩
noncomputable def split : SplitData 543311 where
  t0 := Elkies28.K28Q068.datum148.translatedRoot
  t1 := Elkies28.K28Q068.datum149.translatedRoot
  t2 := Elkies28.K28Q068.datum150.translatedRoot
  exponent := Elkies28.K28Q068.datum148.exponent
  root0 := Elkies28.K28Q068.datum148.root
  root1 := Elkies28.K28Q068.datum149.root
  root2 := Elkies28.K28Q068.datum150.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141139)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44765, by decide⟩ ⟨44766, by decide⟩ ⟨44767, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141139) = [(44765, 2), (44766, 2), (44767, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum148 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum149 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum150 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q068.datum148 (mem223 Elkies28.K28Q068.datum148 hm0) ⟨44765, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum149 (mem223 Elkies28.K28Q068.datum149 hm1) ⟨44766, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum150 (mem223 Elkies28.K28Q068.datum150 hm2) ⟨44767, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141139

namespace Row141140
local instance : Fact (Nat.Prime 543463) := ⟨Elkies28.K28Q068.datum159.prime⟩
noncomputable def split : SplitData 543463 where
  t0 := Elkies28.K28Q068.datum159.translatedRoot
  t1 := Elkies28.K28Q068.datum160.translatedRoot
  t2 := Elkies28.K28Q068.datum161.translatedRoot
  exponent := Elkies28.K28Q068.datum159.exponent
  root0 := Elkies28.K28Q068.datum159.root
  root1 := Elkies28.K28Q068.datum160.root
  root2 := Elkies28.K28Q068.datum161.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141140)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44776, by decide⟩ ⟨44777, by decide⟩ ⟨44778, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141140) = [(44776, 2), (44777, 2), (44778, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum159 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum160 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum161 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q068.datum159 (mem223 Elkies28.K28Q068.datum159 hm0) ⟨44776, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum160 (mem223 Elkies28.K28Q068.datum160 hm1) ⟨44777, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum161 (mem223 Elkies28.K28Q068.datum161 hm2) ⟨44778, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141140

namespace Row141141
local instance : Fact (Nat.Prime 543503) := ⟨Elkies28.K28Q068.datum163.prime⟩
noncomputable def split : SplitData 543503 where
  t0 := Elkies28.K28Q068.datum163.translatedRoot
  t1 := Elkies28.K28Q068.datum164.translatedRoot
  t2 := Elkies28.K28Q068.datum165.translatedRoot
  exponent := Elkies28.K28Q068.datum163.exponent
  root0 := Elkies28.K28Q068.datum163.root
  root1 := Elkies28.K28Q068.datum164.root
  root2 := Elkies28.K28Q068.datum165.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141141)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44780, by decide⟩ ⟨44781, by decide⟩ ⟨44782, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141141) = [(44780, 2), (44781, 2), (44782, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum163 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum164 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum165 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q068.datum163 (mem223 Elkies28.K28Q068.datum163 hm0) ⟨44780, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum164 (mem223 Elkies28.K28Q068.datum164 hm1) ⟨44781, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum165 (mem223 Elkies28.K28Q068.datum165 hm2) ⟨44782, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141141

namespace Row141142
local instance : Fact (Nat.Prime 543539) := ⟨Elkies28.K28Q068.datum167.prime⟩
noncomputable def split : SplitData 543539 where
  t0 := Elkies28.K28Q068.datum167.translatedRoot
  t1 := Elkies28.K28Q068.datum168.translatedRoot
  t2 := Elkies28.K28Q068.datum169.translatedRoot
  exponent := Elkies28.K28Q068.datum167.exponent
  root0 := Elkies28.K28Q068.datum167.root
  root1 := Elkies28.K28Q068.datum168.root
  root2 := Elkies28.K28Q068.datum169.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141142)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44784, by decide⟩ ⟨44785, by decide⟩ ⟨44786, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141142) = [(44784, 2), (44785, 2), (44786, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum167 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum168 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum169 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q068.datum167 (mem223 Elkies28.K28Q068.datum167 hm0) ⟨44784, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum168 (mem223 Elkies28.K28Q068.datum168 hm1) ⟨44785, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum169 (mem223 Elkies28.K28Q068.datum169 hm2) ⟨44786, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141142

namespace Row141143
local instance : Fact (Nat.Prime 543611) := ⟨Elkies28.K28Q068.datum173.prime⟩
noncomputable def split : SplitData 543611 where
  t0 := Elkies28.K28Q068.datum173.translatedRoot
  t1 := Elkies28.K28Q068.datum174.translatedRoot
  t2 := Elkies28.K28Q068.datum175.translatedRoot
  exponent := Elkies28.K28Q068.datum173.exponent
  root0 := Elkies28.K28Q068.datum173.root
  root1 := Elkies28.K28Q068.datum174.root
  root2 := Elkies28.K28Q068.datum175.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141143)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44790, by decide⟩ ⟨44791, by decide⟩ ⟨44792, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141143) = [(44790, 2), (44791, 2), (44792, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum173 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum174 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum175 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q068.datum173 (mem223 Elkies28.K28Q068.datum173 hm0) ⟨44790, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum174 (mem223 Elkies28.K28Q068.datum174 hm1) ⟨44791, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum175 (mem223 Elkies28.K28Q068.datum175 hm2) ⟨44792, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141143

namespace Row141144
local instance : Fact (Nat.Prime 543689) := ⟨Elkies28.K28Q068.datum178.prime⟩
noncomputable def split : SplitData 543689 where
  t0 := Elkies28.K28Q068.datum178.translatedRoot
  t1 := Elkies28.K28Q068.datum179.translatedRoot
  t2 := Elkies28.K28Q068.datum180.translatedRoot
  exponent := Elkies28.K28Q068.datum178.exponent
  root0 := Elkies28.K28Q068.datum178.root
  root1 := Elkies28.K28Q068.datum179.root
  root2 := Elkies28.K28Q068.datum180.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141144)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44795, by decide⟩ ⟨44796, by decide⟩ ⟨44797, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141144) = [(44795, 2), (44796, 2), (44797, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum178 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum179 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum180 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q068.datum178 (mem223 Elkies28.K28Q068.datum178 hm0) ⟨44795, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum179 (mem223 Elkies28.K28Q068.datum179 hm1) ⟨44796, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum180 (mem223 Elkies28.K28Q068.datum180 hm2) ⟨44797, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141144

namespace Row141145
local instance : Fact (Nat.Prime 543703) := ⟨Elkies28.K28Q068.datum181.prime⟩
noncomputable def split : SplitData 543703 where
  t0 := Elkies28.K28Q068.datum181.translatedRoot
  t1 := Elkies28.K28Q068.datum182.translatedRoot
  t2 := Elkies28.K28Q068.datum183.translatedRoot
  exponent := Elkies28.K28Q068.datum181.exponent
  root0 := Elkies28.K28Q068.datum181.root
  root1 := Elkies28.K28Q068.datum182.root
  root2 := Elkies28.K28Q068.datum183.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141145)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44798, by decide⟩ ⟨44799, by decide⟩ ⟨44800, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141145) = [(44798, 2), (44799, 2), (44800, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum181 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum182 ∈ Elkies28.K28C223.rawData := by simp [Elkies28.K28C223.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum183 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q068.datum181 (mem223 Elkies28.K28Q068.datum181 hm0) ⟨44798, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum182 (mem223 Elkies28.K28Q068.datum182 hm1) ⟨44799, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum183 (mem224 Elkies28.K28Q068.datum183 hm2) ⟨44800, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141145

namespace Row141146
local instance : Fact (Nat.Prime 543841) := ⟨Elkies28.K28Q068.datum192.prime⟩
noncomputable def split : SplitData 543841 where
  t0 := Elkies28.K28Q068.datum192.translatedRoot
  t1 := Elkies28.K28Q068.datum193.translatedRoot
  t2 := Elkies28.K28Q068.datum194.translatedRoot
  exponent := Elkies28.K28Q068.datum192.exponent
  root0 := Elkies28.K28Q068.datum192.root
  root1 := Elkies28.K28Q068.datum193.root
  root2 := Elkies28.K28Q068.datum194.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141146)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44809, by decide⟩ ⟨44810, by decide⟩ ⟨44811, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141146) = [(44809, 2), (44810, 2), (44811, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum192 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum193 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum194 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q068.datum192 (mem224 Elkies28.K28Q068.datum192 hm0) ⟨44809, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum193 (mem224 Elkies28.K28Q068.datum193 hm1) ⟨44810, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum194 (mem224 Elkies28.K28Q068.datum194 hm2) ⟨44811, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141146

namespace Row141147
local instance : Fact (Nat.Prime 543967) := ⟨Elkies28.K28Q068.datum202.prime⟩
noncomputable def split : SplitData 543967 where
  t0 := Elkies28.K28Q068.datum202.translatedRoot
  t1 := Elkies28.K28Q068.datum203.translatedRoot
  t2 := Elkies28.K28Q068.datum204.translatedRoot
  exponent := Elkies28.K28Q068.datum202.exponent
  root0 := Elkies28.K28Q068.datum202.root
  root1 := Elkies28.K28Q068.datum203.root
  root2 := Elkies28.K28Q068.datum204.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141147)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44819, by decide⟩ ⟨44820, by decide⟩ ⟨44821, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141147) = [(44819, 2), (44820, 2), (44821, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum202 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum203 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum204 ∈ Elkies28.K28C224.rawData := by simp [Elkies28.K28C224.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q068.datum202 (mem224 Elkies28.K28Q068.datum202 hm0) ⟨44819, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum203 (mem224 Elkies28.K28Q068.datum203 hm1) ⟨44820, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q068.datum204 (mem224 Elkies28.K28Q068.datum204 hm2) ⟨44821, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141147

def part000 : List (Fin 149155) := [rowFin 141048, rowFin 141049, rowFin 141050, rowFin 141051, rowFin 141052, rowFin 141053, rowFin 141054, rowFin 141055, rowFin 141056, rowFin 141057]

def part001 : List (Fin 149155) := [rowFin 141058, rowFin 141059, rowFin 141060, rowFin 141061, rowFin 141062, rowFin 141063, rowFin 141064, rowFin 141065, rowFin 141066, rowFin 141067]

def part002 : List (Fin 149155) := [rowFin 141068, rowFin 141069, rowFin 141070, rowFin 141071, rowFin 141072, rowFin 141073, rowFin 141074, rowFin 141075, rowFin 141076, rowFin 141077]

def part003 : List (Fin 149155) := [rowFin 141078, rowFin 141079, rowFin 141080, rowFin 141081, rowFin 141082, rowFin 141083, rowFin 141084, rowFin 141085, rowFin 141086, rowFin 141087]

def part004 : List (Fin 149155) := [rowFin 141088, rowFin 141089, rowFin 141090, rowFin 141091, rowFin 141092, rowFin 141093, rowFin 141094, rowFin 141095, rowFin 141096, rowFin 141097]

def part005 : List (Fin 149155) := [rowFin 141098, rowFin 141099, rowFin 141100, rowFin 141101, rowFin 141102, rowFin 141103, rowFin 141104, rowFin 141105, rowFin 141106, rowFin 141107]

def part006 : List (Fin 149155) := [rowFin 141108, rowFin 141109, rowFin 141110, rowFin 141111, rowFin 141112, rowFin 141113, rowFin 141114, rowFin 141115, rowFin 141116, rowFin 141117]

def part007 : List (Fin 149155) := [rowFin 141118, rowFin 141119, rowFin 141120, rowFin 141121, rowFin 141122, rowFin 141123, rowFin 141124, rowFin 141125, rowFin 141126, rowFin 141127]

def part008 : List (Fin 149155) := [rowFin 141128, rowFin 141129, rowFin 141130, rowFin 141131, rowFin 141132, rowFin 141133, rowFin 141134, rowFin 141135, rowFin 141136, rowFin 141137]

def part009 : List (Fin 149155) := [rowFin 141138, rowFin 141139, rowFin 141140, rowFin 141141, rowFin 141142, rowFin 141143, rowFin 141144, rowFin 141145, rowFin 141146, rowFin 141147]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141048.done (And.intro Row141049.done (And.intro Row141050.done (And.intro Row141051.done (And.intro Row141052.done (And.intro Row141053.done (And.intro Row141054.done (And.intro Row141055.done (And.intro Row141056.done (Row141057.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141058.done (And.intro Row141059.done (And.intro Row141060.done (And.intro Row141061.done (And.intro Row141062.done (And.intro Row141063.done (And.intro Row141064.done (And.intro Row141065.done (And.intro Row141066.done (Row141067.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141068.done (And.intro Row141069.done (And.intro Row141070.done (And.intro Row141071.done (And.intro Row141072.done (And.intro Row141073.done (And.intro Row141074.done (And.intro Row141075.done (And.intro Row141076.done (Row141077.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141078.done (And.intro Row141079.done (And.intro Row141080.done (And.intro Row141081.done (And.intro Row141082.done (And.intro Row141083.done (And.intro Row141084.done (And.intro Row141085.done (And.intro Row141086.done (Row141087.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141088.done (And.intro Row141089.done (And.intro Row141090.done (And.intro Row141091.done (And.intro Row141092.done (And.intro Row141093.done (And.intro Row141094.done (And.intro Row141095.done (And.intro Row141096.done (Row141097.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141098.done (And.intro Row141099.done (And.intro Row141100.done (And.intro Row141101.done (And.intro Row141102.done (And.intro Row141103.done (And.intro Row141104.done (And.intro Row141105.done (And.intro Row141106.done (Row141107.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141108.done (And.intro Row141109.done (And.intro Row141110.done (And.intro Row141111.done (And.intro Row141112.done (And.intro Row141113.done (And.intro Row141114.done (And.intro Row141115.done (And.intro Row141116.done (Row141117.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141118.done (And.intro Row141119.done (And.intro Row141120.done (And.intro Row141121.done (And.intro Row141122.done (And.intro Row141123.done (And.intro Row141124.done (And.intro Row141125.done (And.intro Row141126.done (Row141127.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141128.done (And.intro Row141129.done (And.intro Row141130.done (And.intro Row141131.done (And.intro Row141132.done (And.intro Row141133.done (And.intro Row141134.done (And.intro Row141135.done (And.intro Row141136.done (Row141137.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141138.done (And.intro Row141139.done (And.intro Row141140.done (And.intro Row141141.done (And.intro Row141142.done (And.intro Row141143.done (And.intro Row141144.done (And.intro Row141145.done (And.intro Row141146.done (Row141147.done)))))))))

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
end Elkies28.ScalarShards.G075
