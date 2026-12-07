import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Z041
import roots.K28Z042

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G150
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem446 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C446.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N006.rawData,
    Elkies28.K28T00N055.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr h))))))))

private lemma mem447 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C447.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N006.rawData,
    Elkies28.K28T00N055.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inr h)))))))

private lemma mem448 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C448.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N007.rawData,
    Elkies28.K28T00N056.rawData, List.mem_append]
  exact (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))))))))))

private lemma mem449 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C449.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N007.rawData,
    Elkies28.K28T00N056.rawData, List.mem_append]
  exact (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))

namespace Row148548
local instance : Fact (Nat.Prime 1150939) := ⟨Elkies28.K28Z041.datum831.prime⟩
noncomputable def split : SplitData 1150939 where
  t0 := Elkies28.K28Z041.datum831.translatedRoot
  t1 := Elkies28.K28Z041.datum832.translatedRoot
  t2 := Elkies28.K28Z041.datum833.translatedRoot
  exponent := Elkies28.K28Z041.datum831.exponent
  root0 := Elkies28.K28Z041.datum831.root
  root1 := Elkies28.K28Z041.datum832.root
  root2 := Elkies28.K28Z041.datum833.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148548)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89248, by decide⟩ ⟨89249, by decide⟩ ⟨89250, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148548) = [(89248, 2), (89249, 2), (89250, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum831 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum832 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum833 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum831 (mem446 Elkies28.K28Z041.datum831 hm0) ⟨89248, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum832 (mem446 Elkies28.K28Z041.datum832 hm1) ⟨89249, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum833 (mem446 Elkies28.K28Z041.datum833 hm2) ⟨89250, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148548

namespace Row148549
local instance : Fact (Nat.Prime 1151021) := ⟨Elkies28.K28Z041.datum838.prime⟩
noncomputable def split : SplitData 1151021 where
  t0 := Elkies28.K28Z041.datum838.translatedRoot
  t1 := Elkies28.K28Z041.datum839.translatedRoot
  t2 := Elkies28.K28Z041.datum840.translatedRoot
  exponent := Elkies28.K28Z041.datum838.exponent
  root0 := Elkies28.K28Z041.datum838.root
  root1 := Elkies28.K28Z041.datum839.root
  root2 := Elkies28.K28Z041.datum840.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148549)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89255, by decide⟩ ⟨89256, by decide⟩ ⟨89257, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148549) = [(89255, 2), (89256, 2), (89257, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum838 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum839 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum840 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum838 (mem446 Elkies28.K28Z041.datum838 hm0) ⟨89255, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum839 (mem446 Elkies28.K28Z041.datum839 hm1) ⟨89256, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum840 (mem446 Elkies28.K28Z041.datum840 hm2) ⟨89257, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148549

namespace Row148550
local instance : Fact (Nat.Prime 1151147) := ⟨Elkies28.K28Z041.datum848.prime⟩
noncomputable def split : SplitData 1151147 where
  t0 := Elkies28.K28Z041.datum848.translatedRoot
  t1 := Elkies28.K28Z041.datum849.translatedRoot
  t2 := Elkies28.K28Z041.datum850.translatedRoot
  exponent := Elkies28.K28Z041.datum848.exponent
  root0 := Elkies28.K28Z041.datum848.root
  root1 := Elkies28.K28Z041.datum849.root
  root2 := Elkies28.K28Z041.datum850.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148550)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89265, by decide⟩ ⟨89266, by decide⟩ ⟨89267, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148550) = [(89265, 2), (89266, 2), (89267, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum848 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum849 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum850 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum848 (mem446 Elkies28.K28Z041.datum848 hm0) ⟨89265, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum849 (mem446 Elkies28.K28Z041.datum849 hm1) ⟨89266, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum850 (mem446 Elkies28.K28Z041.datum850 hm2) ⟨89267, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148550

namespace Row148551
local instance : Fact (Nat.Prime 1151303) := ⟨Elkies28.K28Z041.datum857.prime⟩
noncomputable def split : SplitData 1151303 where
  t0 := Elkies28.K28Z041.datum857.translatedRoot
  t1 := Elkies28.K28Z041.datum858.translatedRoot
  t2 := Elkies28.K28Z041.datum859.translatedRoot
  exponent := Elkies28.K28Z041.datum857.exponent
  root0 := Elkies28.K28Z041.datum857.root
  root1 := Elkies28.K28Z041.datum858.root
  root2 := Elkies28.K28Z041.datum859.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148551)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89274, by decide⟩ ⟨89275, by decide⟩ ⟨89276, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148551) = [(89274, 2), (89275, 2), (89276, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum857 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum858 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum859 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum857 (mem446 Elkies28.K28Z041.datum857 hm0) ⟨89274, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum858 (mem446 Elkies28.K28Z041.datum858 hm1) ⟨89275, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum859 (mem446 Elkies28.K28Z041.datum859 hm2) ⟨89276, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148551

namespace Row148552
local instance : Fact (Nat.Prime 1151363) := ⟨Elkies28.K28Z041.datum862.prime⟩
noncomputable def split : SplitData 1151363 where
  t0 := Elkies28.K28Z041.datum862.translatedRoot
  t1 := Elkies28.K28Z041.datum863.translatedRoot
  t2 := Elkies28.K28Z041.datum864.translatedRoot
  exponent := Elkies28.K28Z041.datum862.exponent
  root0 := Elkies28.K28Z041.datum862.root
  root1 := Elkies28.K28Z041.datum863.root
  root2 := Elkies28.K28Z041.datum864.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148552)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89279, by decide⟩ ⟨89280, by decide⟩ ⟨89281, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148552) = [(89279, 2), (89280, 2), (89281, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum862 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum863 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum864 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum862 (mem446 Elkies28.K28Z041.datum862 hm0) ⟨89279, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum863 (mem446 Elkies28.K28Z041.datum863 hm1) ⟨89280, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum864 (mem446 Elkies28.K28Z041.datum864 hm2) ⟨89281, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148552

namespace Row148553
local instance : Fact (Nat.Prime 1151441) := ⟨Elkies28.K28Z041.datum871.prime⟩
noncomputable def split : SplitData 1151441 where
  t0 := Elkies28.K28Z041.datum871.translatedRoot
  t1 := Elkies28.K28Z041.datum872.translatedRoot
  t2 := Elkies28.K28Z041.datum873.translatedRoot
  exponent := Elkies28.K28Z041.datum871.exponent
  root0 := Elkies28.K28Z041.datum871.root
  root1 := Elkies28.K28Z041.datum872.root
  root2 := Elkies28.K28Z041.datum873.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148553)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89288, by decide⟩ ⟨89289, by decide⟩ ⟨89290, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148553) = [(89288, 2), (89289, 2), (89290, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum871 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum872 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum873 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum871 (mem446 Elkies28.K28Z041.datum871 hm0) ⟨89288, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum872 (mem446 Elkies28.K28Z041.datum872 hm1) ⟨89289, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum873 (mem446 Elkies28.K28Z041.datum873 hm2) ⟨89290, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148553

namespace Row148554
local instance : Fact (Nat.Prime 1151443) := ⟨Elkies28.K28Z041.datum874.prime⟩
noncomputable def split : SplitData 1151443 where
  t0 := Elkies28.K28Z041.datum874.translatedRoot
  t1 := Elkies28.K28Z041.datum875.translatedRoot
  t2 := Elkies28.K28Z041.datum876.translatedRoot
  exponent := Elkies28.K28Z041.datum874.exponent
  root0 := Elkies28.K28Z041.datum874.root
  root1 := Elkies28.K28Z041.datum875.root
  root2 := Elkies28.K28Z041.datum876.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148554)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89291, by decide⟩ ⟨89292, by decide⟩ ⟨89293, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148554) = [(89291, 2), (89292, 2), (89293, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum874 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum875 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum876 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum874 (mem446 Elkies28.K28Z041.datum874 hm0) ⟨89291, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum875 (mem446 Elkies28.K28Z041.datum875 hm1) ⟨89292, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum876 (mem446 Elkies28.K28Z041.datum876 hm2) ⟨89293, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148554

namespace Row148555
local instance : Fact (Nat.Prime 1151581) := ⟨Elkies28.K28Z041.datum880.prime⟩
noncomputable def split : SplitData 1151581 where
  t0 := Elkies28.K28Z041.datum880.translatedRoot
  t1 := Elkies28.K28Z041.datum881.translatedRoot
  t2 := Elkies28.K28Z041.datum882.translatedRoot
  exponent := Elkies28.K28Z041.datum880.exponent
  root0 := Elkies28.K28Z041.datum880.root
  root1 := Elkies28.K28Z041.datum881.root
  root2 := Elkies28.K28Z041.datum882.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148555)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89297, by decide⟩ ⟨89298, by decide⟩ ⟨89299, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148555) = [(89297, 2), (89298, 2), (89299, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum880 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum881 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum882 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum880 (mem446 Elkies28.K28Z041.datum880 hm0) ⟨89297, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum881 (mem446 Elkies28.K28Z041.datum881 hm1) ⟨89298, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum882 (mem446 Elkies28.K28Z041.datum882 hm2) ⟨89299, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148555

namespace Row148556
local instance : Fact (Nat.Prime 1151593) := ⟨Elkies28.K28Z041.datum883.prime⟩
noncomputable def split : SplitData 1151593 where
  t0 := Elkies28.K28Z041.datum883.translatedRoot
  t1 := Elkies28.K28Z041.datum884.translatedRoot
  t2 := Elkies28.K28Z041.datum885.translatedRoot
  exponent := Elkies28.K28Z041.datum883.exponent
  root0 := Elkies28.K28Z041.datum883.root
  root1 := Elkies28.K28Z041.datum884.root
  root2 := Elkies28.K28Z041.datum885.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148556)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89300, by decide⟩ ⟨89301, by decide⟩ ⟨89302, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148556) = [(89300, 2), (89301, 2), (89302, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum883 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum884 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum885 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum883 (mem446 Elkies28.K28Z041.datum883 hm0) ⟨89300, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum884 (mem446 Elkies28.K28Z041.datum884 hm1) ⟨89301, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum885 (mem446 Elkies28.K28Z041.datum885 hm2) ⟨89302, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148556

namespace Row148557
local instance : Fact (Nat.Prime 1151603) := ⟨Elkies28.K28Z041.datum887.prime⟩
noncomputable def split : SplitData 1151603 where
  t0 := Elkies28.K28Z041.datum887.translatedRoot
  t1 := Elkies28.K28Z041.datum888.translatedRoot
  t2 := Elkies28.K28Z041.datum889.translatedRoot
  exponent := Elkies28.K28Z041.datum887.exponent
  root0 := Elkies28.K28Z041.datum887.root
  root1 := Elkies28.K28Z041.datum888.root
  root2 := Elkies28.K28Z041.datum889.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148557)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89304, by decide⟩ ⟨89305, by decide⟩ ⟨89306, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148557) = [(89304, 2), (89305, 2), (89306, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum887 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum888 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum889 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum887 (mem446 Elkies28.K28Z041.datum887 hm0) ⟨89304, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum888 (mem446 Elkies28.K28Z041.datum888 hm1) ⟨89305, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum889 (mem446 Elkies28.K28Z041.datum889 hm2) ⟨89306, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148557

namespace Row148558
local instance : Fact (Nat.Prime 1151629) := ⟨Elkies28.K28Z041.datum891.prime⟩
noncomputable def split : SplitData 1151629 where
  t0 := Elkies28.K28Z041.datum891.translatedRoot
  t1 := Elkies28.K28Z041.datum892.translatedRoot
  t2 := Elkies28.K28Z041.datum893.translatedRoot
  exponent := Elkies28.K28Z041.datum891.exponent
  root0 := Elkies28.K28Z041.datum891.root
  root1 := Elkies28.K28Z041.datum892.root
  root2 := Elkies28.K28Z041.datum893.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148558)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89308, by decide⟩ ⟨89309, by decide⟩ ⟨89310, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148558) = [(89308, 2), (89309, 2), (89310, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum891 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum892 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum893 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum891 (mem446 Elkies28.K28Z041.datum891 hm0) ⟨89308, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum892 (mem446 Elkies28.K28Z041.datum892 hm1) ⟨89309, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum893 (mem446 Elkies28.K28Z041.datum893 hm2) ⟨89310, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148558

namespace Row148559
local instance : Fact (Nat.Prime 1151747) := ⟨Elkies28.K28Z041.datum904.prime⟩
noncomputable def split : SplitData 1151747 where
  t0 := Elkies28.K28Z041.datum904.translatedRoot
  t1 := Elkies28.K28Z041.datum905.translatedRoot
  t2 := Elkies28.K28Z041.datum906.translatedRoot
  exponent := Elkies28.K28Z041.datum904.exponent
  root0 := Elkies28.K28Z041.datum904.root
  root1 := Elkies28.K28Z041.datum905.root
  root2 := Elkies28.K28Z041.datum906.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148559)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89321, by decide⟩ ⟨89322, by decide⟩ ⟨89323, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148559) = [(89321, 2), (89322, 2), (89323, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum904 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum905 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum906 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum904 (mem446 Elkies28.K28Z041.datum904 hm0) ⟨89321, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum905 (mem446 Elkies28.K28Z041.datum905 hm1) ⟨89322, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum906 (mem446 Elkies28.K28Z041.datum906 hm2) ⟨89323, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148559

namespace Row148560
local instance : Fact (Nat.Prime 1151807) := ⟨Elkies28.K28Z041.datum908.prime⟩
noncomputable def split : SplitData 1151807 where
  t0 := Elkies28.K28Z041.datum908.translatedRoot
  t1 := Elkies28.K28Z041.datum909.translatedRoot
  t2 := Elkies28.K28Z041.datum910.translatedRoot
  exponent := Elkies28.K28Z041.datum908.exponent
  root0 := Elkies28.K28Z041.datum908.root
  root1 := Elkies28.K28Z041.datum909.root
  root2 := Elkies28.K28Z041.datum910.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148560)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89325, by decide⟩ ⟨89326, by decide⟩ ⟨89327, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148560) = [(89325, 2), (89326, 2), (89327, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum908 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum909 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum910 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum908 (mem446 Elkies28.K28Z041.datum908 hm0) ⟨89325, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum909 (mem446 Elkies28.K28Z041.datum909 hm1) ⟨89326, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum910 (mem446 Elkies28.K28Z041.datum910 hm2) ⟨89327, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148560

namespace Row148561
local instance : Fact (Nat.Prime 1152037) := ⟨Elkies28.K28Z041.datum919.prime⟩
noncomputable def split : SplitData 1152037 where
  t0 := Elkies28.K28Z041.datum919.translatedRoot
  t1 := Elkies28.K28Z041.datum920.translatedRoot
  t2 := Elkies28.K28Z041.datum921.translatedRoot
  exponent := Elkies28.K28Z041.datum919.exponent
  root0 := Elkies28.K28Z041.datum919.root
  root1 := Elkies28.K28Z041.datum920.root
  root2 := Elkies28.K28Z041.datum921.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148561)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89336, by decide⟩ ⟨89337, by decide⟩ ⟨89338, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148561) = [(89336, 2), (89337, 2), (89338, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum919 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum920 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum921 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum919 (mem446 Elkies28.K28Z041.datum919 hm0) ⟨89336, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum920 (mem446 Elkies28.K28Z041.datum920 hm1) ⟨89337, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum921 (mem446 Elkies28.K28Z041.datum921 hm2) ⟨89338, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148561

namespace Row148562
local instance : Fact (Nat.Prime 1152091) := ⟨Elkies28.K28Z041.datum925.prime⟩
noncomputable def split : SplitData 1152091 where
  t0 := Elkies28.K28Z041.datum925.translatedRoot
  t1 := Elkies28.K28Z041.datum926.translatedRoot
  t2 := Elkies28.K28Z041.datum927.translatedRoot
  exponent := Elkies28.K28Z041.datum925.exponent
  root0 := Elkies28.K28Z041.datum925.root
  root1 := Elkies28.K28Z041.datum926.root
  root2 := Elkies28.K28Z041.datum927.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148562)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89342, by decide⟩ ⟨89343, by decide⟩ ⟨89344, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148562) = [(89342, 2), (89343, 2), (89344, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum925 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum926 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum927 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum925 (mem446 Elkies28.K28Z041.datum925 hm0) ⟨89342, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum926 (mem446 Elkies28.K28Z041.datum926 hm1) ⟨89343, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum927 (mem446 Elkies28.K28Z041.datum927 hm2) ⟨89344, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148562

namespace Row148563
local instance : Fact (Nat.Prime 1152157) := ⟨Elkies28.K28Z041.datum931.prime⟩
noncomputable def split : SplitData 1152157 where
  t0 := Elkies28.K28Z041.datum931.translatedRoot
  t1 := Elkies28.K28Z041.datum932.translatedRoot
  t2 := Elkies28.K28Z041.datum933.translatedRoot
  exponent := Elkies28.K28Z041.datum931.exponent
  root0 := Elkies28.K28Z041.datum931.root
  root1 := Elkies28.K28Z041.datum932.root
  root2 := Elkies28.K28Z041.datum933.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148563)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89348, by decide⟩ ⟨89349, by decide⟩ ⟨89350, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148563) = [(89348, 2), (89349, 2), (89350, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum931 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum932 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum933 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum931 (mem446 Elkies28.K28Z041.datum931 hm0) ⟨89348, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum932 (mem446 Elkies28.K28Z041.datum932 hm1) ⟨89349, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum933 (mem446 Elkies28.K28Z041.datum933 hm2) ⟨89350, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148563

namespace Row148564
local instance : Fact (Nat.Prime 1152509) := ⟨Elkies28.K28Z041.datum948.prime⟩
noncomputable def split : SplitData 1152509 where
  t0 := Elkies28.K28Z041.datum948.translatedRoot
  t1 := Elkies28.K28Z041.datum949.translatedRoot
  t2 := Elkies28.K28Z041.datum950.translatedRoot
  exponent := Elkies28.K28Z041.datum948.exponent
  root0 := Elkies28.K28Z041.datum948.root
  root1 := Elkies28.K28Z041.datum949.root
  root2 := Elkies28.K28Z041.datum950.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148564)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89365, by decide⟩ ⟨89366, by decide⟩ ⟨89367, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148564) = [(89365, 2), (89366, 2), (89367, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum948 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum949 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum950 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum948 (mem446 Elkies28.K28Z041.datum948 hm0) ⟨89365, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum949 (mem446 Elkies28.K28Z041.datum949 hm1) ⟨89366, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum950 (mem446 Elkies28.K28Z041.datum950 hm2) ⟨89367, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148564

namespace Row148565
local instance : Fact (Nat.Prime 1152523) := ⟨Elkies28.K28Z041.datum951.prime⟩
noncomputable def split : SplitData 1152523 where
  t0 := Elkies28.K28Z041.datum951.translatedRoot
  t1 := Elkies28.K28Z041.datum952.translatedRoot
  t2 := Elkies28.K28Z041.datum953.translatedRoot
  exponent := Elkies28.K28Z041.datum951.exponent
  root0 := Elkies28.K28Z041.datum951.root
  root1 := Elkies28.K28Z041.datum952.root
  root2 := Elkies28.K28Z041.datum953.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148565)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89368, by decide⟩ ⟨89369, by decide⟩ ⟨89370, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148565) = [(89368, 2), (89369, 2), (89370, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum951 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum952 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum953 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum951 (mem446 Elkies28.K28Z041.datum951 hm0) ⟨89368, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum952 (mem446 Elkies28.K28Z041.datum952 hm1) ⟨89369, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum953 (mem446 Elkies28.K28Z041.datum953 hm2) ⟨89370, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148565

namespace Row148566
local instance : Fact (Nat.Prime 1152757) := ⟨Elkies28.K28Z041.datum962.prime⟩
noncomputable def split : SplitData 1152757 where
  t0 := Elkies28.K28Z041.datum962.translatedRoot
  t1 := Elkies28.K28Z041.datum963.translatedRoot
  t2 := Elkies28.K28Z041.datum964.translatedRoot
  exponent := Elkies28.K28Z041.datum962.exponent
  root0 := Elkies28.K28Z041.datum962.root
  root1 := Elkies28.K28Z041.datum963.root
  root2 := Elkies28.K28Z041.datum964.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148566)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89379, by decide⟩ ⟨89380, by decide⟩ ⟨89381, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148566) = [(89379, 2), (89380, 2), (89381, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum962 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum963 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum964 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum962 (mem446 Elkies28.K28Z041.datum962 hm0) ⟨89379, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum963 (mem446 Elkies28.K28Z041.datum963 hm1) ⟨89380, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum964 (mem446 Elkies28.K28Z041.datum964 hm2) ⟨89381, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148566

namespace Row148567
local instance : Fact (Nat.Prime 1152763) := ⟨Elkies28.K28Z041.datum965.prime⟩
noncomputable def split : SplitData 1152763 where
  t0 := Elkies28.K28Z041.datum965.translatedRoot
  t1 := Elkies28.K28Z041.datum966.translatedRoot
  t2 := Elkies28.K28Z041.datum967.translatedRoot
  exponent := Elkies28.K28Z041.datum965.exponent
  root0 := Elkies28.K28Z041.datum965.root
  root1 := Elkies28.K28Z041.datum966.root
  root2 := Elkies28.K28Z041.datum967.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148567)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89382, by decide⟩ ⟨89383, by decide⟩ ⟨89384, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148567) = [(89382, 2), (89383, 2), (89384, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum965 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum966 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum967 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum965 (mem446 Elkies28.K28Z041.datum965 hm0) ⟨89382, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum966 (mem446 Elkies28.K28Z041.datum966 hm1) ⟨89383, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum967 (mem446 Elkies28.K28Z041.datum967 hm2) ⟨89384, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148567

namespace Row148568
local instance : Fact (Nat.Prime 1152887) := ⟨Elkies28.K28Z041.datum973.prime⟩
noncomputable def split : SplitData 1152887 where
  t0 := Elkies28.K28Z041.datum973.translatedRoot
  t1 := Elkies28.K28Z041.datum974.translatedRoot
  t2 := Elkies28.K28Z041.datum975.translatedRoot
  exponent := Elkies28.K28Z041.datum973.exponent
  root0 := Elkies28.K28Z041.datum973.root
  root1 := Elkies28.K28Z041.datum974.root
  root2 := Elkies28.K28Z041.datum975.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148568)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89390, by decide⟩ ⟨89391, by decide⟩ ⟨89392, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148568) = [(89390, 2), (89391, 2), (89392, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum973 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum974 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum975 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum973 (mem446 Elkies28.K28Z041.datum973 hm0) ⟨89390, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum974 (mem446 Elkies28.K28Z041.datum974 hm1) ⟨89391, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum975 (mem446 Elkies28.K28Z041.datum975 hm2) ⟨89392, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148568

namespace Row148569
local instance : Fact (Nat.Prime 1152989) := ⟨Elkies28.K28Z041.datum978.prime⟩
noncomputable def split : SplitData 1152989 where
  t0 := Elkies28.K28Z041.datum978.translatedRoot
  t1 := Elkies28.K28Z041.datum979.translatedRoot
  t2 := Elkies28.K28Z041.datum980.translatedRoot
  exponent := Elkies28.K28Z041.datum978.exponent
  root0 := Elkies28.K28Z041.datum978.root
  root1 := Elkies28.K28Z041.datum979.root
  root2 := Elkies28.K28Z041.datum980.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148569)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89395, by decide⟩ ⟨89396, by decide⟩ ⟨89397, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148569) = [(89395, 2), (89396, 2), (89397, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum978 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum979 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum980 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum978 (mem446 Elkies28.K28Z041.datum978 hm0) ⟨89395, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum979 (mem446 Elkies28.K28Z041.datum979 hm1) ⟨89396, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum980 (mem446 Elkies28.K28Z041.datum980 hm2) ⟨89397, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148569

namespace Row148570
local instance : Fact (Nat.Prime 1153211) := ⟨Elkies28.K28Z041.datum988.prime⟩
noncomputable def split : SplitData 1153211 where
  t0 := Elkies28.K28Z041.datum988.translatedRoot
  t1 := Elkies28.K28Z041.datum989.translatedRoot
  t2 := Elkies28.K28Z041.datum990.translatedRoot
  exponent := Elkies28.K28Z041.datum988.exponent
  root0 := Elkies28.K28Z041.datum988.root
  root1 := Elkies28.K28Z041.datum989.root
  root2 := Elkies28.K28Z041.datum990.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148570)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89405, by decide⟩ ⟨89406, by decide⟩ ⟨89407, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148570) = [(89405, 2), (89406, 2), (89407, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum988 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum989 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum990 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum988 (mem447 Elkies28.K28Z041.datum988 hm0) ⟨89405, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum989 (mem447 Elkies28.K28Z041.datum989 hm1) ⟨89406, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum990 (mem447 Elkies28.K28Z041.datum990 hm2) ⟨89407, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148570

namespace Row148571
local instance : Fact (Nat.Prime 1153249) := ⟨Elkies28.K28Z041.datum994.prime⟩
noncomputable def split : SplitData 1153249 where
  t0 := Elkies28.K28Z041.datum994.translatedRoot
  t1 := Elkies28.K28Z041.datum995.translatedRoot
  t2 := Elkies28.K28Z041.datum996.translatedRoot
  exponent := Elkies28.K28Z041.datum994.exponent
  root0 := Elkies28.K28Z041.datum994.root
  root1 := Elkies28.K28Z041.datum995.root
  root2 := Elkies28.K28Z041.datum996.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148571)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89411, by decide⟩ ⟨89412, by decide⟩ ⟨89413, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148571) = [(89411, 2), (89412, 2), (89413, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum994 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum995 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum996 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum994 (mem447 Elkies28.K28Z041.datum994 hm0) ⟨89411, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum995 (mem447 Elkies28.K28Z041.datum995 hm1) ⟨89412, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum996 (mem447 Elkies28.K28Z041.datum996 hm2) ⟨89413, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148571

namespace Row148572
local instance : Fact (Nat.Prime 1153421) := ⟨Elkies28.K28Z042.datum005.prime⟩
noncomputable def split : SplitData 1153421 where
  t0 := Elkies28.K28Z042.datum005.translatedRoot
  t1 := Elkies28.K28Z042.datum006.translatedRoot
  t2 := Elkies28.K28Z042.datum007.translatedRoot
  exponent := Elkies28.K28Z042.datum005.exponent
  root0 := Elkies28.K28Z042.datum005.root
  root1 := Elkies28.K28Z042.datum006.root
  root2 := Elkies28.K28Z042.datum007.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148572)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89422, by decide⟩ ⟨89423, by decide⟩ ⟨89424, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148572) = [(89422, 2), (89423, 2), (89424, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum005 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum006 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum007 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum005 (mem447 Elkies28.K28Z042.datum005 hm0) ⟨89422, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum006 (mem447 Elkies28.K28Z042.datum006 hm1) ⟨89423, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum007 (mem447 Elkies28.K28Z042.datum007 hm2) ⟨89424, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148572

namespace Row148573
local instance : Fact (Nat.Prime 1153429) := ⟨Elkies28.K28Z042.datum008.prime⟩
noncomputable def split : SplitData 1153429 where
  t0 := Elkies28.K28Z042.datum008.translatedRoot
  t1 := Elkies28.K28Z042.datum009.translatedRoot
  t2 := Elkies28.K28Z042.datum010.translatedRoot
  exponent := Elkies28.K28Z042.datum008.exponent
  root0 := Elkies28.K28Z042.datum008.root
  root1 := Elkies28.K28Z042.datum009.root
  root2 := Elkies28.K28Z042.datum010.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148573)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89425, by decide⟩ ⟨89426, by decide⟩ ⟨89427, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148573) = [(89425, 2), (89426, 2), (89427, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum008 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum009 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum010 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum008 (mem447 Elkies28.K28Z042.datum008 hm0) ⟨89425, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum009 (mem447 Elkies28.K28Z042.datum009 hm1) ⟨89426, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum010 (mem447 Elkies28.K28Z042.datum010 hm2) ⟨89427, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148573

namespace Row148574
local instance : Fact (Nat.Prime 1153441) := ⟨Elkies28.K28Z042.datum011.prime⟩
noncomputable def split : SplitData 1153441 where
  t0 := Elkies28.K28Z042.datum011.translatedRoot
  t1 := Elkies28.K28Z042.datum012.translatedRoot
  t2 := Elkies28.K28Z042.datum013.translatedRoot
  exponent := Elkies28.K28Z042.datum011.exponent
  root0 := Elkies28.K28Z042.datum011.root
  root1 := Elkies28.K28Z042.datum012.root
  root2 := Elkies28.K28Z042.datum013.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148574)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89428, by decide⟩ ⟨89429, by decide⟩ ⟨89430, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148574) = [(89428, 2), (89429, 2), (89430, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum011 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum012 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum013 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum011 (mem447 Elkies28.K28Z042.datum011 hm0) ⟨89428, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum012 (mem447 Elkies28.K28Z042.datum012 hm1) ⟨89429, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum013 (mem447 Elkies28.K28Z042.datum013 hm2) ⟨89430, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148574

namespace Row148575
local instance : Fact (Nat.Prime 1153459) := ⟨Elkies28.K28Z042.datum014.prime⟩
noncomputable def split : SplitData 1153459 where
  t0 := Elkies28.K28Z042.datum014.translatedRoot
  t1 := Elkies28.K28Z042.datum015.translatedRoot
  t2 := Elkies28.K28Z042.datum016.translatedRoot
  exponent := Elkies28.K28Z042.datum014.exponent
  root0 := Elkies28.K28Z042.datum014.root
  root1 := Elkies28.K28Z042.datum015.root
  root2 := Elkies28.K28Z042.datum016.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148575)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89431, by decide⟩ ⟨89432, by decide⟩ ⟨89433, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148575) = [(89431, 2), (89432, 2), (89433, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum014 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum015 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum016 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum014 (mem447 Elkies28.K28Z042.datum014 hm0) ⟨89431, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum015 (mem447 Elkies28.K28Z042.datum015 hm1) ⟨89432, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum016 (mem447 Elkies28.K28Z042.datum016 hm2) ⟨89433, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148575

namespace Row148576
local instance : Fact (Nat.Prime 1153483) := ⟨Elkies28.K28Z042.datum018.prime⟩
noncomputable def split : SplitData 1153483 where
  t0 := Elkies28.K28Z042.datum018.translatedRoot
  t1 := Elkies28.K28Z042.datum019.translatedRoot
  t2 := Elkies28.K28Z042.datum020.translatedRoot
  exponent := Elkies28.K28Z042.datum018.exponent
  root0 := Elkies28.K28Z042.datum018.root
  root1 := Elkies28.K28Z042.datum019.root
  root2 := Elkies28.K28Z042.datum020.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148576)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89435, by decide⟩ ⟨89436, by decide⟩ ⟨89437, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148576) = [(89435, 2), (89436, 2), (89437, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum018 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum019 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum020 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum018 (mem447 Elkies28.K28Z042.datum018 hm0) ⟨89435, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum019 (mem447 Elkies28.K28Z042.datum019 hm1) ⟨89436, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum020 (mem447 Elkies28.K28Z042.datum020 hm2) ⟨89437, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148576

namespace Row148577
local instance : Fact (Nat.Prime 1153553) := ⟨Elkies28.K28Z042.datum023.prime⟩
noncomputable def split : SplitData 1153553 where
  t0 := Elkies28.K28Z042.datum023.translatedRoot
  t1 := Elkies28.K28Z042.datum024.translatedRoot
  t2 := Elkies28.K28Z042.datum025.translatedRoot
  exponent := Elkies28.K28Z042.datum023.exponent
  root0 := Elkies28.K28Z042.datum023.root
  root1 := Elkies28.K28Z042.datum024.root
  root2 := Elkies28.K28Z042.datum025.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148577)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89440, by decide⟩ ⟨89441, by decide⟩ ⟨89442, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148577) = [(89440, 2), (89441, 2), (89442, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum023 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum024 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum025 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum023 (mem447 Elkies28.K28Z042.datum023 hm0) ⟨89440, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum024 (mem447 Elkies28.K28Z042.datum024 hm1) ⟨89441, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum025 (mem447 Elkies28.K28Z042.datum025 hm2) ⟨89442, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148577

namespace Row148578
local instance : Fact (Nat.Prime 1153573) := ⟨Elkies28.K28Z042.datum026.prime⟩
noncomputable def split : SplitData 1153573 where
  t0 := Elkies28.K28Z042.datum026.translatedRoot
  t1 := Elkies28.K28Z042.datum027.translatedRoot
  t2 := Elkies28.K28Z042.datum028.translatedRoot
  exponent := Elkies28.K28Z042.datum026.exponent
  root0 := Elkies28.K28Z042.datum026.root
  root1 := Elkies28.K28Z042.datum027.root
  root2 := Elkies28.K28Z042.datum028.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148578)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89443, by decide⟩ ⟨89444, by decide⟩ ⟨89445, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148578) = [(89443, 2), (89444, 2), (89445, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum026 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum027 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum028 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum026 (mem447 Elkies28.K28Z042.datum026 hm0) ⟨89443, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum027 (mem447 Elkies28.K28Z042.datum027 hm1) ⟨89444, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum028 (mem447 Elkies28.K28Z042.datum028 hm2) ⟨89445, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148578

namespace Row148579
local instance : Fact (Nat.Prime 1153577) := ⟨Elkies28.K28Z042.datum029.prime⟩
noncomputable def split : SplitData 1153577 where
  t0 := Elkies28.K28Z042.datum029.translatedRoot
  t1 := Elkies28.K28Z042.datum030.translatedRoot
  t2 := Elkies28.K28Z042.datum031.translatedRoot
  exponent := Elkies28.K28Z042.datum029.exponent
  root0 := Elkies28.K28Z042.datum029.root
  root1 := Elkies28.K28Z042.datum030.root
  root2 := Elkies28.K28Z042.datum031.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148579)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89446, by decide⟩ ⟨89447, by decide⟩ ⟨89448, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148579) = [(89446, 2), (89447, 2), (89448, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum029 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum030 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum031 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum029 (mem447 Elkies28.K28Z042.datum029 hm0) ⟨89446, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum030 (mem447 Elkies28.K28Z042.datum030 hm1) ⟨89447, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum031 (mem447 Elkies28.K28Z042.datum031 hm2) ⟨89448, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148579

namespace Row148580
local instance : Fact (Nat.Prime 1153613) := ⟨Elkies28.K28Z042.datum032.prime⟩
noncomputable def split : SplitData 1153613 where
  t0 := Elkies28.K28Z042.datum032.translatedRoot
  t1 := Elkies28.K28Z042.datum033.translatedRoot
  t2 := Elkies28.K28Z042.datum034.translatedRoot
  exponent := Elkies28.K28Z042.datum032.exponent
  root0 := Elkies28.K28Z042.datum032.root
  root1 := Elkies28.K28Z042.datum033.root
  root2 := Elkies28.K28Z042.datum034.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148580)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89449, by decide⟩ ⟨89450, by decide⟩ ⟨89451, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148580) = [(89449, 2), (89450, 2), (89451, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum032 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum033 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum034 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum032 (mem447 Elkies28.K28Z042.datum032 hm0) ⟨89449, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum033 (mem447 Elkies28.K28Z042.datum033 hm1) ⟨89450, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum034 (mem447 Elkies28.K28Z042.datum034 hm2) ⟨89451, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148580

namespace Row148581
local instance : Fact (Nat.Prime 1153643) := ⟨Elkies28.K28Z042.datum036.prime⟩
noncomputable def split : SplitData 1153643 where
  t0 := Elkies28.K28Z042.datum036.translatedRoot
  t1 := Elkies28.K28Z042.datum037.translatedRoot
  t2 := Elkies28.K28Z042.datum038.translatedRoot
  exponent := Elkies28.K28Z042.datum036.exponent
  root0 := Elkies28.K28Z042.datum036.root
  root1 := Elkies28.K28Z042.datum037.root
  root2 := Elkies28.K28Z042.datum038.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148581)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89453, by decide⟩ ⟨89454, by decide⟩ ⟨89455, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148581) = [(89453, 2), (89454, 2), (89455, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum036 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum037 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum038 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum036 (mem447 Elkies28.K28Z042.datum036 hm0) ⟨89453, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum037 (mem447 Elkies28.K28Z042.datum037 hm1) ⟨89454, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum038 (mem447 Elkies28.K28Z042.datum038 hm2) ⟨89455, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148581

namespace Row148582
local instance : Fact (Nat.Prime 1153973) := ⟨Elkies28.K28Z042.datum050.prime⟩
noncomputable def split : SplitData 1153973 where
  t0 := Elkies28.K28Z042.datum050.translatedRoot
  t1 := Elkies28.K28Z042.datum051.translatedRoot
  t2 := Elkies28.K28Z042.datum052.translatedRoot
  exponent := Elkies28.K28Z042.datum050.exponent
  root0 := Elkies28.K28Z042.datum050.root
  root1 := Elkies28.K28Z042.datum051.root
  root2 := Elkies28.K28Z042.datum052.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148582)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89467, by decide⟩ ⟨89468, by decide⟩ ⟨89469, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148582) = [(89467, 2), (89468, 2), (89469, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum050 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum051 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum052 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum050 (mem447 Elkies28.K28Z042.datum050 hm0) ⟨89467, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum051 (mem447 Elkies28.K28Z042.datum051 hm1) ⟨89468, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum052 (mem447 Elkies28.K28Z042.datum052 hm2) ⟨89469, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148582

namespace Row148583
local instance : Fact (Nat.Prime 1154039) := ⟨Elkies28.K28Z042.datum055.prime⟩
noncomputable def split : SplitData 1154039 where
  t0 := Elkies28.K28Z042.datum055.translatedRoot
  t1 := Elkies28.K28Z042.datum056.translatedRoot
  t2 := Elkies28.K28Z042.datum057.translatedRoot
  exponent := Elkies28.K28Z042.datum055.exponent
  root0 := Elkies28.K28Z042.datum055.root
  root1 := Elkies28.K28Z042.datum056.root
  root2 := Elkies28.K28Z042.datum057.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148583)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89472, by decide⟩ ⟨89473, by decide⟩ ⟨89474, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148583) = [(89472, 2), (89473, 2), (89474, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum055 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum056 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum057 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum055 (mem447 Elkies28.K28Z042.datum055 hm0) ⟨89472, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum056 (mem447 Elkies28.K28Z042.datum056 hm1) ⟨89473, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum057 (mem447 Elkies28.K28Z042.datum057 hm2) ⟨89474, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148583

namespace Row148584
local instance : Fact (Nat.Prime 1154159) := ⟨Elkies28.K28Z042.datum062.prime⟩
noncomputable def split : SplitData 1154159 where
  t0 := Elkies28.K28Z042.datum062.translatedRoot
  t1 := Elkies28.K28Z042.datum063.translatedRoot
  t2 := Elkies28.K28Z042.datum064.translatedRoot
  exponent := Elkies28.K28Z042.datum062.exponent
  root0 := Elkies28.K28Z042.datum062.root
  root1 := Elkies28.K28Z042.datum063.root
  root2 := Elkies28.K28Z042.datum064.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148584)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89479, by decide⟩ ⟨89480, by decide⟩ ⟨89481, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148584) = [(89479, 2), (89480, 2), (89481, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum062 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum063 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum064 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum062 (mem447 Elkies28.K28Z042.datum062 hm0) ⟨89479, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum063 (mem447 Elkies28.K28Z042.datum063 hm1) ⟨89480, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum064 (mem447 Elkies28.K28Z042.datum064 hm2) ⟨89481, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148584

namespace Row148585
local instance : Fact (Nat.Prime 1154233) := ⟨Elkies28.K28Z042.datum070.prime⟩
noncomputable def split : SplitData 1154233 where
  t0 := Elkies28.K28Z042.datum070.translatedRoot
  t1 := Elkies28.K28Z042.datum071.translatedRoot
  t2 := Elkies28.K28Z042.datum072.translatedRoot
  exponent := Elkies28.K28Z042.datum070.exponent
  root0 := Elkies28.K28Z042.datum070.root
  root1 := Elkies28.K28Z042.datum071.root
  root2 := Elkies28.K28Z042.datum072.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148585)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89487, by decide⟩ ⟨89488, by decide⟩ ⟨89489, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148585) = [(89487, 2), (89488, 2), (89489, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum070 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum071 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum072 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum070 (mem447 Elkies28.K28Z042.datum070 hm0) ⟨89487, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum071 (mem447 Elkies28.K28Z042.datum071 hm1) ⟨89488, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum072 (mem447 Elkies28.K28Z042.datum072 hm2) ⟨89489, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148585

namespace Row148586
local instance : Fact (Nat.Prime 1154323) := ⟨Elkies28.K28Z042.datum078.prime⟩
noncomputable def split : SplitData 1154323 where
  t0 := Elkies28.K28Z042.datum078.translatedRoot
  t1 := Elkies28.K28Z042.datum079.translatedRoot
  t2 := Elkies28.K28Z042.datum080.translatedRoot
  exponent := Elkies28.K28Z042.datum078.exponent
  root0 := Elkies28.K28Z042.datum078.root
  root1 := Elkies28.K28Z042.datum079.root
  root2 := Elkies28.K28Z042.datum080.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148586)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89495, by decide⟩ ⟨89496, by decide⟩ ⟨89497, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148586) = [(89495, 2), (89496, 2), (89497, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum078 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum079 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum080 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum078 (mem447 Elkies28.K28Z042.datum078 hm0) ⟨89495, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum079 (mem447 Elkies28.K28Z042.datum079 hm1) ⟨89496, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum080 (mem447 Elkies28.K28Z042.datum080 hm2) ⟨89497, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148586

namespace Row148587
local instance : Fact (Nat.Prime 1154369) := ⟨Elkies28.K28Z042.datum083.prime⟩
noncomputable def split : SplitData 1154369 where
  t0 := Elkies28.K28Z042.datum083.translatedRoot
  t1 := Elkies28.K28Z042.datum084.translatedRoot
  t2 := Elkies28.K28Z042.datum085.translatedRoot
  exponent := Elkies28.K28Z042.datum083.exponent
  root0 := Elkies28.K28Z042.datum083.root
  root1 := Elkies28.K28Z042.datum084.root
  root2 := Elkies28.K28Z042.datum085.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148587)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89500, by decide⟩ ⟨89501, by decide⟩ ⟨89502, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148587) = [(89500, 2), (89501, 2), (89502, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum083 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum084 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum085 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum083 (mem447 Elkies28.K28Z042.datum083 hm0) ⟨89500, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum084 (mem447 Elkies28.K28Z042.datum084 hm1) ⟨89501, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum085 (mem447 Elkies28.K28Z042.datum085 hm2) ⟨89502, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148587

namespace Row148588
local instance : Fact (Nat.Prime 1154467) := ⟨Elkies28.K28Z042.datum089.prime⟩
noncomputable def split : SplitData 1154467 where
  t0 := Elkies28.K28Z042.datum089.translatedRoot
  t1 := Elkies28.K28Z042.datum090.translatedRoot
  t2 := Elkies28.K28Z042.datum091.translatedRoot
  exponent := Elkies28.K28Z042.datum089.exponent
  root0 := Elkies28.K28Z042.datum089.root
  root1 := Elkies28.K28Z042.datum090.root
  root2 := Elkies28.K28Z042.datum091.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148588)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89506, by decide⟩ ⟨89507, by decide⟩ ⟨89508, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148588) = [(89506, 2), (89507, 2), (89508, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum089 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum090 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum091 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum089 (mem447 Elkies28.K28Z042.datum089 hm0) ⟨89506, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum090 (mem447 Elkies28.K28Z042.datum090 hm1) ⟨89507, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum091 (mem447 Elkies28.K28Z042.datum091 hm2) ⟨89508, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148588

namespace Row148589
local instance : Fact (Nat.Prime 1154473) := ⟨Elkies28.K28Z042.datum092.prime⟩
noncomputable def split : SplitData 1154473 where
  t0 := Elkies28.K28Z042.datum092.translatedRoot
  t1 := Elkies28.K28Z042.datum093.translatedRoot
  t2 := Elkies28.K28Z042.datum094.translatedRoot
  exponent := Elkies28.K28Z042.datum092.exponent
  root0 := Elkies28.K28Z042.datum092.root
  root1 := Elkies28.K28Z042.datum093.root
  root2 := Elkies28.K28Z042.datum094.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148589)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89509, by decide⟩ ⟨89510, by decide⟩ ⟨89511, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148589) = [(89509, 2), (89510, 2), (89511, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum092 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum093 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum094 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum092 (mem447 Elkies28.K28Z042.datum092 hm0) ⟨89509, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum093 (mem447 Elkies28.K28Z042.datum093 hm1) ⟨89510, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum094 (mem447 Elkies28.K28Z042.datum094 hm2) ⟨89511, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148589

namespace Row148590
local instance : Fact (Nat.Prime 1154539) := ⟨Elkies28.K28Z042.datum097.prime⟩
noncomputable def split : SplitData 1154539 where
  t0 := Elkies28.K28Z042.datum097.translatedRoot
  t1 := Elkies28.K28Z042.datum098.translatedRoot
  t2 := Elkies28.K28Z042.datum099.translatedRoot
  exponent := Elkies28.K28Z042.datum097.exponent
  root0 := Elkies28.K28Z042.datum097.root
  root1 := Elkies28.K28Z042.datum098.root
  root2 := Elkies28.K28Z042.datum099.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148590)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89514, by decide⟩ ⟨89515, by decide⟩ ⟨89516, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148590) = [(89514, 2), (89515, 2), (89516, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum097 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum098 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum099 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum097 (mem447 Elkies28.K28Z042.datum097 hm0) ⟨89514, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum098 (mem447 Elkies28.K28Z042.datum098 hm1) ⟨89515, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum099 (mem447 Elkies28.K28Z042.datum099 hm2) ⟨89516, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148590

namespace Row148591
local instance : Fact (Nat.Prime 1154567) := ⟨Elkies28.K28Z042.datum103.prime⟩
noncomputable def split : SplitData 1154567 where
  t0 := Elkies28.K28Z042.datum103.translatedRoot
  t1 := Elkies28.K28Z042.datum104.translatedRoot
  t2 := Elkies28.K28Z042.datum105.translatedRoot
  exponent := Elkies28.K28Z042.datum103.exponent
  root0 := Elkies28.K28Z042.datum103.root
  root1 := Elkies28.K28Z042.datum104.root
  root2 := Elkies28.K28Z042.datum105.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148591)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89520, by decide⟩ ⟨89521, by decide⟩ ⟨89522, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148591) = [(89520, 2), (89521, 2), (89522, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum103 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum104 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum105 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum103 (mem447 Elkies28.K28Z042.datum103 hm0) ⟨89520, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum104 (mem447 Elkies28.K28Z042.datum104 hm1) ⟨89521, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum105 (mem447 Elkies28.K28Z042.datum105 hm2) ⟨89522, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148591

namespace Row148592
local instance : Fact (Nat.Prime 1154579) := ⟨Elkies28.K28Z042.datum106.prime⟩
noncomputable def split : SplitData 1154579 where
  t0 := Elkies28.K28Z042.datum106.translatedRoot
  t1 := Elkies28.K28Z042.datum107.translatedRoot
  t2 := Elkies28.K28Z042.datum108.translatedRoot
  exponent := Elkies28.K28Z042.datum106.exponent
  root0 := Elkies28.K28Z042.datum106.root
  root1 := Elkies28.K28Z042.datum107.root
  root2 := Elkies28.K28Z042.datum108.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148592)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89523, by decide⟩ ⟨89524, by decide⟩ ⟨89525, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148592) = [(89523, 2), (89524, 2), (89525, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum106 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum107 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum108 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum106 (mem447 Elkies28.K28Z042.datum106 hm0) ⟨89523, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum107 (mem447 Elkies28.K28Z042.datum107 hm1) ⟨89524, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum108 (mem447 Elkies28.K28Z042.datum108 hm2) ⟨89525, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148592

namespace Row148593
local instance : Fact (Nat.Prime 1154581) := ⟨Elkies28.K28Z042.datum109.prime⟩
noncomputable def split : SplitData 1154581 where
  t0 := Elkies28.K28Z042.datum109.translatedRoot
  t1 := Elkies28.K28Z042.datum110.translatedRoot
  t2 := Elkies28.K28Z042.datum111.translatedRoot
  exponent := Elkies28.K28Z042.datum109.exponent
  root0 := Elkies28.K28Z042.datum109.root
  root1 := Elkies28.K28Z042.datum110.root
  root2 := Elkies28.K28Z042.datum111.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148593)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89526, by decide⟩ ⟨89527, by decide⟩ ⟨89528, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148593) = [(89526, 2), (89527, 2), (89528, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum109 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum110 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum111 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum109 (mem447 Elkies28.K28Z042.datum109 hm0) ⟨89526, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum110 (mem447 Elkies28.K28Z042.datum110 hm1) ⟨89527, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum111 (mem447 Elkies28.K28Z042.datum111 hm2) ⟨89528, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148593

namespace Row148594
local instance : Fact (Nat.Prime 1154603) := ⟨Elkies28.K28Z042.datum112.prime⟩
noncomputable def split : SplitData 1154603 where
  t0 := Elkies28.K28Z042.datum112.translatedRoot
  t1 := Elkies28.K28Z042.datum113.translatedRoot
  t2 := Elkies28.K28Z042.datum114.translatedRoot
  exponent := Elkies28.K28Z042.datum112.exponent
  root0 := Elkies28.K28Z042.datum112.root
  root1 := Elkies28.K28Z042.datum113.root
  root2 := Elkies28.K28Z042.datum114.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148594)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89529, by decide⟩ ⟨89530, by decide⟩ ⟨89531, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148594) = [(89529, 2), (89530, 2), (89531, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum112 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum113 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum114 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum112 (mem447 Elkies28.K28Z042.datum112 hm0) ⟨89529, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum113 (mem447 Elkies28.K28Z042.datum113 hm1) ⟨89530, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum114 (mem447 Elkies28.K28Z042.datum114 hm2) ⟨89531, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148594

namespace Row148595
local instance : Fact (Nat.Prime 1154849) := ⟨Elkies28.K28Z042.datum122.prime⟩
noncomputable def split : SplitData 1154849 where
  t0 := Elkies28.K28Z042.datum122.translatedRoot
  t1 := Elkies28.K28Z042.datum123.translatedRoot
  t2 := Elkies28.K28Z042.datum124.translatedRoot
  exponent := Elkies28.K28Z042.datum122.exponent
  root0 := Elkies28.K28Z042.datum122.root
  root1 := Elkies28.K28Z042.datum123.root
  root2 := Elkies28.K28Z042.datum124.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148595)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89539, by decide⟩ ⟨89540, by decide⟩ ⟨89541, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148595) = [(89539, 2), (89540, 2), (89541, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum122 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum123 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum124 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum122 (mem447 Elkies28.K28Z042.datum122 hm0) ⟨89539, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum123 (mem447 Elkies28.K28Z042.datum123 hm1) ⟨89540, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum124 (mem447 Elkies28.K28Z042.datum124 hm2) ⟨89541, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148595

namespace Row148596
local instance : Fact (Nat.Prime 1154927) := ⟨Elkies28.K28Z042.datum129.prime⟩
noncomputable def split : SplitData 1154927 where
  t0 := Elkies28.K28Z042.datum129.translatedRoot
  t1 := Elkies28.K28Z042.datum130.translatedRoot
  t2 := Elkies28.K28Z042.datum131.translatedRoot
  exponent := Elkies28.K28Z042.datum129.exponent
  root0 := Elkies28.K28Z042.datum129.root
  root1 := Elkies28.K28Z042.datum130.root
  root2 := Elkies28.K28Z042.datum131.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148596)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89546, by decide⟩ ⟨89547, by decide⟩ ⟨89548, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148596) = [(89546, 2), (89547, 2), (89548, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum129 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum130 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum131 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum129 (mem447 Elkies28.K28Z042.datum129 hm0) ⟨89546, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum130 (mem447 Elkies28.K28Z042.datum130 hm1) ⟨89547, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum131 (mem447 Elkies28.K28Z042.datum131 hm2) ⟨89548, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148596

namespace Row148597
local instance : Fact (Nat.Prime 1155053) := ⟨Elkies28.K28Z042.datum138.prime⟩
noncomputable def split : SplitData 1155053 where
  t0 := Elkies28.K28Z042.datum138.translatedRoot
  t1 := Elkies28.K28Z042.datum139.translatedRoot
  t2 := Elkies28.K28Z042.datum140.translatedRoot
  exponent := Elkies28.K28Z042.datum138.exponent
  root0 := Elkies28.K28Z042.datum138.root
  root1 := Elkies28.K28Z042.datum139.root
  root2 := Elkies28.K28Z042.datum140.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148597)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89555, by decide⟩ ⟨89556, by decide⟩ ⟨89557, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148597) = [(89555, 2), (89556, 2), (89557, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum138 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum139 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum140 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum138 (mem447 Elkies28.K28Z042.datum138 hm0) ⟨89555, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum139 (mem447 Elkies28.K28Z042.datum139 hm1) ⟨89556, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum140 (mem447 Elkies28.K28Z042.datum140 hm2) ⟨89557, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148597

namespace Row148598
local instance : Fact (Nat.Prime 1155101) := ⟨Elkies28.K28Z042.datum143.prime⟩
noncomputable def split : SplitData 1155101 where
  t0 := Elkies28.K28Z042.datum143.translatedRoot
  t1 := Elkies28.K28Z042.datum144.translatedRoot
  t2 := Elkies28.K28Z042.datum145.translatedRoot
  exponent := Elkies28.K28Z042.datum143.exponent
  root0 := Elkies28.K28Z042.datum143.root
  root1 := Elkies28.K28Z042.datum144.root
  root2 := Elkies28.K28Z042.datum145.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148598)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89560, by decide⟩ ⟨89561, by decide⟩ ⟨89562, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148598) = [(89560, 2), (89561, 2), (89562, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum143 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum144 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum145 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum143 (mem447 Elkies28.K28Z042.datum143 hm0) ⟨89560, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum144 (mem447 Elkies28.K28Z042.datum144 hm1) ⟨89561, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum145 (mem447 Elkies28.K28Z042.datum145 hm2) ⟨89562, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148598

namespace Row148599
local instance : Fact (Nat.Prime 1155107) := ⟨Elkies28.K28Z042.datum146.prime⟩
noncomputable def split : SplitData 1155107 where
  t0 := Elkies28.K28Z042.datum146.translatedRoot
  t1 := Elkies28.K28Z042.datum147.translatedRoot
  t2 := Elkies28.K28Z042.datum148.translatedRoot
  exponent := Elkies28.K28Z042.datum146.exponent
  root0 := Elkies28.K28Z042.datum146.root
  root1 := Elkies28.K28Z042.datum147.root
  root2 := Elkies28.K28Z042.datum148.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148599)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89563, by decide⟩ ⟨89564, by decide⟩ ⟨89565, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148599) = [(89563, 2), (89564, 2), (89565, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum146 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum147 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum148 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum146 (mem447 Elkies28.K28Z042.datum146 hm0) ⟨89563, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum147 (mem447 Elkies28.K28Z042.datum147 hm1) ⟨89564, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum148 (mem447 Elkies28.K28Z042.datum148 hm2) ⟨89565, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148599

namespace Row148600
local instance : Fact (Nat.Prime 1155239) := ⟨Elkies28.K28Z042.datum154.prime⟩
noncomputable def split : SplitData 1155239 where
  t0 := Elkies28.K28Z042.datum154.translatedRoot
  t1 := Elkies28.K28Z042.datum155.translatedRoot
  t2 := Elkies28.K28Z042.datum156.translatedRoot
  exponent := Elkies28.K28Z042.datum154.exponent
  root0 := Elkies28.K28Z042.datum154.root
  root1 := Elkies28.K28Z042.datum155.root
  root2 := Elkies28.K28Z042.datum156.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148600)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89571, by decide⟩ ⟨89572, by decide⟩ ⟨89573, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148600) = [(89571, 2), (89572, 2), (89573, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum154 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum155 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum156 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum154 (mem447 Elkies28.K28Z042.datum154 hm0) ⟨89571, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum155 (mem447 Elkies28.K28Z042.datum155 hm1) ⟨89572, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum156 (mem447 Elkies28.K28Z042.datum156 hm2) ⟨89573, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148600

namespace Row148601
local instance : Fact (Nat.Prime 1155293) := ⟨Elkies28.K28Z042.datum157.prime⟩
noncomputable def split : SplitData 1155293 where
  t0 := Elkies28.K28Z042.datum157.translatedRoot
  t1 := Elkies28.K28Z042.datum158.translatedRoot
  t2 := Elkies28.K28Z042.datum159.translatedRoot
  exponent := Elkies28.K28Z042.datum157.exponent
  root0 := Elkies28.K28Z042.datum157.root
  root1 := Elkies28.K28Z042.datum158.root
  root2 := Elkies28.K28Z042.datum159.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148601)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89574, by decide⟩ ⟨89575, by decide⟩ ⟨89576, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148601) = [(89574, 2), (89575, 2), (89576, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum157 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum158 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum159 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum157 (mem447 Elkies28.K28Z042.datum157 hm0) ⟨89574, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum158 (mem447 Elkies28.K28Z042.datum158 hm1) ⟨89575, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum159 (mem447 Elkies28.K28Z042.datum159 hm2) ⟨89576, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148601

namespace Row148602
local instance : Fact (Nat.Prime 1155311) := ⟨Elkies28.K28Z042.datum160.prime⟩
noncomputable def split : SplitData 1155311 where
  t0 := Elkies28.K28Z042.datum160.translatedRoot
  t1 := Elkies28.K28Z042.datum161.translatedRoot
  t2 := Elkies28.K28Z042.datum162.translatedRoot
  exponent := Elkies28.K28Z042.datum160.exponent
  root0 := Elkies28.K28Z042.datum160.root
  root1 := Elkies28.K28Z042.datum161.root
  root2 := Elkies28.K28Z042.datum162.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148602)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89577, by decide⟩ ⟨89578, by decide⟩ ⟨89579, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148602) = [(89577, 2), (89578, 2), (89579, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum160 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum161 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum162 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum160 (mem447 Elkies28.K28Z042.datum160 hm0) ⟨89577, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum161 (mem447 Elkies28.K28Z042.datum161 hm1) ⟨89578, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum162 (mem447 Elkies28.K28Z042.datum162 hm2) ⟨89579, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148602

namespace Row148603
local instance : Fact (Nat.Prime 1155379) := ⟨Elkies28.K28Z042.datum164.prime⟩
noncomputable def split : SplitData 1155379 where
  t0 := Elkies28.K28Z042.datum164.translatedRoot
  t1 := Elkies28.K28Z042.datum165.translatedRoot
  t2 := Elkies28.K28Z042.datum166.translatedRoot
  exponent := Elkies28.K28Z042.datum164.exponent
  root0 := Elkies28.K28Z042.datum164.root
  root1 := Elkies28.K28Z042.datum165.root
  root2 := Elkies28.K28Z042.datum166.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148603)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89581, by decide⟩ ⟨89582, by decide⟩ ⟨89583, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148603) = [(89581, 2), (89582, 2), (89583, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum164 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum165 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum166 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum164 (mem447 Elkies28.K28Z042.datum164 hm0) ⟨89581, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum165 (mem447 Elkies28.K28Z042.datum165 hm1) ⟨89582, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum166 (mem447 Elkies28.K28Z042.datum166 hm2) ⟨89583, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148603

namespace Row148604
local instance : Fact (Nat.Prime 1155431) := ⟨Elkies28.K28Z042.datum168.prime⟩
noncomputable def split : SplitData 1155431 where
  t0 := Elkies28.K28Z042.datum168.translatedRoot
  t1 := Elkies28.K28Z042.datum169.translatedRoot
  t2 := Elkies28.K28Z042.datum170.translatedRoot
  exponent := Elkies28.K28Z042.datum168.exponent
  root0 := Elkies28.K28Z042.datum168.root
  root1 := Elkies28.K28Z042.datum169.root
  root2 := Elkies28.K28Z042.datum170.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148604)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89585, by decide⟩ ⟨89586, by decide⟩ ⟨89587, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148604) = [(89585, 2), (89586, 2), (89587, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum168 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum169 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum170 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum168 (mem447 Elkies28.K28Z042.datum168 hm0) ⟨89585, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum169 (mem447 Elkies28.K28Z042.datum169 hm1) ⟨89586, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum170 (mem447 Elkies28.K28Z042.datum170 hm2) ⟨89587, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148604

namespace Row148605
local instance : Fact (Nat.Prime 1155527) := ⟨Elkies28.K28Z042.datum174.prime⟩
noncomputable def split : SplitData 1155527 where
  t0 := Elkies28.K28Z042.datum174.translatedRoot
  t1 := Elkies28.K28Z042.datum175.translatedRoot
  t2 := Elkies28.K28Z042.datum176.translatedRoot
  exponent := Elkies28.K28Z042.datum174.exponent
  root0 := Elkies28.K28Z042.datum174.root
  root1 := Elkies28.K28Z042.datum175.root
  root2 := Elkies28.K28Z042.datum176.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148605)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89591, by decide⟩ ⟨89592, by decide⟩ ⟨89593, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148605) = [(89591, 2), (89592, 2), (89593, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum174 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum175 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum176 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum174 (mem447 Elkies28.K28Z042.datum174 hm0) ⟨89591, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum175 (mem447 Elkies28.K28Z042.datum175 hm1) ⟨89592, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum176 (mem447 Elkies28.K28Z042.datum176 hm2) ⟨89593, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148605

namespace Row148606
local instance : Fact (Nat.Prime 1155529) := ⟨Elkies28.K28Z042.datum177.prime⟩
noncomputable def split : SplitData 1155529 where
  t0 := Elkies28.K28Z042.datum177.translatedRoot
  t1 := Elkies28.K28Z042.datum178.translatedRoot
  t2 := Elkies28.K28Z042.datum179.translatedRoot
  exponent := Elkies28.K28Z042.datum177.exponent
  root0 := Elkies28.K28Z042.datum177.root
  root1 := Elkies28.K28Z042.datum178.root
  root2 := Elkies28.K28Z042.datum179.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148606)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89594, by decide⟩ ⟨89595, by decide⟩ ⟨89596, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148606) = [(89594, 2), (89595, 2), (89596, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum177 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum178 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum179 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum177 (mem447 Elkies28.K28Z042.datum177 hm0) ⟨89594, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum178 (mem447 Elkies28.K28Z042.datum178 hm1) ⟨89595, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum179 (mem447 Elkies28.K28Z042.datum179 hm2) ⟨89596, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148606

namespace Row148607
local instance : Fact (Nat.Prime 1155569) := ⟨Elkies28.K28Z042.datum180.prime⟩
noncomputable def split : SplitData 1155569 where
  t0 := Elkies28.K28Z042.datum180.translatedRoot
  t1 := Elkies28.K28Z042.datum181.translatedRoot
  t2 := Elkies28.K28Z042.datum182.translatedRoot
  exponent := Elkies28.K28Z042.datum180.exponent
  root0 := Elkies28.K28Z042.datum180.root
  root1 := Elkies28.K28Z042.datum181.root
  root2 := Elkies28.K28Z042.datum182.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148607)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89597, by decide⟩ ⟨89598, by decide⟩ ⟨89599, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148607) = [(89597, 2), (89598, 2), (89599, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum180 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum181 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum182 ∈ Elkies28.K28C447.rawData := by simp [Elkies28.K28C447.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum180 (mem447 Elkies28.K28Z042.datum180 hm0) ⟨89597, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum181 (mem447 Elkies28.K28Z042.datum181 hm1) ⟨89598, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum182 (mem447 Elkies28.K28Z042.datum182 hm2) ⟨89599, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148607

namespace Row148608
local instance : Fact (Nat.Prime 1155607) := ⟨Elkies28.K28Z042.datum185.prime⟩
noncomputable def split : SplitData 1155607 where
  t0 := Elkies28.K28Z042.datum185.translatedRoot
  t1 := Elkies28.K28Z042.datum186.translatedRoot
  t2 := Elkies28.K28Z042.datum187.translatedRoot
  exponent := Elkies28.K28Z042.datum185.exponent
  root0 := Elkies28.K28Z042.datum185.root
  root1 := Elkies28.K28Z042.datum186.root
  root2 := Elkies28.K28Z042.datum187.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148608)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89602, by decide⟩ ⟨89603, by decide⟩ ⟨89604, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148608) = [(89602, 2), (89603, 2), (89604, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum185 ∈ Elkies28.K28C448.rawData := by simp [Elkies28.K28C448.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum186 ∈ Elkies28.K28C448.rawData := by simp [Elkies28.K28C448.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum187 ∈ Elkies28.K28C448.rawData := by simp [Elkies28.K28C448.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum185 (mem448 Elkies28.K28Z042.datum185 hm0) ⟨89602, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum186 (mem448 Elkies28.K28Z042.datum186 hm1) ⟨89603, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum187 (mem448 Elkies28.K28Z042.datum187 hm2) ⟨89604, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148608

namespace Row148609
local instance : Fact (Nat.Prime 1155659) := ⟨Elkies28.K28Z042.datum193.prime⟩
noncomputable def split : SplitData 1155659 where
  t0 := Elkies28.K28Z042.datum193.translatedRoot
  t1 := Elkies28.K28Z042.datum194.translatedRoot
  t2 := Elkies28.K28Z042.datum195.translatedRoot
  exponent := Elkies28.K28Z042.datum193.exponent
  root0 := Elkies28.K28Z042.datum193.root
  root1 := Elkies28.K28Z042.datum194.root
  root2 := Elkies28.K28Z042.datum195.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148609)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89610, by decide⟩ ⟨89611, by decide⟩ ⟨89612, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148609) = [(89610, 2), (89611, 2), (89612, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum193 ∈ Elkies28.K28C448.rawData := by simp [Elkies28.K28C448.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum194 ∈ Elkies28.K28C448.rawData := by simp [Elkies28.K28C448.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum195 ∈ Elkies28.K28C448.rawData := by simp [Elkies28.K28C448.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum193 (mem448 Elkies28.K28Z042.datum193 hm0) ⟨89610, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum194 (mem448 Elkies28.K28Z042.datum194 hm1) ⟨89611, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum195 (mem448 Elkies28.K28Z042.datum195 hm2) ⟨89612, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148609

namespace Row148610
local instance : Fact (Nat.Prime 1155733) := ⟨Elkies28.K28Z042.datum198.prime⟩
noncomputable def split : SplitData 1155733 where
  t0 := Elkies28.K28Z042.datum198.translatedRoot
  t1 := Elkies28.K28Z042.datum199.translatedRoot
  t2 := Elkies28.K28Z042.datum200.translatedRoot
  exponent := Elkies28.K28Z042.datum198.exponent
  root0 := Elkies28.K28Z042.datum198.root
  root1 := Elkies28.K28Z042.datum199.root
  root2 := Elkies28.K28Z042.datum200.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148610)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89615, by decide⟩ ⟨89616, by decide⟩ ⟨89617, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148610) = [(89615, 2), (89616, 2), (89617, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum198 ∈ Elkies28.K28C448.rawData := by simp [Elkies28.K28C448.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum199 ∈ Elkies28.K28C448.rawData := by simp [Elkies28.K28C448.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum200 ∈ Elkies28.K28C448.rawData := by simp [Elkies28.K28C448.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum198 (mem448 Elkies28.K28Z042.datum198 hm0) ⟨89615, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum199 (mem448 Elkies28.K28Z042.datum199 hm1) ⟨89616, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum200 (mem448 Elkies28.K28Z042.datum200 hm2) ⟨89617, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148610

namespace Row148611
local instance : Fact (Nat.Prime 1155919) := ⟨Elkies28.K28Z042.datum206.prime⟩
noncomputable def split : SplitData 1155919 where
  t0 := Elkies28.K28Z042.datum206.translatedRoot
  t1 := Elkies28.K28Z042.datum207.translatedRoot
  t2 := Elkies28.K28Z042.datum208.translatedRoot
  exponent := Elkies28.K28Z042.datum206.exponent
  root0 := Elkies28.K28Z042.datum206.root
  root1 := Elkies28.K28Z042.datum207.root
  root2 := Elkies28.K28Z042.datum208.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148611)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89623, by decide⟩ ⟨89624, by decide⟩ ⟨89625, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148611) = [(89623, 2), (89624, 2), (89625, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum206 ∈ Elkies28.K28C448.rawData := by simp [Elkies28.K28C448.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum207 ∈ Elkies28.K28C448.rawData := by simp [Elkies28.K28C448.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum208 ∈ Elkies28.K28C448.rawData := by simp [Elkies28.K28C448.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum206 (mem448 Elkies28.K28Z042.datum206 hm0) ⟨89623, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum207 (mem448 Elkies28.K28Z042.datum207 hm1) ⟨89624, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum208 (mem448 Elkies28.K28Z042.datum208 hm2) ⟨89625, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148611

namespace Row148612
local instance : Fact (Nat.Prime 1155967) := ⟨Elkies28.K28Z042.datum212.prime⟩
noncomputable def split : SplitData 1155967 where
  t0 := Elkies28.K28Z042.datum212.translatedRoot
  t1 := Elkies28.K28Z042.datum213.translatedRoot
  t2 := Elkies28.K28Z042.datum214.translatedRoot
  exponent := Elkies28.K28Z042.datum212.exponent
  root0 := Elkies28.K28Z042.datum212.root
  root1 := Elkies28.K28Z042.datum213.root
  root2 := Elkies28.K28Z042.datum214.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148612)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89629, by decide⟩ ⟨89630, by decide⟩ ⟨89631, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148612) = [(89629, 2), (89630, 2), (89631, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum212 ∈ Elkies28.K28C448.rawData := by simp [Elkies28.K28C448.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum213 ∈ Elkies28.K28C448.rawData := by simp [Elkies28.K28C448.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum214 ∈ Elkies28.K28C448.rawData := by simp [Elkies28.K28C448.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum212 (mem448 Elkies28.K28Z042.datum212 hm0) ⟨89629, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum213 (mem448 Elkies28.K28Z042.datum213 hm1) ⟨89630, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum214 (mem448 Elkies28.K28Z042.datum214 hm2) ⟨89631, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148612

namespace Row148613
local instance : Fact (Nat.Prime 1156087) := ⟨Elkies28.K28Z042.datum223.prime⟩
noncomputable def split : SplitData 1156087 where
  t0 := Elkies28.K28Z042.datum223.translatedRoot
  t1 := Elkies28.K28Z042.datum224.translatedRoot
  t2 := Elkies28.K28Z042.datum225.translatedRoot
  exponent := Elkies28.K28Z042.datum223.exponent
  root0 := Elkies28.K28Z042.datum223.root
  root1 := Elkies28.K28Z042.datum224.root
  root2 := Elkies28.K28Z042.datum225.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148613)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89640, by decide⟩ ⟨89641, by decide⟩ ⟨89642, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148613) = [(89640, 2), (89641, 2), (89642, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum223 ∈ Elkies28.K28C448.rawData := by simp [Elkies28.K28C448.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum224 ∈ Elkies28.K28C448.rawData := by simp [Elkies28.K28C448.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum225 ∈ Elkies28.K28C448.rawData := by simp [Elkies28.K28C448.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum223 (mem448 Elkies28.K28Z042.datum223 hm0) ⟨89640, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum224 (mem448 Elkies28.K28Z042.datum224 hm1) ⟨89641, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum225 (mem448 Elkies28.K28Z042.datum225 hm2) ⟨89642, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148613

namespace Row148614
local instance : Fact (Nat.Prime 1156261) := ⟨Elkies28.K28Z042.datum232.prime⟩
noncomputable def split : SplitData 1156261 where
  t0 := Elkies28.K28Z042.datum232.translatedRoot
  t1 := Elkies28.K28Z042.datum233.translatedRoot
  t2 := Elkies28.K28Z042.datum234.translatedRoot
  exponent := Elkies28.K28Z042.datum232.exponent
  root0 := Elkies28.K28Z042.datum232.root
  root1 := Elkies28.K28Z042.datum233.root
  root2 := Elkies28.K28Z042.datum234.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148614)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89649, by decide⟩ ⟨89650, by decide⟩ ⟨89651, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148614) = [(89649, 2), (89650, 2), (89651, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum232 ∈ Elkies28.K28C448.rawData := by simp [Elkies28.K28C448.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum233 ∈ Elkies28.K28C448.rawData := by simp [Elkies28.K28C448.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum234 ∈ Elkies28.K28C448.rawData := by simp [Elkies28.K28C448.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum232 (mem448 Elkies28.K28Z042.datum232 hm0) ⟨89649, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum233 (mem448 Elkies28.K28Z042.datum233 hm1) ⟨89650, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum234 (mem448 Elkies28.K28Z042.datum234 hm2) ⟨89651, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148614

namespace Row148615
local instance : Fact (Nat.Prime 1156297) := ⟨Elkies28.K28Z042.datum237.prime⟩
noncomputable def split : SplitData 1156297 where
  t0 := Elkies28.K28Z042.datum237.translatedRoot
  t1 := Elkies28.K28Z042.datum238.translatedRoot
  t2 := Elkies28.K28Z042.datum239.translatedRoot
  exponent := Elkies28.K28Z042.datum237.exponent
  root0 := Elkies28.K28Z042.datum237.root
  root1 := Elkies28.K28Z042.datum238.root
  root2 := Elkies28.K28Z042.datum239.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148615)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89654, by decide⟩ ⟨89655, by decide⟩ ⟨89656, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148615) = [(89654, 2), (89655, 2), (89656, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum237 ∈ Elkies28.K28C448.rawData := by simp [Elkies28.K28C448.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum238 ∈ Elkies28.K28C448.rawData := by simp [Elkies28.K28C448.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum239 ∈ Elkies28.K28C448.rawData := by simp [Elkies28.K28C448.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum237 (mem448 Elkies28.K28Z042.datum237 hm0) ⟨89654, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum238 (mem448 Elkies28.K28Z042.datum238 hm1) ⟨89655, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum239 (mem448 Elkies28.K28Z042.datum239 hm2) ⟨89656, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148615

namespace Row148616
local instance : Fact (Nat.Prime 1156483) := ⟨Elkies28.K28Z042.datum249.prime⟩
noncomputable def split : SplitData 1156483 where
  t0 := Elkies28.K28Z042.datum249.translatedRoot
  t1 := Elkies28.K28Z042.datum250.translatedRoot
  t2 := Elkies28.K28Z042.datum251.translatedRoot
  exponent := Elkies28.K28Z042.datum249.exponent
  root0 := Elkies28.K28Z042.datum249.root
  root1 := Elkies28.K28Z042.datum250.root
  root2 := Elkies28.K28Z042.datum251.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148616)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89666, by decide⟩ ⟨89667, by decide⟩ ⟨89668, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148616) = [(89666, 2), (89667, 2), (89668, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum249 ∈ Elkies28.K28C448.rawData := by simp [Elkies28.K28C448.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum250 ∈ Elkies28.K28C448.rawData := by simp [Elkies28.K28C448.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum251 ∈ Elkies28.K28C448.rawData := by simp [Elkies28.K28C448.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum249 (mem448 Elkies28.K28Z042.datum249 hm0) ⟨89666, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum250 (mem448 Elkies28.K28Z042.datum250 hm1) ⟨89667, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum251 (mem448 Elkies28.K28Z042.datum251 hm2) ⟨89668, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148616

namespace Row148617
local instance : Fact (Nat.Prime 1156553) := ⟨Elkies28.K28Z042.datum255.prime⟩
noncomputable def split : SplitData 1156553 where
  t0 := Elkies28.K28Z042.datum255.translatedRoot
  t1 := Elkies28.K28Z042.datum256.translatedRoot
  t2 := Elkies28.K28Z042.datum257.translatedRoot
  exponent := Elkies28.K28Z042.datum255.exponent
  root0 := Elkies28.K28Z042.datum255.root
  root1 := Elkies28.K28Z042.datum256.root
  root2 := Elkies28.K28Z042.datum257.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148617)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89672, by decide⟩ ⟨89673, by decide⟩ ⟨89674, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148617) = [(89672, 2), (89673, 2), (89674, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum255 ∈ Elkies28.K28C448.rawData := by simp [Elkies28.K28C448.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum256 ∈ Elkies28.K28C448.rawData := by simp [Elkies28.K28C448.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum257 ∈ Elkies28.K28C448.rawData := by simp [Elkies28.K28C448.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum255 (mem448 Elkies28.K28Z042.datum255 hm0) ⟨89672, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum256 (mem448 Elkies28.K28Z042.datum256 hm1) ⟨89673, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum257 (mem448 Elkies28.K28Z042.datum257 hm2) ⟨89674, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148617

namespace Row148618
local instance : Fact (Nat.Prime 1156633) := ⟨Elkies28.K28Z042.datum262.prime⟩
noncomputable def split : SplitData 1156633 where
  t0 := Elkies28.K28Z042.datum262.translatedRoot
  t1 := Elkies28.K28Z042.datum263.translatedRoot
  t2 := Elkies28.K28Z042.datum264.translatedRoot
  exponent := Elkies28.K28Z042.datum262.exponent
  root0 := Elkies28.K28Z042.datum262.root
  root1 := Elkies28.K28Z042.datum263.root
  root2 := Elkies28.K28Z042.datum264.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148618)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89679, by decide⟩ ⟨89680, by decide⟩ ⟨89681, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148618) = [(89679, 2), (89680, 2), (89681, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum262 ∈ Elkies28.K28C448.rawData := by simp [Elkies28.K28C448.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum263 ∈ Elkies28.K28C448.rawData := by simp [Elkies28.K28C448.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum264 ∈ Elkies28.K28C448.rawData := by simp [Elkies28.K28C448.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum262 (mem448 Elkies28.K28Z042.datum262 hm0) ⟨89679, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum263 (mem448 Elkies28.K28Z042.datum263 hm1) ⟨89680, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum264 (mem448 Elkies28.K28Z042.datum264 hm2) ⟨89681, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148618

namespace Row148619
local instance : Fact (Nat.Prime 1156711) := ⟨Elkies28.K28Z042.datum266.prime⟩
noncomputable def split : SplitData 1156711 where
  t0 := Elkies28.K28Z042.datum266.translatedRoot
  t1 := Elkies28.K28Z042.datum267.translatedRoot
  t2 := Elkies28.K28Z042.datum268.translatedRoot
  exponent := Elkies28.K28Z042.datum266.exponent
  root0 := Elkies28.K28Z042.datum266.root
  root1 := Elkies28.K28Z042.datum267.root
  root2 := Elkies28.K28Z042.datum268.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148619)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89683, by decide⟩ ⟨89684, by decide⟩ ⟨89685, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148619) = [(89683, 2), (89684, 2), (89685, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum266 ∈ Elkies28.K28C448.rawData := by simp [Elkies28.K28C448.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum267 ∈ Elkies28.K28C448.rawData := by simp [Elkies28.K28C448.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum268 ∈ Elkies28.K28C448.rawData := by simp [Elkies28.K28C448.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum266 (mem448 Elkies28.K28Z042.datum266 hm0) ⟨89683, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum267 (mem448 Elkies28.K28Z042.datum267 hm1) ⟨89684, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum268 (mem448 Elkies28.K28Z042.datum268 hm2) ⟨89685, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148619

namespace Row148620
local instance : Fact (Nat.Prime 1156751) := ⟨Elkies28.K28Z042.datum271.prime⟩
noncomputable def split : SplitData 1156751 where
  t0 := Elkies28.K28Z042.datum271.translatedRoot
  t1 := Elkies28.K28Z042.datum272.translatedRoot
  t2 := Elkies28.K28Z042.datum273.translatedRoot
  exponent := Elkies28.K28Z042.datum271.exponent
  root0 := Elkies28.K28Z042.datum271.root
  root1 := Elkies28.K28Z042.datum272.root
  root2 := Elkies28.K28Z042.datum273.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148620)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89688, by decide⟩ ⟨89689, by decide⟩ ⟨89690, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148620) = [(89688, 2), (89689, 2), (89690, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum271 ∈ Elkies28.K28C448.rawData := by simp [Elkies28.K28C448.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum272 ∈ Elkies28.K28C448.rawData := by simp [Elkies28.K28C448.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum273 ∈ Elkies28.K28C448.rawData := by simp [Elkies28.K28C448.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum271 (mem448 Elkies28.K28Z042.datum271 hm0) ⟨89688, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum272 (mem448 Elkies28.K28Z042.datum272 hm1) ⟨89689, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum273 (mem448 Elkies28.K28Z042.datum273 hm2) ⟨89690, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148620

namespace Row148621
local instance : Fact (Nat.Prime 1156769) := ⟨Elkies28.K28Z042.datum274.prime⟩
noncomputable def split : SplitData 1156769 where
  t0 := Elkies28.K28Z042.datum274.translatedRoot
  t1 := Elkies28.K28Z042.datum275.translatedRoot
  t2 := Elkies28.K28Z042.datum276.translatedRoot
  exponent := Elkies28.K28Z042.datum274.exponent
  root0 := Elkies28.K28Z042.datum274.root
  root1 := Elkies28.K28Z042.datum275.root
  root2 := Elkies28.K28Z042.datum276.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148621)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89691, by decide⟩ ⟨89692, by decide⟩ ⟨89693, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148621) = [(89691, 2), (89692, 2), (89693, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum274 ∈ Elkies28.K28C448.rawData := by simp [Elkies28.K28C448.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum275 ∈ Elkies28.K28C448.rawData := by simp [Elkies28.K28C448.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum276 ∈ Elkies28.K28C448.rawData := by simp [Elkies28.K28C448.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum274 (mem448 Elkies28.K28Z042.datum274 hm0) ⟨89691, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum275 (mem448 Elkies28.K28Z042.datum275 hm1) ⟨89692, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum276 (mem448 Elkies28.K28Z042.datum276 hm2) ⟨89693, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148621

namespace Row148622
local instance : Fact (Nat.Prime 1157099) := ⟨Elkies28.K28Z042.datum292.prime⟩
noncomputable def split : SplitData 1157099 where
  t0 := Elkies28.K28Z042.datum292.translatedRoot
  t1 := Elkies28.K28Z042.datum293.translatedRoot
  t2 := Elkies28.K28Z042.datum294.translatedRoot
  exponent := Elkies28.K28Z042.datum292.exponent
  root0 := Elkies28.K28Z042.datum292.root
  root1 := Elkies28.K28Z042.datum293.root
  root2 := Elkies28.K28Z042.datum294.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148622)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89709, by decide⟩ ⟨89710, by decide⟩ ⟨89711, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148622) = [(89709, 2), (89710, 2), (89711, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum292 ∈ Elkies28.K28C448.rawData := by simp [Elkies28.K28C448.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum293 ∈ Elkies28.K28C448.rawData := by simp [Elkies28.K28C448.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum294 ∈ Elkies28.K28C448.rawData := by simp [Elkies28.K28C448.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum292 (mem448 Elkies28.K28Z042.datum292 hm0) ⟨89709, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum293 (mem448 Elkies28.K28Z042.datum293 hm1) ⟨89710, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum294 (mem448 Elkies28.K28Z042.datum294 hm2) ⟨89711, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148622

namespace Row148623
local instance : Fact (Nat.Prime 1157293) := ⟨Elkies28.K28Z042.datum304.prime⟩
noncomputable def split : SplitData 1157293 where
  t0 := Elkies28.K28Z042.datum304.translatedRoot
  t1 := Elkies28.K28Z042.datum305.translatedRoot
  t2 := Elkies28.K28Z042.datum306.translatedRoot
  exponent := Elkies28.K28Z042.datum304.exponent
  root0 := Elkies28.K28Z042.datum304.root
  root1 := Elkies28.K28Z042.datum305.root
  root2 := Elkies28.K28Z042.datum306.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148623)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89721, by decide⟩ ⟨89722, by decide⟩ ⟨89723, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148623) = [(89721, 2), (89722, 2), (89723, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum304 ∈ Elkies28.K28C448.rawData := by simp [Elkies28.K28C448.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum305 ∈ Elkies28.K28C448.rawData := by simp [Elkies28.K28C448.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum306 ∈ Elkies28.K28C448.rawData := by simp [Elkies28.K28C448.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum304 (mem448 Elkies28.K28Z042.datum304 hm0) ⟨89721, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum305 (mem448 Elkies28.K28Z042.datum305 hm1) ⟨89722, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum306 (mem448 Elkies28.K28Z042.datum306 hm2) ⟨89723, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148623

namespace Row148624
local instance : Fact (Nat.Prime 1157333) := ⟨Elkies28.K28Z042.datum308.prime⟩
noncomputable def split : SplitData 1157333 where
  t0 := Elkies28.K28Z042.datum308.translatedRoot
  t1 := Elkies28.K28Z042.datum309.translatedRoot
  t2 := Elkies28.K28Z042.datum310.translatedRoot
  exponent := Elkies28.K28Z042.datum308.exponent
  root0 := Elkies28.K28Z042.datum308.root
  root1 := Elkies28.K28Z042.datum309.root
  root2 := Elkies28.K28Z042.datum310.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148624)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89725, by decide⟩ ⟨89726, by decide⟩ ⟨89727, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148624) = [(89725, 2), (89726, 2), (89727, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum308 ∈ Elkies28.K28C448.rawData := by simp [Elkies28.K28C448.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum309 ∈ Elkies28.K28C448.rawData := by simp [Elkies28.K28C448.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum310 ∈ Elkies28.K28C448.rawData := by simp [Elkies28.K28C448.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum308 (mem448 Elkies28.K28Z042.datum308 hm0) ⟨89725, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum309 (mem448 Elkies28.K28Z042.datum309 hm1) ⟨89726, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum310 (mem448 Elkies28.K28Z042.datum310 hm2) ⟨89727, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148624

namespace Row148625
local instance : Fact (Nat.Prime 1157339) := ⟨Elkies28.K28Z042.datum311.prime⟩
noncomputable def split : SplitData 1157339 where
  t0 := Elkies28.K28Z042.datum311.translatedRoot
  t1 := Elkies28.K28Z042.datum312.translatedRoot
  t2 := Elkies28.K28Z042.datum313.translatedRoot
  exponent := Elkies28.K28Z042.datum311.exponent
  root0 := Elkies28.K28Z042.datum311.root
  root1 := Elkies28.K28Z042.datum312.root
  root2 := Elkies28.K28Z042.datum313.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148625)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89728, by decide⟩ ⟨89729, by decide⟩ ⟨89730, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148625) = [(89728, 2), (89729, 2), (89730, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum311 ∈ Elkies28.K28C448.rawData := by simp [Elkies28.K28C448.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum312 ∈ Elkies28.K28C448.rawData := by simp [Elkies28.K28C448.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum313 ∈ Elkies28.K28C448.rawData := by simp [Elkies28.K28C448.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum311 (mem448 Elkies28.K28Z042.datum311 hm0) ⟨89728, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum312 (mem448 Elkies28.K28Z042.datum312 hm1) ⟨89729, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum313 (mem448 Elkies28.K28Z042.datum313 hm2) ⟨89730, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148625

namespace Row148626
local instance : Fact (Nat.Prime 1157363) := ⟨Elkies28.K28Z042.datum315.prime⟩
noncomputable def split : SplitData 1157363 where
  t0 := Elkies28.K28Z042.datum315.translatedRoot
  t1 := Elkies28.K28Z042.datum316.translatedRoot
  t2 := Elkies28.K28Z042.datum317.translatedRoot
  exponent := Elkies28.K28Z042.datum315.exponent
  root0 := Elkies28.K28Z042.datum315.root
  root1 := Elkies28.K28Z042.datum316.root
  root2 := Elkies28.K28Z042.datum317.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148626)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89732, by decide⟩ ⟨89733, by decide⟩ ⟨89734, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148626) = [(89732, 2), (89733, 2), (89734, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum315 ∈ Elkies28.K28C448.rawData := by simp [Elkies28.K28C448.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum316 ∈ Elkies28.K28C448.rawData := by simp [Elkies28.K28C448.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum317 ∈ Elkies28.K28C448.rawData := by simp [Elkies28.K28C448.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum315 (mem448 Elkies28.K28Z042.datum315 hm0) ⟨89732, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum316 (mem448 Elkies28.K28Z042.datum316 hm1) ⟨89733, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum317 (mem448 Elkies28.K28Z042.datum317 hm2) ⟨89734, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148626

namespace Row148627
local instance : Fact (Nat.Prime 1157449) := ⟨Elkies28.K28Z042.datum319.prime⟩
noncomputable def split : SplitData 1157449 where
  t0 := Elkies28.K28Z042.datum319.translatedRoot
  t1 := Elkies28.K28Z042.datum320.translatedRoot
  t2 := Elkies28.K28Z042.datum321.translatedRoot
  exponent := Elkies28.K28Z042.datum319.exponent
  root0 := Elkies28.K28Z042.datum319.root
  root1 := Elkies28.K28Z042.datum320.root
  root2 := Elkies28.K28Z042.datum321.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148627)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89736, by decide⟩ ⟨89737, by decide⟩ ⟨89738, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148627) = [(89736, 2), (89737, 2), (89738, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum319 ∈ Elkies28.K28C448.rawData := by simp [Elkies28.K28C448.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum320 ∈ Elkies28.K28C448.rawData := by simp [Elkies28.K28C448.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum321 ∈ Elkies28.K28C448.rawData := by simp [Elkies28.K28C448.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum319 (mem448 Elkies28.K28Z042.datum319 hm0) ⟨89736, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum320 (mem448 Elkies28.K28Z042.datum320 hm1) ⟨89737, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum321 (mem448 Elkies28.K28Z042.datum321 hm2) ⟨89738, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148627

namespace Row148628
local instance : Fact (Nat.Prime 1157773) := ⟨Elkies28.K28Z042.datum333.prime⟩
noncomputable def split : SplitData 1157773 where
  t0 := Elkies28.K28Z042.datum333.translatedRoot
  t1 := Elkies28.K28Z042.datum334.translatedRoot
  t2 := Elkies28.K28Z042.datum335.translatedRoot
  exponent := Elkies28.K28Z042.datum333.exponent
  root0 := Elkies28.K28Z042.datum333.root
  root1 := Elkies28.K28Z042.datum334.root
  root2 := Elkies28.K28Z042.datum335.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148628)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89750, by decide⟩ ⟨89751, by decide⟩ ⟨89752, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148628) = [(89750, 2), (89751, 2), (89752, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum333 ∈ Elkies28.K28C448.rawData := by simp [Elkies28.K28C448.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum334 ∈ Elkies28.K28C448.rawData := by simp [Elkies28.K28C448.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum335 ∈ Elkies28.K28C448.rawData := by simp [Elkies28.K28C448.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum333 (mem448 Elkies28.K28Z042.datum333 hm0) ⟨89750, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum334 (mem448 Elkies28.K28Z042.datum334 hm1) ⟨89751, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum335 (mem448 Elkies28.K28Z042.datum335 hm2) ⟨89752, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148628

namespace Row148629
local instance : Fact (Nat.Prime 1157851) := ⟨Elkies28.K28Z042.datum340.prime⟩
noncomputable def split : SplitData 1157851 where
  t0 := Elkies28.K28Z042.datum340.translatedRoot
  t1 := Elkies28.K28Z042.datum341.translatedRoot
  t2 := Elkies28.K28Z042.datum342.translatedRoot
  exponent := Elkies28.K28Z042.datum340.exponent
  root0 := Elkies28.K28Z042.datum340.root
  root1 := Elkies28.K28Z042.datum341.root
  root2 := Elkies28.K28Z042.datum342.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148629)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89757, by decide⟩ ⟨89758, by decide⟩ ⟨89759, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148629) = [(89757, 2), (89758, 2), (89759, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum340 ∈ Elkies28.K28C448.rawData := by simp [Elkies28.K28C448.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum341 ∈ Elkies28.K28C448.rawData := by simp [Elkies28.K28C448.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum342 ∈ Elkies28.K28C448.rawData := by simp [Elkies28.K28C448.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum340 (mem448 Elkies28.K28Z042.datum340 hm0) ⟨89757, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum341 (mem448 Elkies28.K28Z042.datum341 hm1) ⟨89758, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum342 (mem448 Elkies28.K28Z042.datum342 hm2) ⟨89759, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148629

namespace Row148630
local instance : Fact (Nat.Prime 1157869) := ⟨Elkies28.K28Z042.datum343.prime⟩
noncomputable def split : SplitData 1157869 where
  t0 := Elkies28.K28Z042.datum343.translatedRoot
  t1 := Elkies28.K28Z042.datum344.translatedRoot
  t2 := Elkies28.K28Z042.datum345.translatedRoot
  exponent := Elkies28.K28Z042.datum343.exponent
  root0 := Elkies28.K28Z042.datum343.root
  root1 := Elkies28.K28Z042.datum344.root
  root2 := Elkies28.K28Z042.datum345.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148630)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89760, by decide⟩ ⟨89761, by decide⟩ ⟨89762, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148630) = [(89760, 2), (89761, 2), (89762, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum343 ∈ Elkies28.K28C448.rawData := by simp [Elkies28.K28C448.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum344 ∈ Elkies28.K28C448.rawData := by simp [Elkies28.K28C448.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum345 ∈ Elkies28.K28C448.rawData := by simp [Elkies28.K28C448.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum343 (mem448 Elkies28.K28Z042.datum343 hm0) ⟨89760, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum344 (mem448 Elkies28.K28Z042.datum344 hm1) ⟨89761, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum345 (mem448 Elkies28.K28Z042.datum345 hm2) ⟨89762, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148630

namespace Row148631
local instance : Fact (Nat.Prime 1157873) := ⟨Elkies28.K28Z042.datum346.prime⟩
noncomputable def split : SplitData 1157873 where
  t0 := Elkies28.K28Z042.datum346.translatedRoot
  t1 := Elkies28.K28Z042.datum347.translatedRoot
  t2 := Elkies28.K28Z042.datum348.translatedRoot
  exponent := Elkies28.K28Z042.datum346.exponent
  root0 := Elkies28.K28Z042.datum346.root
  root1 := Elkies28.K28Z042.datum347.root
  root2 := Elkies28.K28Z042.datum348.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148631)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89763, by decide⟩ ⟨89764, by decide⟩ ⟨89765, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148631) = [(89763, 2), (89764, 2), (89765, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum346 ∈ Elkies28.K28C448.rawData := by simp [Elkies28.K28C448.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum347 ∈ Elkies28.K28C448.rawData := by simp [Elkies28.K28C448.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum348 ∈ Elkies28.K28C448.rawData := by simp [Elkies28.K28C448.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum346 (mem448 Elkies28.K28Z042.datum346 hm0) ⟨89763, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum347 (mem448 Elkies28.K28Z042.datum347 hm1) ⟨89764, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum348 (mem448 Elkies28.K28Z042.datum348 hm2) ⟨89765, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148631

namespace Row148632
local instance : Fact (Nat.Prime 1158121) := ⟨Elkies28.K28Z042.datum357.prime⟩
noncomputable def split : SplitData 1158121 where
  t0 := Elkies28.K28Z042.datum357.translatedRoot
  t1 := Elkies28.K28Z042.datum358.translatedRoot
  t2 := Elkies28.K28Z042.datum359.translatedRoot
  exponent := Elkies28.K28Z042.datum357.exponent
  root0 := Elkies28.K28Z042.datum357.root
  root1 := Elkies28.K28Z042.datum358.root
  root2 := Elkies28.K28Z042.datum359.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148632)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89774, by decide⟩ ⟨89775, by decide⟩ ⟨89776, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148632) = [(89774, 2), (89775, 2), (89776, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum357 ∈ Elkies28.K28C448.rawData := by simp [Elkies28.K28C448.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum358 ∈ Elkies28.K28C448.rawData := by simp [Elkies28.K28C448.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum359 ∈ Elkies28.K28C448.rawData := by simp [Elkies28.K28C448.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum357 (mem448 Elkies28.K28Z042.datum357 hm0) ⟨89774, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum358 (mem448 Elkies28.K28Z042.datum358 hm1) ⟨89775, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum359 (mem448 Elkies28.K28Z042.datum359 hm2) ⟨89776, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148632

namespace Row148633
local instance : Fact (Nat.Prime 1158139) := ⟨Elkies28.K28Z042.datum361.prime⟩
noncomputable def split : SplitData 1158139 where
  t0 := Elkies28.K28Z042.datum361.translatedRoot
  t1 := Elkies28.K28Z042.datum362.translatedRoot
  t2 := Elkies28.K28Z042.datum363.translatedRoot
  exponent := Elkies28.K28Z042.datum361.exponent
  root0 := Elkies28.K28Z042.datum361.root
  root1 := Elkies28.K28Z042.datum362.root
  root2 := Elkies28.K28Z042.datum363.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148633)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89778, by decide⟩ ⟨89779, by decide⟩ ⟨89780, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148633) = [(89778, 2), (89779, 2), (89780, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum361 ∈ Elkies28.K28C448.rawData := by simp [Elkies28.K28C448.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum362 ∈ Elkies28.K28C448.rawData := by simp [Elkies28.K28C448.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum363 ∈ Elkies28.K28C448.rawData := by simp [Elkies28.K28C448.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum361 (mem448 Elkies28.K28Z042.datum361 hm0) ⟨89778, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum362 (mem448 Elkies28.K28Z042.datum362 hm1) ⟨89779, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum363 (mem448 Elkies28.K28Z042.datum363 hm2) ⟨89780, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148633

namespace Row148634
local instance : Fact (Nat.Prime 1158217) := ⟨Elkies28.K28Z042.datum367.prime⟩
noncomputable def split : SplitData 1158217 where
  t0 := Elkies28.K28Z042.datum367.translatedRoot
  t1 := Elkies28.K28Z042.datum368.translatedRoot
  t2 := Elkies28.K28Z042.datum369.translatedRoot
  exponent := Elkies28.K28Z042.datum367.exponent
  root0 := Elkies28.K28Z042.datum367.root
  root1 := Elkies28.K28Z042.datum368.root
  root2 := Elkies28.K28Z042.datum369.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148634)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89784, by decide⟩ ⟨89785, by decide⟩ ⟨89786, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148634) = [(89784, 2), (89785, 2), (89786, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum367 ∈ Elkies28.K28C448.rawData := by simp [Elkies28.K28C448.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum368 ∈ Elkies28.K28C448.rawData := by simp [Elkies28.K28C448.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum369 ∈ Elkies28.K28C448.rawData := by simp [Elkies28.K28C448.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum367 (mem448 Elkies28.K28Z042.datum367 hm0) ⟨89784, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum368 (mem448 Elkies28.K28Z042.datum368 hm1) ⟨89785, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum369 (mem448 Elkies28.K28Z042.datum369 hm2) ⟨89786, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148634

namespace Row148635
local instance : Fact (Nat.Prime 1158341) := ⟨Elkies28.K28Z042.datum376.prime⟩
noncomputable def split : SplitData 1158341 where
  t0 := Elkies28.K28Z042.datum376.translatedRoot
  t1 := Elkies28.K28Z042.datum377.translatedRoot
  t2 := Elkies28.K28Z042.datum378.translatedRoot
  exponent := Elkies28.K28Z042.datum376.exponent
  root0 := Elkies28.K28Z042.datum376.root
  root1 := Elkies28.K28Z042.datum377.root
  root2 := Elkies28.K28Z042.datum378.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148635)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89793, by decide⟩ ⟨89794, by decide⟩ ⟨89795, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148635) = [(89793, 2), (89794, 2), (89795, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum376 ∈ Elkies28.K28C448.rawData := by simp [Elkies28.K28C448.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum377 ∈ Elkies28.K28C448.rawData := by simp [Elkies28.K28C448.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum378 ∈ Elkies28.K28C448.rawData := by simp [Elkies28.K28C448.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum376 (mem448 Elkies28.K28Z042.datum376 hm0) ⟨89793, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum377 (mem448 Elkies28.K28Z042.datum377 hm1) ⟨89794, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum378 (mem448 Elkies28.K28Z042.datum378 hm2) ⟨89795, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148635

namespace Row148636
local instance : Fact (Nat.Prime 1158361) := ⟨Elkies28.K28Z042.datum379.prime⟩
noncomputable def split : SplitData 1158361 where
  t0 := Elkies28.K28Z042.datum379.translatedRoot
  t1 := Elkies28.K28Z042.datum380.translatedRoot
  t2 := Elkies28.K28Z042.datum381.translatedRoot
  exponent := Elkies28.K28Z042.datum379.exponent
  root0 := Elkies28.K28Z042.datum379.root
  root1 := Elkies28.K28Z042.datum380.root
  root2 := Elkies28.K28Z042.datum381.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148636)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89796, by decide⟩ ⟨89797, by decide⟩ ⟨89798, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148636) = [(89796, 2), (89797, 2), (89798, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum379 ∈ Elkies28.K28C448.rawData := by simp [Elkies28.K28C448.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum380 ∈ Elkies28.K28C448.rawData := by simp [Elkies28.K28C448.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum381 ∈ Elkies28.K28C448.rawData := by simp [Elkies28.K28C448.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum379 (mem448 Elkies28.K28Z042.datum379 hm0) ⟨89796, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum380 (mem448 Elkies28.K28Z042.datum380 hm1) ⟨89797, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum381 (mem448 Elkies28.K28Z042.datum381 hm2) ⟨89798, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148636

namespace Row148637
local instance : Fact (Nat.Prime 1158401) := ⟨Elkies28.K28Z042.datum383.prime⟩
noncomputable def split : SplitData 1158401 where
  t0 := Elkies28.K28Z042.datum383.translatedRoot
  t1 := Elkies28.K28Z042.datum384.translatedRoot
  t2 := Elkies28.K28Z042.datum385.translatedRoot
  exponent := Elkies28.K28Z042.datum383.exponent
  root0 := Elkies28.K28Z042.datum383.root
  root1 := Elkies28.K28Z042.datum384.root
  root2 := Elkies28.K28Z042.datum385.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148637)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89800, by decide⟩ ⟨89801, by decide⟩ ⟨89802, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148637) = [(89800, 2), (89801, 2), (89802, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum383 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum384 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum385 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum383 (mem449 Elkies28.K28Z042.datum383 hm0) ⟨89800, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum384 (mem449 Elkies28.K28Z042.datum384 hm1) ⟨89801, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum385 (mem449 Elkies28.K28Z042.datum385 hm2) ⟨89802, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148637

namespace Row148638
local instance : Fact (Nat.Prime 1158481) := ⟨Elkies28.K28Z042.datum391.prime⟩
noncomputable def split : SplitData 1158481 where
  t0 := Elkies28.K28Z042.datum391.translatedRoot
  t1 := Elkies28.K28Z042.datum392.translatedRoot
  t2 := Elkies28.K28Z042.datum393.translatedRoot
  exponent := Elkies28.K28Z042.datum391.exponent
  root0 := Elkies28.K28Z042.datum391.root
  root1 := Elkies28.K28Z042.datum392.root
  root2 := Elkies28.K28Z042.datum393.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148638)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89808, by decide⟩ ⟨89809, by decide⟩ ⟨89810, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148638) = [(89808, 2), (89809, 2), (89810, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum391 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum392 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum393 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum391 (mem449 Elkies28.K28Z042.datum391 hm0) ⟨89808, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum392 (mem449 Elkies28.K28Z042.datum392 hm1) ⟨89809, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum393 (mem449 Elkies28.K28Z042.datum393 hm2) ⟨89810, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148638

namespace Row148639
local instance : Fact (Nat.Prime 1158569) := ⟨Elkies28.K28Z042.datum400.prime⟩
noncomputable def split : SplitData 1158569 where
  t0 := Elkies28.K28Z042.datum400.translatedRoot
  t1 := Elkies28.K28Z042.datum401.translatedRoot
  t2 := Elkies28.K28Z042.datum402.translatedRoot
  exponent := Elkies28.K28Z042.datum400.exponent
  root0 := Elkies28.K28Z042.datum400.root
  root1 := Elkies28.K28Z042.datum401.root
  root2 := Elkies28.K28Z042.datum402.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148639)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89817, by decide⟩ ⟨89818, by decide⟩ ⟨89819, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148639) = [(89817, 2), (89818, 2), (89819, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum400 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum401 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum402 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum400 (mem449 Elkies28.K28Z042.datum400 hm0) ⟨89817, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum401 (mem449 Elkies28.K28Z042.datum401 hm1) ⟨89818, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum402 (mem449 Elkies28.K28Z042.datum402 hm2) ⟨89819, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148639

namespace Row148640
local instance : Fact (Nat.Prime 1158617) := ⟨Elkies28.K28Z042.datum405.prime⟩
noncomputable def split : SplitData 1158617 where
  t0 := Elkies28.K28Z042.datum405.translatedRoot
  t1 := Elkies28.K28Z042.datum406.translatedRoot
  t2 := Elkies28.K28Z042.datum407.translatedRoot
  exponent := Elkies28.K28Z042.datum405.exponent
  root0 := Elkies28.K28Z042.datum405.root
  root1 := Elkies28.K28Z042.datum406.root
  root2 := Elkies28.K28Z042.datum407.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148640)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89822, by decide⟩ ⟨89823, by decide⟩ ⟨89824, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148640) = [(89822, 2), (89823, 2), (89824, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum405 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum406 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum407 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum405 (mem449 Elkies28.K28Z042.datum405 hm0) ⟨89822, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum406 (mem449 Elkies28.K28Z042.datum406 hm1) ⟨89823, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum407 (mem449 Elkies28.K28Z042.datum407 hm2) ⟨89824, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148640

namespace Row148641
local instance : Fact (Nat.Prime 1158713) := ⟨Elkies28.K28Z042.datum411.prime⟩
noncomputable def split : SplitData 1158713 where
  t0 := Elkies28.K28Z042.datum411.translatedRoot
  t1 := Elkies28.K28Z042.datum412.translatedRoot
  t2 := Elkies28.K28Z042.datum413.translatedRoot
  exponent := Elkies28.K28Z042.datum411.exponent
  root0 := Elkies28.K28Z042.datum411.root
  root1 := Elkies28.K28Z042.datum412.root
  root2 := Elkies28.K28Z042.datum413.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148641)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89828, by decide⟩ ⟨89829, by decide⟩ ⟨89830, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148641) = [(89828, 2), (89829, 2), (89830, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum411 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum412 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum413 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum411 (mem449 Elkies28.K28Z042.datum411 hm0) ⟨89828, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum412 (mem449 Elkies28.K28Z042.datum412 hm1) ⟨89829, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum413 (mem449 Elkies28.K28Z042.datum413 hm2) ⟨89830, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148641

namespace Row148642
local instance : Fact (Nat.Prime 1158761) := ⟨Elkies28.K28Z042.datum416.prime⟩
noncomputable def split : SplitData 1158761 where
  t0 := Elkies28.K28Z042.datum416.translatedRoot
  t1 := Elkies28.K28Z042.datum417.translatedRoot
  t2 := Elkies28.K28Z042.datum418.translatedRoot
  exponent := Elkies28.K28Z042.datum416.exponent
  root0 := Elkies28.K28Z042.datum416.root
  root1 := Elkies28.K28Z042.datum417.root
  root2 := Elkies28.K28Z042.datum418.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148642)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89833, by decide⟩ ⟨89834, by decide⟩ ⟨89835, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148642) = [(89833, 2), (89834, 2), (89835, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum416 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum417 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum418 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum416 (mem449 Elkies28.K28Z042.datum416 hm0) ⟨89833, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum417 (mem449 Elkies28.K28Z042.datum417 hm1) ⟨89834, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum418 (mem449 Elkies28.K28Z042.datum418 hm2) ⟨89835, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148642

namespace Row148643
local instance : Fact (Nat.Prime 1158827) := ⟨Elkies28.K28Z042.datum422.prime⟩
noncomputable def split : SplitData 1158827 where
  t0 := Elkies28.K28Z042.datum422.translatedRoot
  t1 := Elkies28.K28Z042.datum423.translatedRoot
  t2 := Elkies28.K28Z042.datum424.translatedRoot
  exponent := Elkies28.K28Z042.datum422.exponent
  root0 := Elkies28.K28Z042.datum422.root
  root1 := Elkies28.K28Z042.datum423.root
  root2 := Elkies28.K28Z042.datum424.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148643)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89839, by decide⟩ ⟨89840, by decide⟩ ⟨89841, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148643) = [(89839, 2), (89840, 2), (89841, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum422 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum423 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum424 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum422 (mem449 Elkies28.K28Z042.datum422 hm0) ⟨89839, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum423 (mem449 Elkies28.K28Z042.datum423 hm1) ⟨89840, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum424 (mem449 Elkies28.K28Z042.datum424 hm2) ⟨89841, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148643

namespace Row148644
local instance : Fact (Nat.Prime 1158847) := ⟨Elkies28.K28Z042.datum426.prime⟩
noncomputable def split : SplitData 1158847 where
  t0 := Elkies28.K28Z042.datum426.translatedRoot
  t1 := Elkies28.K28Z042.datum427.translatedRoot
  t2 := Elkies28.K28Z042.datum428.translatedRoot
  exponent := Elkies28.K28Z042.datum426.exponent
  root0 := Elkies28.K28Z042.datum426.root
  root1 := Elkies28.K28Z042.datum427.root
  root2 := Elkies28.K28Z042.datum428.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148644)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89843, by decide⟩ ⟨89844, by decide⟩ ⟨89845, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148644) = [(89843, 2), (89844, 2), (89845, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum426 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum427 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum428 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum426 (mem449 Elkies28.K28Z042.datum426 hm0) ⟨89843, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum427 (mem449 Elkies28.K28Z042.datum427 hm1) ⟨89844, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum428 (mem449 Elkies28.K28Z042.datum428 hm2) ⟨89845, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148644

namespace Row148645
local instance : Fact (Nat.Prime 1158881) := ⟨Elkies28.K28Z042.datum430.prime⟩
noncomputable def split : SplitData 1158881 where
  t0 := Elkies28.K28Z042.datum430.translatedRoot
  t1 := Elkies28.K28Z042.datum431.translatedRoot
  t2 := Elkies28.K28Z042.datum432.translatedRoot
  exponent := Elkies28.K28Z042.datum430.exponent
  root0 := Elkies28.K28Z042.datum430.root
  root1 := Elkies28.K28Z042.datum431.root
  root2 := Elkies28.K28Z042.datum432.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148645)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89847, by decide⟩ ⟨89848, by decide⟩ ⟨89849, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148645) = [(89847, 2), (89848, 2), (89849, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum430 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum431 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum432 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum430 (mem449 Elkies28.K28Z042.datum430 hm0) ⟨89847, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum431 (mem449 Elkies28.K28Z042.datum431 hm1) ⟨89848, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum432 (mem449 Elkies28.K28Z042.datum432 hm2) ⟨89849, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148645

namespace Row148646
local instance : Fact (Nat.Prime 1158887) := ⟨Elkies28.K28Z042.datum433.prime⟩
noncomputable def split : SplitData 1158887 where
  t0 := Elkies28.K28Z042.datum433.translatedRoot
  t1 := Elkies28.K28Z042.datum434.translatedRoot
  t2 := Elkies28.K28Z042.datum435.translatedRoot
  exponent := Elkies28.K28Z042.datum433.exponent
  root0 := Elkies28.K28Z042.datum433.root
  root1 := Elkies28.K28Z042.datum434.root
  root2 := Elkies28.K28Z042.datum435.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148646)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89850, by decide⟩ ⟨89851, by decide⟩ ⟨89852, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148646) = [(89850, 2), (89851, 2), (89852, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum433 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum434 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum435 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum433 (mem449 Elkies28.K28Z042.datum433 hm0) ⟨89850, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum434 (mem449 Elkies28.K28Z042.datum434 hm1) ⟨89851, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum435 (mem449 Elkies28.K28Z042.datum435 hm2) ⟨89852, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148646

namespace Row148647
local instance : Fact (Nat.Prime 1158961) := ⟨Elkies28.K28Z042.datum438.prime⟩
noncomputable def split : SplitData 1158961 where
  t0 := Elkies28.K28Z042.datum438.translatedRoot
  t1 := Elkies28.K28Z042.datum439.translatedRoot
  t2 := Elkies28.K28Z042.datum440.translatedRoot
  exponent := Elkies28.K28Z042.datum438.exponent
  root0 := Elkies28.K28Z042.datum438.root
  root1 := Elkies28.K28Z042.datum439.root
  root2 := Elkies28.K28Z042.datum440.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148647)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89855, by decide⟩ ⟨89856, by decide⟩ ⟨89857, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148647) = [(89855, 2), (89856, 2), (89857, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum438 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum439 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum440 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum438 (mem449 Elkies28.K28Z042.datum438 hm0) ⟨89855, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum439 (mem449 Elkies28.K28Z042.datum439 hm1) ⟨89856, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum440 (mem449 Elkies28.K28Z042.datum440 hm2) ⟨89857, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148647

def part000 : List (Fin 149155) := [rowFin 148548, rowFin 148549, rowFin 148550, rowFin 148551, rowFin 148552, rowFin 148553, rowFin 148554, rowFin 148555, rowFin 148556, rowFin 148557]

def part001 : List (Fin 149155) := [rowFin 148558, rowFin 148559, rowFin 148560, rowFin 148561, rowFin 148562, rowFin 148563, rowFin 148564, rowFin 148565, rowFin 148566, rowFin 148567]

def part002 : List (Fin 149155) := [rowFin 148568, rowFin 148569, rowFin 148570, rowFin 148571, rowFin 148572, rowFin 148573, rowFin 148574, rowFin 148575, rowFin 148576, rowFin 148577]

def part003 : List (Fin 149155) := [rowFin 148578, rowFin 148579, rowFin 148580, rowFin 148581, rowFin 148582, rowFin 148583, rowFin 148584, rowFin 148585, rowFin 148586, rowFin 148587]

def part004 : List (Fin 149155) := [rowFin 148588, rowFin 148589, rowFin 148590, rowFin 148591, rowFin 148592, rowFin 148593, rowFin 148594, rowFin 148595, rowFin 148596, rowFin 148597]

def part005 : List (Fin 149155) := [rowFin 148598, rowFin 148599, rowFin 148600, rowFin 148601, rowFin 148602, rowFin 148603, rowFin 148604, rowFin 148605, rowFin 148606, rowFin 148607]

def part006 : List (Fin 149155) := [rowFin 148608, rowFin 148609, rowFin 148610, rowFin 148611, rowFin 148612, rowFin 148613, rowFin 148614, rowFin 148615, rowFin 148616, rowFin 148617]

def part007 : List (Fin 149155) := [rowFin 148618, rowFin 148619, rowFin 148620, rowFin 148621, rowFin 148622, rowFin 148623, rowFin 148624, rowFin 148625, rowFin 148626, rowFin 148627]

def part008 : List (Fin 149155) := [rowFin 148628, rowFin 148629, rowFin 148630, rowFin 148631, rowFin 148632, rowFin 148633, rowFin 148634, rowFin 148635, rowFin 148636, rowFin 148637]

def part009 : List (Fin 149155) := [rowFin 148638, rowFin 148639, rowFin 148640, rowFin 148641, rowFin 148642, rowFin 148643, rowFin 148644, rowFin 148645, rowFin 148646, rowFin 148647]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148548.done (And.intro Row148549.done (And.intro Row148550.done (And.intro Row148551.done (And.intro Row148552.done (And.intro Row148553.done (And.intro Row148554.done (And.intro Row148555.done (And.intro Row148556.done (Row148557.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148558.done (And.intro Row148559.done (And.intro Row148560.done (And.intro Row148561.done (And.intro Row148562.done (And.intro Row148563.done (And.intro Row148564.done (And.intro Row148565.done (And.intro Row148566.done (Row148567.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148568.done (And.intro Row148569.done (And.intro Row148570.done (And.intro Row148571.done (And.intro Row148572.done (And.intro Row148573.done (And.intro Row148574.done (And.intro Row148575.done (And.intro Row148576.done (Row148577.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148578.done (And.intro Row148579.done (And.intro Row148580.done (And.intro Row148581.done (And.intro Row148582.done (And.intro Row148583.done (And.intro Row148584.done (And.intro Row148585.done (And.intro Row148586.done (Row148587.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148588.done (And.intro Row148589.done (And.intro Row148590.done (And.intro Row148591.done (And.intro Row148592.done (And.intro Row148593.done (And.intro Row148594.done (And.intro Row148595.done (And.intro Row148596.done (Row148597.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148598.done (And.intro Row148599.done (And.intro Row148600.done (And.intro Row148601.done (And.intro Row148602.done (And.intro Row148603.done (And.intro Row148604.done (And.intro Row148605.done (And.intro Row148606.done (Row148607.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148608.done (And.intro Row148609.done (And.intro Row148610.done (And.intro Row148611.done (And.intro Row148612.done (And.intro Row148613.done (And.intro Row148614.done (And.intro Row148615.done (And.intro Row148616.done (Row148617.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148618.done (And.intro Row148619.done (And.intro Row148620.done (And.intro Row148621.done (And.intro Row148622.done (And.intro Row148623.done (And.intro Row148624.done (And.intro Row148625.done (And.intro Row148626.done (Row148627.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148628.done (And.intro Row148629.done (And.intro Row148630.done (And.intro Row148631.done (And.intro Row148632.done (And.intro Row148633.done (And.intro Row148634.done (And.intro Row148635.done (And.intro Row148636.done (Row148637.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148638.done (And.intro Row148639.done (And.intro Row148640.done (And.intro Row148641.done (And.intro Row148642.done (And.intro Row148643.done (And.intro Row148644.done (And.intro Row148645.done (And.intro Row148646.done (Row148647.done)))))))))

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
end Elkies28.ScalarShards.G150
