import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Z032
import roots.K28Z033

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G135
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem401 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C401.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N006.rawData,
    Elkies28.K28T00N050.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))

private lemma mem402 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C402.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N006.rawData,
    Elkies28.K28T00N050.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))

private lemma mem403 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C403.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N006.rawData,
    Elkies28.K28T00N050.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))

private lemma mem404 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C404.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N006.rawData,
    Elkies28.K28T00N050.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))

namespace Row147048
local instance : Fact (Nat.Prime 1024577) := ⟨Elkies28.K28Z032.datum799.prime⟩
noncomputable def split : SplitData 1024577 where
  t0 := Elkies28.K28Z032.datum799.translatedRoot
  t1 := Elkies28.K28Z032.datum800.translatedRoot
  t2 := Elkies28.K28Z032.datum801.translatedRoot
  exponent := Elkies28.K28Z032.datum799.exponent
  root0 := Elkies28.K28Z032.datum799.root
  root1 := Elkies28.K28Z032.datum800.root
  root2 := Elkies28.K28Z032.datum801.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147048)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80216, by decide⟩ ⟨80217, by decide⟩ ⟨80218, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147048) = [(80216, 2), (80217, 2), (80218, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum799 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum800 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum801 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum799 (mem401 Elkies28.K28Z032.datum799 hm0) ⟨80216, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum800 (mem401 Elkies28.K28Z032.datum800 hm1) ⟨80217, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum801 (mem401 Elkies28.K28Z032.datum801 hm2) ⟨80218, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147048

namespace Row147049
local instance : Fact (Nat.Prime 1024589) := ⟨Elkies28.K28Z032.datum803.prime⟩
noncomputable def split : SplitData 1024589 where
  t0 := Elkies28.K28Z032.datum803.translatedRoot
  t1 := Elkies28.K28Z032.datum804.translatedRoot
  t2 := Elkies28.K28Z032.datum805.translatedRoot
  exponent := Elkies28.K28Z032.datum803.exponent
  root0 := Elkies28.K28Z032.datum803.root
  root1 := Elkies28.K28Z032.datum804.root
  root2 := Elkies28.K28Z032.datum805.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147049)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80220, by decide⟩ ⟨80221, by decide⟩ ⟨80222, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147049) = [(80220, 2), (80221, 2), (80222, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum803 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum804 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum805 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum803 (mem401 Elkies28.K28Z032.datum803 hm0) ⟨80220, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum804 (mem401 Elkies28.K28Z032.datum804 hm1) ⟨80221, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum805 (mem401 Elkies28.K28Z032.datum805 hm2) ⟨80222, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147049

namespace Row147050
local instance : Fact (Nat.Prime 1024697) := ⟨Elkies28.K28Z032.datum809.prime⟩
noncomputable def split : SplitData 1024697 where
  t0 := Elkies28.K28Z032.datum809.translatedRoot
  t1 := Elkies28.K28Z032.datum810.translatedRoot
  t2 := Elkies28.K28Z032.datum811.translatedRoot
  exponent := Elkies28.K28Z032.datum809.exponent
  root0 := Elkies28.K28Z032.datum809.root
  root1 := Elkies28.K28Z032.datum810.root
  root2 := Elkies28.K28Z032.datum811.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147050)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80226, by decide⟩ ⟨80227, by decide⟩ ⟨80228, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147050) = [(80226, 2), (80227, 2), (80228, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum809 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum810 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum811 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum809 (mem401 Elkies28.K28Z032.datum809 hm0) ⟨80226, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum810 (mem401 Elkies28.K28Z032.datum810 hm1) ⟨80227, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum811 (mem401 Elkies28.K28Z032.datum811 hm2) ⟨80228, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147050

namespace Row147051
local instance : Fact (Nat.Prime 1024951) := ⟨Elkies28.K28Z032.datum827.prime⟩
noncomputable def split : SplitData 1024951 where
  t0 := Elkies28.K28Z032.datum827.translatedRoot
  t1 := Elkies28.K28Z032.datum828.translatedRoot
  t2 := Elkies28.K28Z032.datum829.translatedRoot
  exponent := Elkies28.K28Z032.datum827.exponent
  root0 := Elkies28.K28Z032.datum827.root
  root1 := Elkies28.K28Z032.datum828.root
  root2 := Elkies28.K28Z032.datum829.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147051)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80244, by decide⟩ ⟨80245, by decide⟩ ⟨80246, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147051) = [(80244, 2), (80245, 2), (80246, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum827 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum828 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum829 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum827 (mem401 Elkies28.K28Z032.datum827 hm0) ⟨80244, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum828 (mem401 Elkies28.K28Z032.datum828 hm1) ⟨80245, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum829 (mem401 Elkies28.K28Z032.datum829 hm2) ⟨80246, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147051

namespace Row147052
local instance : Fact (Nat.Prime 1025009) := ⟨Elkies28.K28Z032.datum832.prime⟩
noncomputable def split : SplitData 1025009 where
  t0 := Elkies28.K28Z032.datum832.translatedRoot
  t1 := Elkies28.K28Z032.datum833.translatedRoot
  t2 := Elkies28.K28Z032.datum834.translatedRoot
  exponent := Elkies28.K28Z032.datum832.exponent
  root0 := Elkies28.K28Z032.datum832.root
  root1 := Elkies28.K28Z032.datum833.root
  root2 := Elkies28.K28Z032.datum834.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147052)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80249, by decide⟩ ⟨80250, by decide⟩ ⟨80251, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147052) = [(80249, 2), (80250, 2), (80251, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum832 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum833 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum834 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum832 (mem401 Elkies28.K28Z032.datum832 hm0) ⟨80249, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum833 (mem401 Elkies28.K28Z032.datum833 hm1) ⟨80250, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum834 (mem401 Elkies28.K28Z032.datum834 hm2) ⟨80251, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147052

namespace Row147053
local instance : Fact (Nat.Prime 1025113) := ⟨Elkies28.K28Z032.datum839.prime⟩
noncomputable def split : SplitData 1025113 where
  t0 := Elkies28.K28Z032.datum839.translatedRoot
  t1 := Elkies28.K28Z032.datum840.translatedRoot
  t2 := Elkies28.K28Z032.datum841.translatedRoot
  exponent := Elkies28.K28Z032.datum839.exponent
  root0 := Elkies28.K28Z032.datum839.root
  root1 := Elkies28.K28Z032.datum840.root
  root2 := Elkies28.K28Z032.datum841.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147053)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80256, by decide⟩ ⟨80257, by decide⟩ ⟨80258, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147053) = [(80256, 2), (80257, 2), (80258, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum839 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum840 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum841 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum839 (mem401 Elkies28.K28Z032.datum839 hm0) ⟨80256, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum840 (mem401 Elkies28.K28Z032.datum840 hm1) ⟨80257, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum841 (mem401 Elkies28.K28Z032.datum841 hm2) ⟨80258, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147053

namespace Row147054
local instance : Fact (Nat.Prime 1025203) := ⟨Elkies28.K28Z032.datum847.prime⟩
noncomputable def split : SplitData 1025203 where
  t0 := Elkies28.K28Z032.datum847.translatedRoot
  t1 := Elkies28.K28Z032.datum848.translatedRoot
  t2 := Elkies28.K28Z032.datum849.translatedRoot
  exponent := Elkies28.K28Z032.datum847.exponent
  root0 := Elkies28.K28Z032.datum847.root
  root1 := Elkies28.K28Z032.datum848.root
  root2 := Elkies28.K28Z032.datum849.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147054)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80264, by decide⟩ ⟨80265, by decide⟩ ⟨80266, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147054) = [(80264, 2), (80265, 2), (80266, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum847 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum848 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum849 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum847 (mem401 Elkies28.K28Z032.datum847 hm0) ⟨80264, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum848 (mem401 Elkies28.K28Z032.datum848 hm1) ⟨80265, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum849 (mem401 Elkies28.K28Z032.datum849 hm2) ⟨80266, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147054

namespace Row147055
local instance : Fact (Nat.Prime 1025239) := ⟨Elkies28.K28Z032.datum851.prime⟩
noncomputable def split : SplitData 1025239 where
  t0 := Elkies28.K28Z032.datum851.translatedRoot
  t1 := Elkies28.K28Z032.datum852.translatedRoot
  t2 := Elkies28.K28Z032.datum853.translatedRoot
  exponent := Elkies28.K28Z032.datum851.exponent
  root0 := Elkies28.K28Z032.datum851.root
  root1 := Elkies28.K28Z032.datum852.root
  root2 := Elkies28.K28Z032.datum853.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147055)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80268, by decide⟩ ⟨80269, by decide⟩ ⟨80270, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147055) = [(80268, 2), (80269, 2), (80270, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum851 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum852 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum853 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum851 (mem401 Elkies28.K28Z032.datum851 hm0) ⟨80268, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum852 (mem401 Elkies28.K28Z032.datum852 hm1) ⟨80269, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum853 (mem401 Elkies28.K28Z032.datum853 hm2) ⟨80270, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147055

namespace Row147056
local instance : Fact (Nat.Prime 1025273) := ⟨Elkies28.K28Z032.datum856.prime⟩
noncomputable def split : SplitData 1025273 where
  t0 := Elkies28.K28Z032.datum856.translatedRoot
  t1 := Elkies28.K28Z032.datum857.translatedRoot
  t2 := Elkies28.K28Z032.datum858.translatedRoot
  exponent := Elkies28.K28Z032.datum856.exponent
  root0 := Elkies28.K28Z032.datum856.root
  root1 := Elkies28.K28Z032.datum857.root
  root2 := Elkies28.K28Z032.datum858.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147056)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80273, by decide⟩ ⟨80274, by decide⟩ ⟨80275, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147056) = [(80273, 2), (80274, 2), (80275, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum856 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum857 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum858 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum856 (mem401 Elkies28.K28Z032.datum856 hm0) ⟨80273, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum857 (mem401 Elkies28.K28Z032.datum857 hm1) ⟨80274, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum858 (mem401 Elkies28.K28Z032.datum858 hm2) ⟨80275, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147056

namespace Row147057
local instance : Fact (Nat.Prime 1025303) := ⟨Elkies28.K28Z032.datum860.prime⟩
noncomputable def split : SplitData 1025303 where
  t0 := Elkies28.K28Z032.datum860.translatedRoot
  t1 := Elkies28.K28Z032.datum861.translatedRoot
  t2 := Elkies28.K28Z032.datum862.translatedRoot
  exponent := Elkies28.K28Z032.datum860.exponent
  root0 := Elkies28.K28Z032.datum860.root
  root1 := Elkies28.K28Z032.datum861.root
  root2 := Elkies28.K28Z032.datum862.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147057)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80277, by decide⟩ ⟨80278, by decide⟩ ⟨80279, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147057) = [(80277, 2), (80278, 2), (80279, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum860 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum861 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum862 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum860 (mem401 Elkies28.K28Z032.datum860 hm0) ⟨80277, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum861 (mem401 Elkies28.K28Z032.datum861 hm1) ⟨80278, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum862 (mem401 Elkies28.K28Z032.datum862 hm2) ⟨80279, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147057

namespace Row147058
local instance : Fact (Nat.Prime 1025347) := ⟨Elkies28.K28Z032.datum864.prime⟩
noncomputable def split : SplitData 1025347 where
  t0 := Elkies28.K28Z032.datum864.translatedRoot
  t1 := Elkies28.K28Z032.datum865.translatedRoot
  t2 := Elkies28.K28Z032.datum866.translatedRoot
  exponent := Elkies28.K28Z032.datum864.exponent
  root0 := Elkies28.K28Z032.datum864.root
  root1 := Elkies28.K28Z032.datum865.root
  root2 := Elkies28.K28Z032.datum866.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147058)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80281, by decide⟩ ⟨80282, by decide⟩ ⟨80283, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147058) = [(80281, 2), (80282, 2), (80283, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum864 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum865 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum866 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum864 (mem401 Elkies28.K28Z032.datum864 hm0) ⟨80281, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum865 (mem401 Elkies28.K28Z032.datum865 hm1) ⟨80282, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum866 (mem401 Elkies28.K28Z032.datum866 hm2) ⟨80283, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147058

namespace Row147059
local instance : Fact (Nat.Prime 1025407) := ⟨Elkies28.K28Z032.datum869.prime⟩
noncomputable def split : SplitData 1025407 where
  t0 := Elkies28.K28Z032.datum869.translatedRoot
  t1 := Elkies28.K28Z032.datum870.translatedRoot
  t2 := Elkies28.K28Z032.datum871.translatedRoot
  exponent := Elkies28.K28Z032.datum869.exponent
  root0 := Elkies28.K28Z032.datum869.root
  root1 := Elkies28.K28Z032.datum870.root
  root2 := Elkies28.K28Z032.datum871.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147059)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80286, by decide⟩ ⟨80287, by decide⟩ ⟨80288, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147059) = [(80286, 2), (80287, 2), (80288, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum869 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum870 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum871 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum869 (mem401 Elkies28.K28Z032.datum869 hm0) ⟨80286, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum870 (mem401 Elkies28.K28Z032.datum870 hm1) ⟨80287, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum871 (mem401 Elkies28.K28Z032.datum871 hm2) ⟨80288, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147059

namespace Row147060
local instance : Fact (Nat.Prime 1025419) := ⟨Elkies28.K28Z032.datum872.prime⟩
noncomputable def split : SplitData 1025419 where
  t0 := Elkies28.K28Z032.datum872.translatedRoot
  t1 := Elkies28.K28Z032.datum873.translatedRoot
  t2 := Elkies28.K28Z032.datum874.translatedRoot
  exponent := Elkies28.K28Z032.datum872.exponent
  root0 := Elkies28.K28Z032.datum872.root
  root1 := Elkies28.K28Z032.datum873.root
  root2 := Elkies28.K28Z032.datum874.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147060)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80289, by decide⟩ ⟨80290, by decide⟩ ⟨80291, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147060) = [(80289, 2), (80290, 2), (80291, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum872 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum873 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum874 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum872 (mem401 Elkies28.K28Z032.datum872 hm0) ⟨80289, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum873 (mem401 Elkies28.K28Z032.datum873 hm1) ⟨80290, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum874 (mem401 Elkies28.K28Z032.datum874 hm2) ⟨80291, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147060

namespace Row147061
local instance : Fact (Nat.Prime 1025653) := ⟨Elkies28.K28Z032.datum886.prime⟩
noncomputable def split : SplitData 1025653 where
  t0 := Elkies28.K28Z032.datum886.translatedRoot
  t1 := Elkies28.K28Z032.datum887.translatedRoot
  t2 := Elkies28.K28Z032.datum888.translatedRoot
  exponent := Elkies28.K28Z032.datum886.exponent
  root0 := Elkies28.K28Z032.datum886.root
  root1 := Elkies28.K28Z032.datum887.root
  root2 := Elkies28.K28Z032.datum888.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147061)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80303, by decide⟩ ⟨80304, by decide⟩ ⟨80305, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147061) = [(80303, 2), (80304, 2), (80305, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum886 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum887 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum888 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum886 (mem401 Elkies28.K28Z032.datum886 hm0) ⟨80303, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum887 (mem401 Elkies28.K28Z032.datum887 hm1) ⟨80304, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum888 (mem401 Elkies28.K28Z032.datum888 hm2) ⟨80305, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147061

namespace Row147062
local instance : Fact (Nat.Prime 1025741) := ⟨Elkies28.K28Z032.datum891.prime⟩
noncomputable def split : SplitData 1025741 where
  t0 := Elkies28.K28Z032.datum891.translatedRoot
  t1 := Elkies28.K28Z032.datum892.translatedRoot
  t2 := Elkies28.K28Z032.datum893.translatedRoot
  exponent := Elkies28.K28Z032.datum891.exponent
  root0 := Elkies28.K28Z032.datum891.root
  root1 := Elkies28.K28Z032.datum892.root
  root2 := Elkies28.K28Z032.datum893.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147062)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80308, by decide⟩ ⟨80309, by decide⟩ ⟨80310, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147062) = [(80308, 2), (80309, 2), (80310, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum891 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum892 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum893 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum891 (mem401 Elkies28.K28Z032.datum891 hm0) ⟨80308, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum892 (mem401 Elkies28.K28Z032.datum892 hm1) ⟨80309, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum893 (mem401 Elkies28.K28Z032.datum893 hm2) ⟨80310, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147062

namespace Row147063
local instance : Fact (Nat.Prime 1025839) := ⟨Elkies28.K28Z032.datum896.prime⟩
noncomputable def split : SplitData 1025839 where
  t0 := Elkies28.K28Z032.datum896.translatedRoot
  t1 := Elkies28.K28Z032.datum897.translatedRoot
  t2 := Elkies28.K28Z032.datum898.translatedRoot
  exponent := Elkies28.K28Z032.datum896.exponent
  root0 := Elkies28.K28Z032.datum896.root
  root1 := Elkies28.K28Z032.datum897.root
  root2 := Elkies28.K28Z032.datum898.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147063)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80313, by decide⟩ ⟨80314, by decide⟩ ⟨80315, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147063) = [(80313, 2), (80314, 2), (80315, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum896 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum897 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum898 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum896 (mem401 Elkies28.K28Z032.datum896 hm0) ⟨80313, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum897 (mem401 Elkies28.K28Z032.datum897 hm1) ⟨80314, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum898 (mem401 Elkies28.K28Z032.datum898 hm2) ⟨80315, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147063

namespace Row147064
local instance : Fact (Nat.Prime 1026031) := ⟨Elkies28.K28Z032.datum908.prime⟩
noncomputable def split : SplitData 1026031 where
  t0 := Elkies28.K28Z032.datum908.translatedRoot
  t1 := Elkies28.K28Z032.datum909.translatedRoot
  t2 := Elkies28.K28Z032.datum910.translatedRoot
  exponent := Elkies28.K28Z032.datum908.exponent
  root0 := Elkies28.K28Z032.datum908.root
  root1 := Elkies28.K28Z032.datum909.root
  root2 := Elkies28.K28Z032.datum910.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147064)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80325, by decide⟩ ⟨80326, by decide⟩ ⟨80327, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147064) = [(80325, 2), (80326, 2), (80327, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum908 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum909 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum910 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum908 (mem401 Elkies28.K28Z032.datum908 hm0) ⟨80325, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum909 (mem401 Elkies28.K28Z032.datum909 hm1) ⟨80326, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum910 (mem401 Elkies28.K28Z032.datum910 hm2) ⟨80327, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147064

namespace Row147065
local instance : Fact (Nat.Prime 1026217) := ⟨Elkies28.K28Z032.datum919.prime⟩
noncomputable def split : SplitData 1026217 where
  t0 := Elkies28.K28Z032.datum919.translatedRoot
  t1 := Elkies28.K28Z032.datum920.translatedRoot
  t2 := Elkies28.K28Z032.datum921.translatedRoot
  exponent := Elkies28.K28Z032.datum919.exponent
  root0 := Elkies28.K28Z032.datum919.root
  root1 := Elkies28.K28Z032.datum920.root
  root2 := Elkies28.K28Z032.datum921.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147065)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80336, by decide⟩ ⟨80337, by decide⟩ ⟨80338, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147065) = [(80336, 2), (80337, 2), (80338, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum919 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum920 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum921 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum919 (mem401 Elkies28.K28Z032.datum919 hm0) ⟨80336, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum920 (mem401 Elkies28.K28Z032.datum920 hm1) ⟨80337, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum921 (mem401 Elkies28.K28Z032.datum921 hm2) ⟨80338, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147065

namespace Row147066
local instance : Fact (Nat.Prime 1026251) := ⟨Elkies28.K28Z032.datum923.prime⟩
noncomputable def split : SplitData 1026251 where
  t0 := Elkies28.K28Z032.datum923.translatedRoot
  t1 := Elkies28.K28Z032.datum924.translatedRoot
  t2 := Elkies28.K28Z032.datum925.translatedRoot
  exponent := Elkies28.K28Z032.datum923.exponent
  root0 := Elkies28.K28Z032.datum923.root
  root1 := Elkies28.K28Z032.datum924.root
  root2 := Elkies28.K28Z032.datum925.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147066)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80340, by decide⟩ ⟨80341, by decide⟩ ⟨80342, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147066) = [(80340, 2), (80341, 2), (80342, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum923 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum924 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum925 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum923 (mem401 Elkies28.K28Z032.datum923 hm0) ⟨80340, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum924 (mem401 Elkies28.K28Z032.datum924 hm1) ⟨80341, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum925 (mem401 Elkies28.K28Z032.datum925 hm2) ⟨80342, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147066

namespace Row147067
local instance : Fact (Nat.Prime 1026253) := ⟨Elkies28.K28Z032.datum926.prime⟩
noncomputable def split : SplitData 1026253 where
  t0 := Elkies28.K28Z032.datum926.translatedRoot
  t1 := Elkies28.K28Z032.datum927.translatedRoot
  t2 := Elkies28.K28Z032.datum928.translatedRoot
  exponent := Elkies28.K28Z032.datum926.exponent
  root0 := Elkies28.K28Z032.datum926.root
  root1 := Elkies28.K28Z032.datum927.root
  root2 := Elkies28.K28Z032.datum928.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147067)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80343, by decide⟩ ⟨80344, by decide⟩ ⟨80345, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147067) = [(80343, 2), (80344, 2), (80345, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum926 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum927 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum928 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum926 (mem401 Elkies28.K28Z032.datum926 hm0) ⟨80343, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum927 (mem401 Elkies28.K28Z032.datum927 hm1) ⟨80344, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum928 (mem401 Elkies28.K28Z032.datum928 hm2) ⟨80345, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147067

namespace Row147068
local instance : Fact (Nat.Prime 1026293) := ⟨Elkies28.K28Z032.datum930.prime⟩
noncomputable def split : SplitData 1026293 where
  t0 := Elkies28.K28Z032.datum930.translatedRoot
  t1 := Elkies28.K28Z032.datum931.translatedRoot
  t2 := Elkies28.K28Z032.datum932.translatedRoot
  exponent := Elkies28.K28Z032.datum930.exponent
  root0 := Elkies28.K28Z032.datum930.root
  root1 := Elkies28.K28Z032.datum931.root
  root2 := Elkies28.K28Z032.datum932.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147068)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80347, by decide⟩ ⟨80348, by decide⟩ ⟨80349, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147068) = [(80347, 2), (80348, 2), (80349, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum930 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum931 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum932 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum930 (mem401 Elkies28.K28Z032.datum930 hm0) ⟨80347, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum931 (mem401 Elkies28.K28Z032.datum931 hm1) ⟨80348, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum932 (mem401 Elkies28.K28Z032.datum932 hm2) ⟨80349, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147068

namespace Row147069
local instance : Fact (Nat.Prime 1026401) := ⟨Elkies28.K28Z032.datum936.prime⟩
noncomputable def split : SplitData 1026401 where
  t0 := Elkies28.K28Z032.datum936.translatedRoot
  t1 := Elkies28.K28Z032.datum937.translatedRoot
  t2 := Elkies28.K28Z032.datum938.translatedRoot
  exponent := Elkies28.K28Z032.datum936.exponent
  root0 := Elkies28.K28Z032.datum936.root
  root1 := Elkies28.K28Z032.datum937.root
  root2 := Elkies28.K28Z032.datum938.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147069)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80353, by decide⟩ ⟨80354, by decide⟩ ⟨80355, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147069) = [(80353, 2), (80354, 2), (80355, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum936 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum937 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum938 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum936 (mem401 Elkies28.K28Z032.datum936 hm0) ⟨80353, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum937 (mem401 Elkies28.K28Z032.datum937 hm1) ⟨80354, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum938 (mem401 Elkies28.K28Z032.datum938 hm2) ⟨80355, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147069

namespace Row147070
local instance : Fact (Nat.Prime 1026407) := ⟨Elkies28.K28Z032.datum939.prime⟩
noncomputable def split : SplitData 1026407 where
  t0 := Elkies28.K28Z032.datum939.translatedRoot
  t1 := Elkies28.K28Z032.datum940.translatedRoot
  t2 := Elkies28.K28Z032.datum941.translatedRoot
  exponent := Elkies28.K28Z032.datum939.exponent
  root0 := Elkies28.K28Z032.datum939.root
  root1 := Elkies28.K28Z032.datum940.root
  root2 := Elkies28.K28Z032.datum941.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147070)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80356, by decide⟩ ⟨80357, by decide⟩ ⟨80358, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147070) = [(80356, 2), (80357, 2), (80358, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum939 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum940 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum941 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum939 (mem401 Elkies28.K28Z032.datum939 hm0) ⟨80356, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum940 (mem401 Elkies28.K28Z032.datum940 hm1) ⟨80357, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum941 (mem401 Elkies28.K28Z032.datum941 hm2) ⟨80358, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147070

namespace Row147071
local instance : Fact (Nat.Prime 1026439) := ⟨Elkies28.K28Z032.datum943.prime⟩
noncomputable def split : SplitData 1026439 where
  t0 := Elkies28.K28Z032.datum943.translatedRoot
  t1 := Elkies28.K28Z032.datum944.translatedRoot
  t2 := Elkies28.K28Z032.datum945.translatedRoot
  exponent := Elkies28.K28Z032.datum943.exponent
  root0 := Elkies28.K28Z032.datum943.root
  root1 := Elkies28.K28Z032.datum944.root
  root2 := Elkies28.K28Z032.datum945.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147071)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80360, by decide⟩ ⟨80361, by decide⟩ ⟨80362, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147071) = [(80360, 2), (80361, 2), (80362, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum943 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum944 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum945 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum943 (mem401 Elkies28.K28Z032.datum943 hm0) ⟨80360, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum944 (mem401 Elkies28.K28Z032.datum944 hm1) ⟨80361, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum945 (mem401 Elkies28.K28Z032.datum945 hm2) ⟨80362, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147071

namespace Row147072
local instance : Fact (Nat.Prime 1026457) := ⟨Elkies28.K28Z032.datum946.prime⟩
noncomputable def split : SplitData 1026457 where
  t0 := Elkies28.K28Z032.datum946.translatedRoot
  t1 := Elkies28.K28Z032.datum947.translatedRoot
  t2 := Elkies28.K28Z032.datum948.translatedRoot
  exponent := Elkies28.K28Z032.datum946.exponent
  root0 := Elkies28.K28Z032.datum946.root
  root1 := Elkies28.K28Z032.datum947.root
  root2 := Elkies28.K28Z032.datum948.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147072)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80363, by decide⟩ ⟨80364, by decide⟩ ⟨80365, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147072) = [(80363, 2), (80364, 2), (80365, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum946 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum947 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum948 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum946 (mem401 Elkies28.K28Z032.datum946 hm0) ⟨80363, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum947 (mem401 Elkies28.K28Z032.datum947 hm1) ⟨80364, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum948 (mem401 Elkies28.K28Z032.datum948 hm2) ⟨80365, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147072

namespace Row147073
local instance : Fact (Nat.Prime 1026481) := ⟨Elkies28.K28Z032.datum950.prime⟩
noncomputable def split : SplitData 1026481 where
  t0 := Elkies28.K28Z032.datum950.translatedRoot
  t1 := Elkies28.K28Z032.datum951.translatedRoot
  t2 := Elkies28.K28Z032.datum952.translatedRoot
  exponent := Elkies28.K28Z032.datum950.exponent
  root0 := Elkies28.K28Z032.datum950.root
  root1 := Elkies28.K28Z032.datum951.root
  root2 := Elkies28.K28Z032.datum952.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147073)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80367, by decide⟩ ⟨80368, by decide⟩ ⟨80369, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147073) = [(80367, 2), (80368, 2), (80369, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum950 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum951 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum952 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum950 (mem401 Elkies28.K28Z032.datum950 hm0) ⟨80367, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum951 (mem401 Elkies28.K28Z032.datum951 hm1) ⟨80368, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum952 (mem401 Elkies28.K28Z032.datum952 hm2) ⟨80369, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147073

namespace Row147074
local instance : Fact (Nat.Prime 1026583) := ⟨Elkies28.K28Z032.datum956.prime⟩
noncomputable def split : SplitData 1026583 where
  t0 := Elkies28.K28Z032.datum956.translatedRoot
  t1 := Elkies28.K28Z032.datum957.translatedRoot
  t2 := Elkies28.K28Z032.datum958.translatedRoot
  exponent := Elkies28.K28Z032.datum956.exponent
  root0 := Elkies28.K28Z032.datum956.root
  root1 := Elkies28.K28Z032.datum957.root
  root2 := Elkies28.K28Z032.datum958.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147074)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80373, by decide⟩ ⟨80374, by decide⟩ ⟨80375, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147074) = [(80373, 2), (80374, 2), (80375, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum956 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum957 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum958 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum956 (mem401 Elkies28.K28Z032.datum956 hm0) ⟨80373, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum957 (mem401 Elkies28.K28Z032.datum957 hm1) ⟨80374, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum958 (mem401 Elkies28.K28Z032.datum958 hm2) ⟨80375, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147074

namespace Row147075
local instance : Fact (Nat.Prime 1026673) := ⟨Elkies28.K28Z032.datum960.prime⟩
noncomputable def split : SplitData 1026673 where
  t0 := Elkies28.K28Z032.datum960.translatedRoot
  t1 := Elkies28.K28Z032.datum961.translatedRoot
  t2 := Elkies28.K28Z032.datum962.translatedRoot
  exponent := Elkies28.K28Z032.datum960.exponent
  root0 := Elkies28.K28Z032.datum960.root
  root1 := Elkies28.K28Z032.datum961.root
  root2 := Elkies28.K28Z032.datum962.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147075)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80377, by decide⟩ ⟨80378, by decide⟩ ⟨80379, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147075) = [(80377, 2), (80378, 2), (80379, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum960 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum961 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum962 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum960 (mem401 Elkies28.K28Z032.datum960 hm0) ⟨80377, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum961 (mem401 Elkies28.K28Z032.datum961 hm1) ⟨80378, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum962 (mem401 Elkies28.K28Z032.datum962 hm2) ⟨80379, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147075

namespace Row147076
local instance : Fact (Nat.Prime 1026677) := ⟨Elkies28.K28Z032.datum963.prime⟩
noncomputable def split : SplitData 1026677 where
  t0 := Elkies28.K28Z032.datum963.translatedRoot
  t1 := Elkies28.K28Z032.datum964.translatedRoot
  t2 := Elkies28.K28Z032.datum965.translatedRoot
  exponent := Elkies28.K28Z032.datum963.exponent
  root0 := Elkies28.K28Z032.datum963.root
  root1 := Elkies28.K28Z032.datum964.root
  root2 := Elkies28.K28Z032.datum965.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147076)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80380, by decide⟩ ⟨80381, by decide⟩ ⟨80382, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147076) = [(80380, 2), (80381, 2), (80382, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum963 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum964 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum965 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum963 (mem401 Elkies28.K28Z032.datum963 hm0) ⟨80380, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum964 (mem401 Elkies28.K28Z032.datum964 hm1) ⟨80381, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum965 (mem401 Elkies28.K28Z032.datum965 hm2) ⟨80382, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147076

namespace Row147077
local instance : Fact (Nat.Prime 1026709) := ⟨Elkies28.K28Z032.datum967.prime⟩
noncomputable def split : SplitData 1026709 where
  t0 := Elkies28.K28Z032.datum967.translatedRoot
  t1 := Elkies28.K28Z032.datum968.translatedRoot
  t2 := Elkies28.K28Z032.datum969.translatedRoot
  exponent := Elkies28.K28Z032.datum967.exponent
  root0 := Elkies28.K28Z032.datum967.root
  root1 := Elkies28.K28Z032.datum968.root
  root2 := Elkies28.K28Z032.datum969.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147077)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80384, by decide⟩ ⟨80385, by decide⟩ ⟨80386, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147077) = [(80384, 2), (80385, 2), (80386, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum967 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum968 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum969 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum967 (mem401 Elkies28.K28Z032.datum967 hm0) ⟨80384, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum968 (mem401 Elkies28.K28Z032.datum968 hm1) ⟨80385, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum969 (mem401 Elkies28.K28Z032.datum969 hm2) ⟨80386, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147077

namespace Row147078
local instance : Fact (Nat.Prime 1026757) := ⟨Elkies28.K28Z032.datum971.prime⟩
noncomputable def split : SplitData 1026757 where
  t0 := Elkies28.K28Z032.datum971.translatedRoot
  t1 := Elkies28.K28Z032.datum972.translatedRoot
  t2 := Elkies28.K28Z032.datum973.translatedRoot
  exponent := Elkies28.K28Z032.datum971.exponent
  root0 := Elkies28.K28Z032.datum971.root
  root1 := Elkies28.K28Z032.datum972.root
  root2 := Elkies28.K28Z032.datum973.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147078)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80388, by decide⟩ ⟨80389, by decide⟩ ⟨80390, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147078) = [(80388, 2), (80389, 2), (80390, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum971 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum972 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum973 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum971 (mem401 Elkies28.K28Z032.datum971 hm0) ⟨80388, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum972 (mem401 Elkies28.K28Z032.datum972 hm1) ⟨80389, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum973 (mem401 Elkies28.K28Z032.datum973 hm2) ⟨80390, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147078

namespace Row147079
local instance : Fact (Nat.Prime 1026761) := ⟨Elkies28.K28Z032.datum974.prime⟩
noncomputable def split : SplitData 1026761 where
  t0 := Elkies28.K28Z032.datum974.translatedRoot
  t1 := Elkies28.K28Z032.datum975.translatedRoot
  t2 := Elkies28.K28Z032.datum976.translatedRoot
  exponent := Elkies28.K28Z032.datum974.exponent
  root0 := Elkies28.K28Z032.datum974.root
  root1 := Elkies28.K28Z032.datum975.root
  root2 := Elkies28.K28Z032.datum976.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147079)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80391, by decide⟩ ⟨80392, by decide⟩ ⟨80393, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147079) = [(80391, 2), (80392, 2), (80393, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum974 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum975 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum976 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum974 (mem401 Elkies28.K28Z032.datum974 hm0) ⟨80391, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum975 (mem401 Elkies28.K28Z032.datum975 hm1) ⟨80392, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum976 (mem401 Elkies28.K28Z032.datum976 hm2) ⟨80393, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147079

namespace Row147080
local instance : Fact (Nat.Prime 1026847) := ⟨Elkies28.K28Z032.datum980.prime⟩
noncomputable def split : SplitData 1026847 where
  t0 := Elkies28.K28Z032.datum980.translatedRoot
  t1 := Elkies28.K28Z032.datum981.translatedRoot
  t2 := Elkies28.K28Z032.datum982.translatedRoot
  exponent := Elkies28.K28Z032.datum980.exponent
  root0 := Elkies28.K28Z032.datum980.root
  root1 := Elkies28.K28Z032.datum981.root
  root2 := Elkies28.K28Z032.datum982.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147080)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80397, by decide⟩ ⟨80398, by decide⟩ ⟨80399, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147080) = [(80397, 2), (80398, 2), (80399, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum980 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum981 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum982 ∈ Elkies28.K28C401.rawData := by simp [Elkies28.K28C401.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum980 (mem401 Elkies28.K28Z032.datum980 hm0) ⟨80397, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum981 (mem401 Elkies28.K28Z032.datum981 hm1) ⟨80398, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum982 (mem401 Elkies28.K28Z032.datum982 hm2) ⟨80399, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147080

namespace Row147081
local instance : Fact (Nat.Prime 1026899) := ⟨Elkies28.K28Z032.datum985.prime⟩
noncomputable def split : SplitData 1026899 where
  t0 := Elkies28.K28Z032.datum985.translatedRoot
  t1 := Elkies28.K28Z032.datum986.translatedRoot
  t2 := Elkies28.K28Z032.datum987.translatedRoot
  exponent := Elkies28.K28Z032.datum985.exponent
  root0 := Elkies28.K28Z032.datum985.root
  root1 := Elkies28.K28Z032.datum986.root
  root2 := Elkies28.K28Z032.datum987.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147081)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80402, by decide⟩ ⟨80403, by decide⟩ ⟨80404, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147081) = [(80402, 2), (80403, 2), (80404, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum985 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum986 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum987 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum985 (mem402 Elkies28.K28Z032.datum985 hm0) ⟨80402, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum986 (mem402 Elkies28.K28Z032.datum986 hm1) ⟨80403, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum987 (mem402 Elkies28.K28Z032.datum987 hm2) ⟨80404, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147081

namespace Row147082
local instance : Fact (Nat.Prime 1027003) := ⟨Elkies28.K28Z032.datum994.prime⟩
noncomputable def split : SplitData 1027003 where
  t0 := Elkies28.K28Z032.datum994.translatedRoot
  t1 := Elkies28.K28Z032.datum995.translatedRoot
  t2 := Elkies28.K28Z032.datum996.translatedRoot
  exponent := Elkies28.K28Z032.datum994.exponent
  root0 := Elkies28.K28Z032.datum994.root
  root1 := Elkies28.K28Z032.datum995.root
  root2 := Elkies28.K28Z032.datum996.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147082)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80411, by decide⟩ ⟨80412, by decide⟩ ⟨80413, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147082) = [(80411, 2), (80412, 2), (80413, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum994 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum995 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum996 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum994 (mem402 Elkies28.K28Z032.datum994 hm0) ⟨80411, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum995 (mem402 Elkies28.K28Z032.datum995 hm1) ⟨80412, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum996 (mem402 Elkies28.K28Z032.datum996 hm2) ⟨80413, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147082

namespace Row147083
local instance : Fact (Nat.Prime 1027051) := ⟨Elkies28.K28Z032.datum999.prime⟩
noncomputable def split : SplitData 1027051 where
  t0 := Elkies28.K28Z032.datum999.translatedRoot
  t1 := Elkies28.K28Z033.datum000.translatedRoot
  t2 := Elkies28.K28Z033.datum001.translatedRoot
  exponent := Elkies28.K28Z032.datum999.exponent
  root0 := Elkies28.K28Z032.datum999.root
  root1 := Elkies28.K28Z033.datum000.root
  root2 := Elkies28.K28Z033.datum001.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147083)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80416, by decide⟩ ⟨80417, by decide⟩ ⟨80418, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147083) = [(80416, 2), (80417, 2), (80418, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum999 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum000 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum001 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum999 (mem402 Elkies28.K28Z032.datum999 hm0) ⟨80416, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum000 (mem402 Elkies28.K28Z033.datum000 hm1) ⟨80417, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum001 (mem402 Elkies28.K28Z033.datum001 hm2) ⟨80418, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147083

namespace Row147084
local instance : Fact (Nat.Prime 1027163) := ⟨Elkies28.K28Z033.datum006.prime⟩
noncomputable def split : SplitData 1027163 where
  t0 := Elkies28.K28Z033.datum006.translatedRoot
  t1 := Elkies28.K28Z033.datum007.translatedRoot
  t2 := Elkies28.K28Z033.datum008.translatedRoot
  exponent := Elkies28.K28Z033.datum006.exponent
  root0 := Elkies28.K28Z033.datum006.root
  root1 := Elkies28.K28Z033.datum007.root
  root2 := Elkies28.K28Z033.datum008.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147084)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80423, by decide⟩ ⟨80424, by decide⟩ ⟨80425, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147084) = [(80423, 2), (80424, 2), (80425, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum006 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum007 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum008 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum006 (mem402 Elkies28.K28Z033.datum006 hm0) ⟨80423, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum007 (mem402 Elkies28.K28Z033.datum007 hm1) ⟨80424, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum008 (mem402 Elkies28.K28Z033.datum008 hm2) ⟨80425, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147084

namespace Row147085
local instance : Fact (Nat.Prime 1027189) := ⟨Elkies28.K28Z033.datum009.prime⟩
noncomputable def split : SplitData 1027189 where
  t0 := Elkies28.K28Z033.datum009.translatedRoot
  t1 := Elkies28.K28Z033.datum010.translatedRoot
  t2 := Elkies28.K28Z033.datum011.translatedRoot
  exponent := Elkies28.K28Z033.datum009.exponent
  root0 := Elkies28.K28Z033.datum009.root
  root1 := Elkies28.K28Z033.datum010.root
  root2 := Elkies28.K28Z033.datum011.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147085)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80426, by decide⟩ ⟨80427, by decide⟩ ⟨80428, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147085) = [(80426, 2), (80427, 2), (80428, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum009 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum010 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum011 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum009 (mem402 Elkies28.K28Z033.datum009 hm0) ⟨80426, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum010 (mem402 Elkies28.K28Z033.datum010 hm1) ⟨80427, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum011 (mem402 Elkies28.K28Z033.datum011 hm2) ⟨80428, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147085

namespace Row147086
local instance : Fact (Nat.Prime 1027199) := ⟨Elkies28.K28Z033.datum012.prime⟩
noncomputable def split : SplitData 1027199 where
  t0 := Elkies28.K28Z033.datum012.translatedRoot
  t1 := Elkies28.K28Z033.datum013.translatedRoot
  t2 := Elkies28.K28Z033.datum014.translatedRoot
  exponent := Elkies28.K28Z033.datum012.exponent
  root0 := Elkies28.K28Z033.datum012.root
  root1 := Elkies28.K28Z033.datum013.root
  root2 := Elkies28.K28Z033.datum014.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147086)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80429, by decide⟩ ⟨80430, by decide⟩ ⟨80431, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147086) = [(80429, 2), (80430, 2), (80431, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum012 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum013 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum014 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum012 (mem402 Elkies28.K28Z033.datum012 hm0) ⟨80429, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum013 (mem402 Elkies28.K28Z033.datum013 hm1) ⟨80430, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum014 (mem402 Elkies28.K28Z033.datum014 hm2) ⟨80431, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147086

namespace Row147087
local instance : Fact (Nat.Prime 1027289) := ⟨Elkies28.K28Z033.datum019.prime⟩
noncomputable def split : SplitData 1027289 where
  t0 := Elkies28.K28Z033.datum019.translatedRoot
  t1 := Elkies28.K28Z033.datum020.translatedRoot
  t2 := Elkies28.K28Z033.datum021.translatedRoot
  exponent := Elkies28.K28Z033.datum019.exponent
  root0 := Elkies28.K28Z033.datum019.root
  root1 := Elkies28.K28Z033.datum020.root
  root2 := Elkies28.K28Z033.datum021.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147087)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80436, by decide⟩ ⟨80437, by decide⟩ ⟨80438, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147087) = [(80436, 2), (80437, 2), (80438, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum019 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum020 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum021 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum019 (mem402 Elkies28.K28Z033.datum019 hm0) ⟨80436, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum020 (mem402 Elkies28.K28Z033.datum020 hm1) ⟨80437, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum021 (mem402 Elkies28.K28Z033.datum021 hm2) ⟨80438, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147087

namespace Row147088
local instance : Fact (Nat.Prime 1027319) := ⟨Elkies28.K28Z033.datum022.prime⟩
noncomputable def split : SplitData 1027319 where
  t0 := Elkies28.K28Z033.datum022.translatedRoot
  t1 := Elkies28.K28Z033.datum023.translatedRoot
  t2 := Elkies28.K28Z033.datum024.translatedRoot
  exponent := Elkies28.K28Z033.datum022.exponent
  root0 := Elkies28.K28Z033.datum022.root
  root1 := Elkies28.K28Z033.datum023.root
  root2 := Elkies28.K28Z033.datum024.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147088)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80439, by decide⟩ ⟨80440, by decide⟩ ⟨80441, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147088) = [(80439, 2), (80440, 2), (80441, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum022 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum023 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum024 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum022 (mem402 Elkies28.K28Z033.datum022 hm0) ⟨80439, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum023 (mem402 Elkies28.K28Z033.datum023 hm1) ⟨80440, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum024 (mem402 Elkies28.K28Z033.datum024 hm2) ⟨80441, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147088

namespace Row147089
local instance : Fact (Nat.Prime 1027357) := ⟨Elkies28.K28Z033.datum025.prime⟩
noncomputable def split : SplitData 1027357 where
  t0 := Elkies28.K28Z033.datum025.translatedRoot
  t1 := Elkies28.K28Z033.datum026.translatedRoot
  t2 := Elkies28.K28Z033.datum027.translatedRoot
  exponent := Elkies28.K28Z033.datum025.exponent
  root0 := Elkies28.K28Z033.datum025.root
  root1 := Elkies28.K28Z033.datum026.root
  root2 := Elkies28.K28Z033.datum027.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147089)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80442, by decide⟩ ⟨80443, by decide⟩ ⟨80444, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147089) = [(80442, 2), (80443, 2), (80444, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum025 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum026 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum027 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum025 (mem402 Elkies28.K28Z033.datum025 hm0) ⟨80442, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum026 (mem402 Elkies28.K28Z033.datum026 hm1) ⟨80443, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum027 (mem402 Elkies28.K28Z033.datum027 hm2) ⟨80444, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147089

namespace Row147090
local instance : Fact (Nat.Prime 1027483) := ⟨Elkies28.K28Z033.datum031.prime⟩
noncomputable def split : SplitData 1027483 where
  t0 := Elkies28.K28Z033.datum031.translatedRoot
  t1 := Elkies28.K28Z033.datum032.translatedRoot
  t2 := Elkies28.K28Z033.datum033.translatedRoot
  exponent := Elkies28.K28Z033.datum031.exponent
  root0 := Elkies28.K28Z033.datum031.root
  root1 := Elkies28.K28Z033.datum032.root
  root2 := Elkies28.K28Z033.datum033.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147090)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80448, by decide⟩ ⟨80449, by decide⟩ ⟨80450, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147090) = [(80448, 2), (80449, 2), (80450, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum031 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum032 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum033 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum031 (mem402 Elkies28.K28Z033.datum031 hm0) ⟨80448, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum032 (mem402 Elkies28.K28Z033.datum032 hm1) ⟨80449, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum033 (mem402 Elkies28.K28Z033.datum033 hm2) ⟨80450, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147090

namespace Row147091
local instance : Fact (Nat.Prime 1027489) := ⟨Elkies28.K28Z033.datum035.prime⟩
noncomputable def split : SplitData 1027489 where
  t0 := Elkies28.K28Z033.datum035.translatedRoot
  t1 := Elkies28.K28Z033.datum036.translatedRoot
  t2 := Elkies28.K28Z033.datum037.translatedRoot
  exponent := Elkies28.K28Z033.datum035.exponent
  root0 := Elkies28.K28Z033.datum035.root
  root1 := Elkies28.K28Z033.datum036.root
  root2 := Elkies28.K28Z033.datum037.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147091)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80452, by decide⟩ ⟨80453, by decide⟩ ⟨80454, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147091) = [(80452, 2), (80453, 2), (80454, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum035 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum036 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum037 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum035 (mem402 Elkies28.K28Z033.datum035 hm0) ⟨80452, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum036 (mem402 Elkies28.K28Z033.datum036 hm1) ⟨80453, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum037 (mem402 Elkies28.K28Z033.datum037 hm2) ⟨80454, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147091

namespace Row147092
local instance : Fact (Nat.Prime 1027519) := ⟨Elkies28.K28Z033.datum038.prime⟩
noncomputable def split : SplitData 1027519 where
  t0 := Elkies28.K28Z033.datum038.translatedRoot
  t1 := Elkies28.K28Z033.datum039.translatedRoot
  t2 := Elkies28.K28Z033.datum040.translatedRoot
  exponent := Elkies28.K28Z033.datum038.exponent
  root0 := Elkies28.K28Z033.datum038.root
  root1 := Elkies28.K28Z033.datum039.root
  root2 := Elkies28.K28Z033.datum040.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147092)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80455, by decide⟩ ⟨80456, by decide⟩ ⟨80457, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147092) = [(80455, 2), (80456, 2), (80457, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum038 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum039 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum040 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum038 (mem402 Elkies28.K28Z033.datum038 hm0) ⟨80455, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum039 (mem402 Elkies28.K28Z033.datum039 hm1) ⟨80456, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum040 (mem402 Elkies28.K28Z033.datum040 hm2) ⟨80457, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147092

namespace Row147093
local instance : Fact (Nat.Prime 1027613) := ⟨Elkies28.K28Z033.datum045.prime⟩
noncomputable def split : SplitData 1027613 where
  t0 := Elkies28.K28Z033.datum045.translatedRoot
  t1 := Elkies28.K28Z033.datum046.translatedRoot
  t2 := Elkies28.K28Z033.datum047.translatedRoot
  exponent := Elkies28.K28Z033.datum045.exponent
  root0 := Elkies28.K28Z033.datum045.root
  root1 := Elkies28.K28Z033.datum046.root
  root2 := Elkies28.K28Z033.datum047.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147093)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80462, by decide⟩ ⟨80463, by decide⟩ ⟨80464, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147093) = [(80462, 2), (80463, 2), (80464, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum045 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum046 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum047 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum045 (mem402 Elkies28.K28Z033.datum045 hm0) ⟨80462, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum046 (mem402 Elkies28.K28Z033.datum046 hm1) ⟨80463, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum047 (mem402 Elkies28.K28Z033.datum047 hm2) ⟨80464, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147093

namespace Row147094
local instance : Fact (Nat.Prime 1027757) := ⟨Elkies28.K28Z033.datum055.prime⟩
noncomputable def split : SplitData 1027757 where
  t0 := Elkies28.K28Z033.datum055.translatedRoot
  t1 := Elkies28.K28Z033.datum056.translatedRoot
  t2 := Elkies28.K28Z033.datum057.translatedRoot
  exponent := Elkies28.K28Z033.datum055.exponent
  root0 := Elkies28.K28Z033.datum055.root
  root1 := Elkies28.K28Z033.datum056.root
  root2 := Elkies28.K28Z033.datum057.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147094)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80472, by decide⟩ ⟨80473, by decide⟩ ⟨80474, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147094) = [(80472, 2), (80473, 2), (80474, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum055 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum056 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum057 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum055 (mem402 Elkies28.K28Z033.datum055 hm0) ⟨80472, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum056 (mem402 Elkies28.K28Z033.datum056 hm1) ⟨80473, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum057 (mem402 Elkies28.K28Z033.datum057 hm2) ⟨80474, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147094

namespace Row147095
local instance : Fact (Nat.Prime 1027799) := ⟨Elkies28.K28Z033.datum060.prime⟩
noncomputable def split : SplitData 1027799 where
  t0 := Elkies28.K28Z033.datum060.translatedRoot
  t1 := Elkies28.K28Z033.datum061.translatedRoot
  t2 := Elkies28.K28Z033.datum062.translatedRoot
  exponent := Elkies28.K28Z033.datum060.exponent
  root0 := Elkies28.K28Z033.datum060.root
  root1 := Elkies28.K28Z033.datum061.root
  root2 := Elkies28.K28Z033.datum062.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147095)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80477, by decide⟩ ⟨80478, by decide⟩ ⟨80479, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147095) = [(80477, 2), (80478, 2), (80479, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum060 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum061 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum062 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum060 (mem402 Elkies28.K28Z033.datum060 hm0) ⟨80477, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum061 (mem402 Elkies28.K28Z033.datum061 hm1) ⟨80478, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum062 (mem402 Elkies28.K28Z033.datum062 hm2) ⟨80479, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147095

namespace Row147096
local instance : Fact (Nat.Prime 1027841) := ⟨Elkies28.K28Z033.datum063.prime⟩
noncomputable def split : SplitData 1027841 where
  t0 := Elkies28.K28Z033.datum063.translatedRoot
  t1 := Elkies28.K28Z033.datum064.translatedRoot
  t2 := Elkies28.K28Z033.datum065.translatedRoot
  exponent := Elkies28.K28Z033.datum063.exponent
  root0 := Elkies28.K28Z033.datum063.root
  root1 := Elkies28.K28Z033.datum064.root
  root2 := Elkies28.K28Z033.datum065.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147096)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80480, by decide⟩ ⟨80481, by decide⟩ ⟨80482, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147096) = [(80480, 2), (80481, 2), (80482, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum063 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum064 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum065 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum063 (mem402 Elkies28.K28Z033.datum063 hm0) ⟨80480, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum064 (mem402 Elkies28.K28Z033.datum064 hm1) ⟨80481, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum065 (mem402 Elkies28.K28Z033.datum065 hm2) ⟨80482, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147096

namespace Row147097
local instance : Fact (Nat.Prime 1028063) := ⟨Elkies28.K28Z033.datum073.prime⟩
noncomputable def split : SplitData 1028063 where
  t0 := Elkies28.K28Z033.datum073.translatedRoot
  t1 := Elkies28.K28Z033.datum074.translatedRoot
  t2 := Elkies28.K28Z033.datum075.translatedRoot
  exponent := Elkies28.K28Z033.datum073.exponent
  root0 := Elkies28.K28Z033.datum073.root
  root1 := Elkies28.K28Z033.datum074.root
  root2 := Elkies28.K28Z033.datum075.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147097)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80490, by decide⟩ ⟨80491, by decide⟩ ⟨80492, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147097) = [(80490, 2), (80491, 2), (80492, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum073 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum074 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum075 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum073 (mem402 Elkies28.K28Z033.datum073 hm0) ⟨80490, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum074 (mem402 Elkies28.K28Z033.datum074 hm1) ⟨80491, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum075 (mem402 Elkies28.K28Z033.datum075 hm2) ⟨80492, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147097

namespace Row147098
local instance : Fact (Nat.Prime 1028081) := ⟨Elkies28.K28Z033.datum076.prime⟩
noncomputable def split : SplitData 1028081 where
  t0 := Elkies28.K28Z033.datum076.translatedRoot
  t1 := Elkies28.K28Z033.datum077.translatedRoot
  t2 := Elkies28.K28Z033.datum078.translatedRoot
  exponent := Elkies28.K28Z033.datum076.exponent
  root0 := Elkies28.K28Z033.datum076.root
  root1 := Elkies28.K28Z033.datum077.root
  root2 := Elkies28.K28Z033.datum078.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147098)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80493, by decide⟩ ⟨80494, by decide⟩ ⟨80495, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147098) = [(80493, 2), (80494, 2), (80495, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum076 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum077 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum078 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum076 (mem402 Elkies28.K28Z033.datum076 hm0) ⟨80493, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum077 (mem402 Elkies28.K28Z033.datum077 hm1) ⟨80494, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum078 (mem402 Elkies28.K28Z033.datum078 hm2) ⟨80495, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147098

namespace Row147099
local instance : Fact (Nat.Prime 1028089) := ⟨Elkies28.K28Z033.datum079.prime⟩
noncomputable def split : SplitData 1028089 where
  t0 := Elkies28.K28Z033.datum079.translatedRoot
  t1 := Elkies28.K28Z033.datum080.translatedRoot
  t2 := Elkies28.K28Z033.datum081.translatedRoot
  exponent := Elkies28.K28Z033.datum079.exponent
  root0 := Elkies28.K28Z033.datum079.root
  root1 := Elkies28.K28Z033.datum080.root
  root2 := Elkies28.K28Z033.datum081.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147099)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80496, by decide⟩ ⟨80497, by decide⟩ ⟨80498, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147099) = [(80496, 2), (80497, 2), (80498, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum079 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum080 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum081 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum079 (mem402 Elkies28.K28Z033.datum079 hm0) ⟨80496, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum080 (mem402 Elkies28.K28Z033.datum080 hm1) ⟨80497, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum081 (mem402 Elkies28.K28Z033.datum081 hm2) ⟨80498, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147099

namespace Row147100
local instance : Fact (Nat.Prime 1028117) := ⟨Elkies28.K28Z033.datum084.prime⟩
noncomputable def split : SplitData 1028117 where
  t0 := Elkies28.K28Z033.datum084.translatedRoot
  t1 := Elkies28.K28Z033.datum085.translatedRoot
  t2 := Elkies28.K28Z033.datum086.translatedRoot
  exponent := Elkies28.K28Z033.datum084.exponent
  root0 := Elkies28.K28Z033.datum084.root
  root1 := Elkies28.K28Z033.datum085.root
  root2 := Elkies28.K28Z033.datum086.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147100)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80501, by decide⟩ ⟨80502, by decide⟩ ⟨80503, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147100) = [(80501, 2), (80502, 2), (80503, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum084 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum085 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum086 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum084 (mem402 Elkies28.K28Z033.datum084 hm0) ⟨80501, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum085 (mem402 Elkies28.K28Z033.datum085 hm1) ⟨80502, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum086 (mem402 Elkies28.K28Z033.datum086 hm2) ⟨80503, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147100

namespace Row147101
local instance : Fact (Nat.Prime 1028231) := ⟨Elkies28.K28Z033.datum094.prime⟩
noncomputable def split : SplitData 1028231 where
  t0 := Elkies28.K28Z033.datum094.translatedRoot
  t1 := Elkies28.K28Z033.datum095.translatedRoot
  t2 := Elkies28.K28Z033.datum096.translatedRoot
  exponent := Elkies28.K28Z033.datum094.exponent
  root0 := Elkies28.K28Z033.datum094.root
  root1 := Elkies28.K28Z033.datum095.root
  root2 := Elkies28.K28Z033.datum096.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147101)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80511, by decide⟩ ⟨80512, by decide⟩ ⟨80513, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147101) = [(80511, 2), (80512, 2), (80513, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum094 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum095 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum096 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum094 (mem402 Elkies28.K28Z033.datum094 hm0) ⟨80511, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum095 (mem402 Elkies28.K28Z033.datum095 hm1) ⟨80512, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum096 (mem402 Elkies28.K28Z033.datum096 hm2) ⟨80513, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147101

namespace Row147102
local instance : Fact (Nat.Prime 1028309) := ⟨Elkies28.K28Z033.datum100.prime⟩
noncomputable def split : SplitData 1028309 where
  t0 := Elkies28.K28Z033.datum100.translatedRoot
  t1 := Elkies28.K28Z033.datum101.translatedRoot
  t2 := Elkies28.K28Z033.datum102.translatedRoot
  exponent := Elkies28.K28Z033.datum100.exponent
  root0 := Elkies28.K28Z033.datum100.root
  root1 := Elkies28.K28Z033.datum101.root
  root2 := Elkies28.K28Z033.datum102.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147102)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80517, by decide⟩ ⟨80518, by decide⟩ ⟨80519, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147102) = [(80517, 2), (80518, 2), (80519, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum100 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum101 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum102 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum100 (mem402 Elkies28.K28Z033.datum100 hm0) ⟨80517, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum101 (mem402 Elkies28.K28Z033.datum101 hm1) ⟨80518, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum102 (mem402 Elkies28.K28Z033.datum102 hm2) ⟨80519, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147102

namespace Row147103
local instance : Fact (Nat.Prime 1028557) := ⟨Elkies28.K28Z033.datum111.prime⟩
noncomputable def split : SplitData 1028557 where
  t0 := Elkies28.K28Z033.datum111.translatedRoot
  t1 := Elkies28.K28Z033.datum112.translatedRoot
  t2 := Elkies28.K28Z033.datum113.translatedRoot
  exponent := Elkies28.K28Z033.datum111.exponent
  root0 := Elkies28.K28Z033.datum111.root
  root1 := Elkies28.K28Z033.datum112.root
  root2 := Elkies28.K28Z033.datum113.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147103)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80528, by decide⟩ ⟨80529, by decide⟩ ⟨80530, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147103) = [(80528, 2), (80529, 2), (80530, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum111 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum112 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum113 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum111 (mem402 Elkies28.K28Z033.datum111 hm0) ⟨80528, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum112 (mem402 Elkies28.K28Z033.datum112 hm1) ⟨80529, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum113 (mem402 Elkies28.K28Z033.datum113 hm2) ⟨80530, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147103

namespace Row147104
local instance : Fact (Nat.Prime 1028561) := ⟨Elkies28.K28Z033.datum114.prime⟩
noncomputable def split : SplitData 1028561 where
  t0 := Elkies28.K28Z033.datum114.translatedRoot
  t1 := Elkies28.K28Z033.datum115.translatedRoot
  t2 := Elkies28.K28Z033.datum116.translatedRoot
  exponent := Elkies28.K28Z033.datum114.exponent
  root0 := Elkies28.K28Z033.datum114.root
  root1 := Elkies28.K28Z033.datum115.root
  root2 := Elkies28.K28Z033.datum116.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147104)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80531, by decide⟩ ⟨80532, by decide⟩ ⟨80533, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147104) = [(80531, 2), (80532, 2), (80533, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum114 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum115 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum116 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum114 (mem402 Elkies28.K28Z033.datum114 hm0) ⟨80531, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum115 (mem402 Elkies28.K28Z033.datum115 hm1) ⟨80532, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum116 (mem402 Elkies28.K28Z033.datum116 hm2) ⟨80533, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147104

namespace Row147105
local instance : Fact (Nat.Prime 1028597) := ⟨Elkies28.K28Z033.datum119.prime⟩
noncomputable def split : SplitData 1028597 where
  t0 := Elkies28.K28Z033.datum119.translatedRoot
  t1 := Elkies28.K28Z033.datum120.translatedRoot
  t2 := Elkies28.K28Z033.datum121.translatedRoot
  exponent := Elkies28.K28Z033.datum119.exponent
  root0 := Elkies28.K28Z033.datum119.root
  root1 := Elkies28.K28Z033.datum120.root
  root2 := Elkies28.K28Z033.datum121.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147105)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80536, by decide⟩ ⟨80537, by decide⟩ ⟨80538, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147105) = [(80536, 2), (80537, 2), (80538, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum119 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum120 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum121 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum119 (mem402 Elkies28.K28Z033.datum119 hm0) ⟨80536, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum120 (mem402 Elkies28.K28Z033.datum120 hm1) ⟨80537, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum121 (mem402 Elkies28.K28Z033.datum121 hm2) ⟨80538, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147105

namespace Row147106
local instance : Fact (Nat.Prime 1028749) := ⟨Elkies28.K28Z033.datum127.prime⟩
noncomputable def split : SplitData 1028749 where
  t0 := Elkies28.K28Z033.datum127.translatedRoot
  t1 := Elkies28.K28Z033.datum128.translatedRoot
  t2 := Elkies28.K28Z033.datum129.translatedRoot
  exponent := Elkies28.K28Z033.datum127.exponent
  root0 := Elkies28.K28Z033.datum127.root
  root1 := Elkies28.K28Z033.datum128.root
  root2 := Elkies28.K28Z033.datum129.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147106)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80544, by decide⟩ ⟨80545, by decide⟩ ⟨80546, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147106) = [(80544, 2), (80545, 2), (80546, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum127 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum128 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum129 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum127 (mem402 Elkies28.K28Z033.datum127 hm0) ⟨80544, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum128 (mem402 Elkies28.K28Z033.datum128 hm1) ⟨80545, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum129 (mem402 Elkies28.K28Z033.datum129 hm2) ⟨80546, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147106

namespace Row147107
local instance : Fact (Nat.Prime 1028777) := ⟨Elkies28.K28Z033.datum132.prime⟩
noncomputable def split : SplitData 1028777 where
  t0 := Elkies28.K28Z033.datum132.translatedRoot
  t1 := Elkies28.K28Z033.datum133.translatedRoot
  t2 := Elkies28.K28Z033.datum134.translatedRoot
  exponent := Elkies28.K28Z033.datum132.exponent
  root0 := Elkies28.K28Z033.datum132.root
  root1 := Elkies28.K28Z033.datum133.root
  root2 := Elkies28.K28Z033.datum134.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147107)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80549, by decide⟩ ⟨80550, by decide⟩ ⟨80551, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147107) = [(80549, 2), (80550, 2), (80551, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum132 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum133 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum134 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum132 (mem402 Elkies28.K28Z033.datum132 hm0) ⟨80549, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum133 (mem402 Elkies28.K28Z033.datum133 hm1) ⟨80550, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum134 (mem402 Elkies28.K28Z033.datum134 hm2) ⟨80551, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147107

namespace Row147108
local instance : Fact (Nat.Prime 1028843) := ⟨Elkies28.K28Z033.datum138.prime⟩
noncomputable def split : SplitData 1028843 where
  t0 := Elkies28.K28Z033.datum138.translatedRoot
  t1 := Elkies28.K28Z033.datum139.translatedRoot
  t2 := Elkies28.K28Z033.datum140.translatedRoot
  exponent := Elkies28.K28Z033.datum138.exponent
  root0 := Elkies28.K28Z033.datum138.root
  root1 := Elkies28.K28Z033.datum139.root
  root2 := Elkies28.K28Z033.datum140.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147108)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80555, by decide⟩ ⟨80556, by decide⟩ ⟨80557, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147108) = [(80555, 2), (80556, 2), (80557, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum138 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum139 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum140 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum138 (mem402 Elkies28.K28Z033.datum138 hm0) ⟨80555, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum139 (mem402 Elkies28.K28Z033.datum139 hm1) ⟨80556, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum140 (mem402 Elkies28.K28Z033.datum140 hm2) ⟨80557, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147108

namespace Row147109
local instance : Fact (Nat.Prime 1028893) := ⟨Elkies28.K28Z033.datum141.prime⟩
noncomputable def split : SplitData 1028893 where
  t0 := Elkies28.K28Z033.datum141.translatedRoot
  t1 := Elkies28.K28Z033.datum142.translatedRoot
  t2 := Elkies28.K28Z033.datum143.translatedRoot
  exponent := Elkies28.K28Z033.datum141.exponent
  root0 := Elkies28.K28Z033.datum141.root
  root1 := Elkies28.K28Z033.datum142.root
  root2 := Elkies28.K28Z033.datum143.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147109)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80558, by decide⟩ ⟨80559, by decide⟩ ⟨80560, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147109) = [(80558, 2), (80559, 2), (80560, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum141 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum142 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum143 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum141 (mem402 Elkies28.K28Z033.datum141 hm0) ⟨80558, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum142 (mem402 Elkies28.K28Z033.datum142 hm1) ⟨80559, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum143 (mem402 Elkies28.K28Z033.datum143 hm2) ⟨80560, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147109

namespace Row147110
local instance : Fact (Nat.Prime 1028903) := ⟨Elkies28.K28Z033.datum144.prime⟩
noncomputable def split : SplitData 1028903 where
  t0 := Elkies28.K28Z033.datum144.translatedRoot
  t1 := Elkies28.K28Z033.datum145.translatedRoot
  t2 := Elkies28.K28Z033.datum146.translatedRoot
  exponent := Elkies28.K28Z033.datum144.exponent
  root0 := Elkies28.K28Z033.datum144.root
  root1 := Elkies28.K28Z033.datum145.root
  root2 := Elkies28.K28Z033.datum146.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147110)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80561, by decide⟩ ⟨80562, by decide⟩ ⟨80563, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147110) = [(80561, 2), (80562, 2), (80563, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum144 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum145 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum146 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum144 (mem402 Elkies28.K28Z033.datum144 hm0) ⟨80561, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum145 (mem402 Elkies28.K28Z033.datum145 hm1) ⟨80562, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum146 (mem402 Elkies28.K28Z033.datum146 hm2) ⟨80563, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147110

namespace Row147111
local instance : Fact (Nat.Prime 1029103) := ⟨Elkies28.K28Z033.datum154.prime⟩
noncomputable def split : SplitData 1029103 where
  t0 := Elkies28.K28Z033.datum154.translatedRoot
  t1 := Elkies28.K28Z033.datum155.translatedRoot
  t2 := Elkies28.K28Z033.datum156.translatedRoot
  exponent := Elkies28.K28Z033.datum154.exponent
  root0 := Elkies28.K28Z033.datum154.root
  root1 := Elkies28.K28Z033.datum155.root
  root2 := Elkies28.K28Z033.datum156.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147111)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80571, by decide⟩ ⟨80572, by decide⟩ ⟨80573, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147111) = [(80571, 2), (80572, 2), (80573, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum154 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum155 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum156 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum154 (mem402 Elkies28.K28Z033.datum154 hm0) ⟨80571, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum155 (mem402 Elkies28.K28Z033.datum155 hm1) ⟨80572, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum156 (mem402 Elkies28.K28Z033.datum156 hm2) ⟨80573, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147111

namespace Row147112
local instance : Fact (Nat.Prime 1029263) := ⟨Elkies28.K28Z033.datum165.prime⟩
noncomputable def split : SplitData 1029263 where
  t0 := Elkies28.K28Z033.datum165.translatedRoot
  t1 := Elkies28.K28Z033.datum166.translatedRoot
  t2 := Elkies28.K28Z033.datum167.translatedRoot
  exponent := Elkies28.K28Z033.datum165.exponent
  root0 := Elkies28.K28Z033.datum165.root
  root1 := Elkies28.K28Z033.datum166.root
  root2 := Elkies28.K28Z033.datum167.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147112)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80582, by decide⟩ ⟨80583, by decide⟩ ⟨80584, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147112) = [(80582, 2), (80583, 2), (80584, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum165 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum166 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum167 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum165 (mem402 Elkies28.K28Z033.datum165 hm0) ⟨80582, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum166 (mem402 Elkies28.K28Z033.datum166 hm1) ⟨80583, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum167 (mem402 Elkies28.K28Z033.datum167 hm2) ⟨80584, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147112

namespace Row147113
local instance : Fact (Nat.Prime 1029331) := ⟨Elkies28.K28Z033.datum170.prime⟩
noncomputable def split : SplitData 1029331 where
  t0 := Elkies28.K28Z033.datum170.translatedRoot
  t1 := Elkies28.K28Z033.datum171.translatedRoot
  t2 := Elkies28.K28Z033.datum172.translatedRoot
  exponent := Elkies28.K28Z033.datum170.exponent
  root0 := Elkies28.K28Z033.datum170.root
  root1 := Elkies28.K28Z033.datum171.root
  root2 := Elkies28.K28Z033.datum172.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147113)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80587, by decide⟩ ⟨80588, by decide⟩ ⟨80589, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147113) = [(80587, 2), (80588, 2), (80589, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum170 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum171 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum172 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum170 (mem402 Elkies28.K28Z033.datum170 hm0) ⟨80587, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum171 (mem402 Elkies28.K28Z033.datum171 hm1) ⟨80588, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum172 (mem402 Elkies28.K28Z033.datum172 hm2) ⟨80589, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147113

namespace Row147114
local instance : Fact (Nat.Prime 1029403) := ⟨Elkies28.K28Z033.datum176.prime⟩
noncomputable def split : SplitData 1029403 where
  t0 := Elkies28.K28Z033.datum176.translatedRoot
  t1 := Elkies28.K28Z033.datum177.translatedRoot
  t2 := Elkies28.K28Z033.datum178.translatedRoot
  exponent := Elkies28.K28Z033.datum176.exponent
  root0 := Elkies28.K28Z033.datum176.root
  root1 := Elkies28.K28Z033.datum177.root
  root2 := Elkies28.K28Z033.datum178.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147114)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80593, by decide⟩ ⟨80594, by decide⟩ ⟨80595, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147114) = [(80593, 2), (80594, 2), (80595, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum176 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum177 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum178 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum176 (mem402 Elkies28.K28Z033.datum176 hm0) ⟨80593, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum177 (mem402 Elkies28.K28Z033.datum177 hm1) ⟨80594, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum178 (mem402 Elkies28.K28Z033.datum178 hm2) ⟨80595, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147114

namespace Row147115
local instance : Fact (Nat.Prime 1029407) := ⟨Elkies28.K28Z033.datum179.prime⟩
noncomputable def split : SplitData 1029407 where
  t0 := Elkies28.K28Z033.datum179.translatedRoot
  t1 := Elkies28.K28Z033.datum180.translatedRoot
  t2 := Elkies28.K28Z033.datum181.translatedRoot
  exponent := Elkies28.K28Z033.datum179.exponent
  root0 := Elkies28.K28Z033.datum179.root
  root1 := Elkies28.K28Z033.datum180.root
  root2 := Elkies28.K28Z033.datum181.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147115)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80596, by decide⟩ ⟨80597, by decide⟩ ⟨80598, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147115) = [(80596, 2), (80597, 2), (80598, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum179 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum180 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum181 ∈ Elkies28.K28C402.rawData := by simp [Elkies28.K28C402.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum179 (mem402 Elkies28.K28Z033.datum179 hm0) ⟨80596, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum180 (mem402 Elkies28.K28Z033.datum180 hm1) ⟨80597, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum181 (mem402 Elkies28.K28Z033.datum181 hm2) ⟨80598, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147115

namespace Row147116
local instance : Fact (Nat.Prime 1029481) := ⟨Elkies28.K28Z033.datum185.prime⟩
noncomputable def split : SplitData 1029481 where
  t0 := Elkies28.K28Z033.datum185.translatedRoot
  t1 := Elkies28.K28Z033.datum186.translatedRoot
  t2 := Elkies28.K28Z033.datum187.translatedRoot
  exponent := Elkies28.K28Z033.datum185.exponent
  root0 := Elkies28.K28Z033.datum185.root
  root1 := Elkies28.K28Z033.datum186.root
  root2 := Elkies28.K28Z033.datum187.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147116)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80602, by decide⟩ ⟨80603, by decide⟩ ⟨80604, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147116) = [(80602, 2), (80603, 2), (80604, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum185 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum186 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum187 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum185 (mem403 Elkies28.K28Z033.datum185 hm0) ⟨80602, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum186 (mem403 Elkies28.K28Z033.datum186 hm1) ⟨80603, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum187 (mem403 Elkies28.K28Z033.datum187 hm2) ⟨80604, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147116

namespace Row147117
local instance : Fact (Nat.Prime 1029487) := ⟨Elkies28.K28Z033.datum188.prime⟩
noncomputable def split : SplitData 1029487 where
  t0 := Elkies28.K28Z033.datum188.translatedRoot
  t1 := Elkies28.K28Z033.datum189.translatedRoot
  t2 := Elkies28.K28Z033.datum190.translatedRoot
  exponent := Elkies28.K28Z033.datum188.exponent
  root0 := Elkies28.K28Z033.datum188.root
  root1 := Elkies28.K28Z033.datum189.root
  root2 := Elkies28.K28Z033.datum190.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147117)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80605, by decide⟩ ⟨80606, by decide⟩ ⟨80607, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147117) = [(80605, 2), (80606, 2), (80607, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum188 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum189 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum190 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum188 (mem403 Elkies28.K28Z033.datum188 hm0) ⟨80605, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum189 (mem403 Elkies28.K28Z033.datum189 hm1) ⟨80606, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum190 (mem403 Elkies28.K28Z033.datum190 hm2) ⟨80607, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147117

namespace Row147118
local instance : Fact (Nat.Prime 1029533) := ⟨Elkies28.K28Z033.datum192.prime⟩
noncomputable def split : SplitData 1029533 where
  t0 := Elkies28.K28Z033.datum192.translatedRoot
  t1 := Elkies28.K28Z033.datum193.translatedRoot
  t2 := Elkies28.K28Z033.datum194.translatedRoot
  exponent := Elkies28.K28Z033.datum192.exponent
  root0 := Elkies28.K28Z033.datum192.root
  root1 := Elkies28.K28Z033.datum193.root
  root2 := Elkies28.K28Z033.datum194.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147118)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80609, by decide⟩ ⟨80610, by decide⟩ ⟨80611, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147118) = [(80609, 2), (80610, 2), (80611, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum192 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum193 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum194 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum192 (mem403 Elkies28.K28Z033.datum192 hm0) ⟨80609, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum193 (mem403 Elkies28.K28Z033.datum193 hm1) ⟨80610, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum194 (mem403 Elkies28.K28Z033.datum194 hm2) ⟨80611, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147118

namespace Row147119
local instance : Fact (Nat.Prime 1029697) := ⟨Elkies28.K28Z033.datum205.prime⟩
noncomputable def split : SplitData 1029697 where
  t0 := Elkies28.K28Z033.datum205.translatedRoot
  t1 := Elkies28.K28Z033.datum206.translatedRoot
  t2 := Elkies28.K28Z033.datum207.translatedRoot
  exponent := Elkies28.K28Z033.datum205.exponent
  root0 := Elkies28.K28Z033.datum205.root
  root1 := Elkies28.K28Z033.datum206.root
  root2 := Elkies28.K28Z033.datum207.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147119)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80622, by decide⟩ ⟨80623, by decide⟩ ⟨80624, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147119) = [(80622, 2), (80623, 2), (80624, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum205 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum206 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum207 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum205 (mem403 Elkies28.K28Z033.datum205 hm0) ⟨80622, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum206 (mem403 Elkies28.K28Z033.datum206 hm1) ⟨80623, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum207 (mem403 Elkies28.K28Z033.datum207 hm2) ⟨80624, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147119

namespace Row147120
local instance : Fact (Nat.Prime 1029841) := ⟨Elkies28.K28Z033.datum212.prime⟩
noncomputable def split : SplitData 1029841 where
  t0 := Elkies28.K28Z033.datum212.translatedRoot
  t1 := Elkies28.K28Z033.datum213.translatedRoot
  t2 := Elkies28.K28Z033.datum214.translatedRoot
  exponent := Elkies28.K28Z033.datum212.exponent
  root0 := Elkies28.K28Z033.datum212.root
  root1 := Elkies28.K28Z033.datum213.root
  root2 := Elkies28.K28Z033.datum214.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147120)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80629, by decide⟩ ⟨80630, by decide⟩ ⟨80631, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147120) = [(80629, 2), (80630, 2), (80631, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum212 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum213 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum214 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum212 (mem403 Elkies28.K28Z033.datum212 hm0) ⟨80629, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum213 (mem403 Elkies28.K28Z033.datum213 hm1) ⟨80630, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum214 (mem403 Elkies28.K28Z033.datum214 hm2) ⟨80631, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147120

namespace Row147121
local instance : Fact (Nat.Prime 1029967) := ⟨Elkies28.K28Z033.datum221.prime⟩
noncomputable def split : SplitData 1029967 where
  t0 := Elkies28.K28Z033.datum221.translatedRoot
  t1 := Elkies28.K28Z033.datum222.translatedRoot
  t2 := Elkies28.K28Z033.datum223.translatedRoot
  exponent := Elkies28.K28Z033.datum221.exponent
  root0 := Elkies28.K28Z033.datum221.root
  root1 := Elkies28.K28Z033.datum222.root
  root2 := Elkies28.K28Z033.datum223.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147121)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80638, by decide⟩ ⟨80639, by decide⟩ ⟨80640, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147121) = [(80638, 2), (80639, 2), (80640, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum221 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum222 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum223 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum221 (mem403 Elkies28.K28Z033.datum221 hm0) ⟨80638, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum222 (mem403 Elkies28.K28Z033.datum222 hm1) ⟨80639, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum223 (mem403 Elkies28.K28Z033.datum223 hm2) ⟨80640, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147121

namespace Row147122
local instance : Fact (Nat.Prime 1030019) := ⟨Elkies28.K28Z033.datum224.prime⟩
noncomputable def split : SplitData 1030019 where
  t0 := Elkies28.K28Z033.datum224.translatedRoot
  t1 := Elkies28.K28Z033.datum225.translatedRoot
  t2 := Elkies28.K28Z033.datum226.translatedRoot
  exponent := Elkies28.K28Z033.datum224.exponent
  root0 := Elkies28.K28Z033.datum224.root
  root1 := Elkies28.K28Z033.datum225.root
  root2 := Elkies28.K28Z033.datum226.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147122)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80641, by decide⟩ ⟨80642, by decide⟩ ⟨80643, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147122) = [(80641, 2), (80642, 2), (80643, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum224 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum225 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum226 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum224 (mem403 Elkies28.K28Z033.datum224 hm0) ⟨80641, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum225 (mem403 Elkies28.K28Z033.datum225 hm1) ⟨80642, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum226 (mem403 Elkies28.K28Z033.datum226 hm2) ⟨80643, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147122

namespace Row147123
local instance : Fact (Nat.Prime 1030349) := ⟨Elkies28.K28Z033.datum240.prime⟩
noncomputable def split : SplitData 1030349 where
  t0 := Elkies28.K28Z033.datum240.translatedRoot
  t1 := Elkies28.K28Z033.datum241.translatedRoot
  t2 := Elkies28.K28Z033.datum242.translatedRoot
  exponent := Elkies28.K28Z033.datum240.exponent
  root0 := Elkies28.K28Z033.datum240.root
  root1 := Elkies28.K28Z033.datum241.root
  root2 := Elkies28.K28Z033.datum242.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147123)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80657, by decide⟩ ⟨80658, by decide⟩ ⟨80659, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147123) = [(80657, 2), (80658, 2), (80659, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum240 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum241 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum242 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum240 (mem403 Elkies28.K28Z033.datum240 hm0) ⟨80657, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum241 (mem403 Elkies28.K28Z033.datum241 hm1) ⟨80658, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum242 (mem403 Elkies28.K28Z033.datum242 hm2) ⟨80659, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147123

namespace Row147124
local instance : Fact (Nat.Prime 1030441) := ⟨Elkies28.K28Z033.datum248.prime⟩
noncomputable def split : SplitData 1030441 where
  t0 := Elkies28.K28Z033.datum248.translatedRoot
  t1 := Elkies28.K28Z033.datum249.translatedRoot
  t2 := Elkies28.K28Z033.datum250.translatedRoot
  exponent := Elkies28.K28Z033.datum248.exponent
  root0 := Elkies28.K28Z033.datum248.root
  root1 := Elkies28.K28Z033.datum249.root
  root2 := Elkies28.K28Z033.datum250.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147124)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80665, by decide⟩ ⟨80666, by decide⟩ ⟨80667, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147124) = [(80665, 2), (80666, 2), (80667, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum248 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum249 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum250 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum248 (mem403 Elkies28.K28Z033.datum248 hm0) ⟨80665, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum249 (mem403 Elkies28.K28Z033.datum249 hm1) ⟨80666, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum250 (mem403 Elkies28.K28Z033.datum250 hm2) ⟨80667, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147124

namespace Row147125
local instance : Fact (Nat.Prime 1030571) := ⟨Elkies28.K28Z033.datum253.prime⟩
noncomputable def split : SplitData 1030571 where
  t0 := Elkies28.K28Z033.datum253.translatedRoot
  t1 := Elkies28.K28Z033.datum254.translatedRoot
  t2 := Elkies28.K28Z033.datum255.translatedRoot
  exponent := Elkies28.K28Z033.datum253.exponent
  root0 := Elkies28.K28Z033.datum253.root
  root1 := Elkies28.K28Z033.datum254.root
  root2 := Elkies28.K28Z033.datum255.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147125)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80670, by decide⟩ ⟨80671, by decide⟩ ⟨80672, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147125) = [(80670, 2), (80671, 2), (80672, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum253 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum254 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum255 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum253 (mem403 Elkies28.K28Z033.datum253 hm0) ⟨80670, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum254 (mem403 Elkies28.K28Z033.datum254 hm1) ⟨80671, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum255 (mem403 Elkies28.K28Z033.datum255 hm2) ⟨80672, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147125

namespace Row147126
local instance : Fact (Nat.Prime 1030739) := ⟨Elkies28.K28Z033.datum262.prime⟩
noncomputable def split : SplitData 1030739 where
  t0 := Elkies28.K28Z033.datum262.translatedRoot
  t1 := Elkies28.K28Z033.datum263.translatedRoot
  t2 := Elkies28.K28Z033.datum264.translatedRoot
  exponent := Elkies28.K28Z033.datum262.exponent
  root0 := Elkies28.K28Z033.datum262.root
  root1 := Elkies28.K28Z033.datum263.root
  root2 := Elkies28.K28Z033.datum264.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147126)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80679, by decide⟩ ⟨80680, by decide⟩ ⟨80681, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147126) = [(80679, 2), (80680, 2), (80681, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum262 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum263 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum264 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum262 (mem403 Elkies28.K28Z033.datum262 hm0) ⟨80679, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum263 (mem403 Elkies28.K28Z033.datum263 hm1) ⟨80680, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum264 (mem403 Elkies28.K28Z033.datum264 hm2) ⟨80681, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147126

namespace Row147127
local instance : Fact (Nat.Prime 1030889) := ⟨Elkies28.K28Z033.datum273.prime⟩
noncomputable def split : SplitData 1030889 where
  t0 := Elkies28.K28Z033.datum273.translatedRoot
  t1 := Elkies28.K28Z033.datum274.translatedRoot
  t2 := Elkies28.K28Z033.datum275.translatedRoot
  exponent := Elkies28.K28Z033.datum273.exponent
  root0 := Elkies28.K28Z033.datum273.root
  root1 := Elkies28.K28Z033.datum274.root
  root2 := Elkies28.K28Z033.datum275.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147127)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80690, by decide⟩ ⟨80691, by decide⟩ ⟨80692, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147127) = [(80690, 2), (80691, 2), (80692, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum273 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum274 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum275 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum273 (mem403 Elkies28.K28Z033.datum273 hm0) ⟨80690, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum274 (mem403 Elkies28.K28Z033.datum274 hm1) ⟨80691, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum275 (mem403 Elkies28.K28Z033.datum275 hm2) ⟨80692, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147127

namespace Row147128
local instance : Fact (Nat.Prime 1030951) := ⟨Elkies28.K28Z033.datum278.prime⟩
noncomputable def split : SplitData 1030951 where
  t0 := Elkies28.K28Z033.datum278.translatedRoot
  t1 := Elkies28.K28Z033.datum279.translatedRoot
  t2 := Elkies28.K28Z033.datum280.translatedRoot
  exponent := Elkies28.K28Z033.datum278.exponent
  root0 := Elkies28.K28Z033.datum278.root
  root1 := Elkies28.K28Z033.datum279.root
  root2 := Elkies28.K28Z033.datum280.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147128)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80695, by decide⟩ ⟨80696, by decide⟩ ⟨80697, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147128) = [(80695, 2), (80696, 2), (80697, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum278 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum279 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum280 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum278 (mem403 Elkies28.K28Z033.datum278 hm0) ⟨80695, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum279 (mem403 Elkies28.K28Z033.datum279 hm1) ⟨80696, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum280 (mem403 Elkies28.K28Z033.datum280 hm2) ⟨80697, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147128

namespace Row147129
local instance : Fact (Nat.Prime 1031003) := ⟨Elkies28.K28Z033.datum283.prime⟩
noncomputable def split : SplitData 1031003 where
  t0 := Elkies28.K28Z033.datum283.translatedRoot
  t1 := Elkies28.K28Z033.datum284.translatedRoot
  t2 := Elkies28.K28Z033.datum285.translatedRoot
  exponent := Elkies28.K28Z033.datum283.exponent
  root0 := Elkies28.K28Z033.datum283.root
  root1 := Elkies28.K28Z033.datum284.root
  root2 := Elkies28.K28Z033.datum285.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147129)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80700, by decide⟩ ⟨80701, by decide⟩ ⟨80702, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147129) = [(80700, 2), (80701, 2), (80702, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum283 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum284 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum285 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum283 (mem403 Elkies28.K28Z033.datum283 hm0) ⟨80700, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum284 (mem403 Elkies28.K28Z033.datum284 hm1) ⟨80701, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum285 (mem403 Elkies28.K28Z033.datum285 hm2) ⟨80702, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147129

namespace Row147130
local instance : Fact (Nat.Prime 1031057) := ⟨Elkies28.K28Z033.datum287.prime⟩
noncomputable def split : SplitData 1031057 where
  t0 := Elkies28.K28Z033.datum287.translatedRoot
  t1 := Elkies28.K28Z033.datum288.translatedRoot
  t2 := Elkies28.K28Z033.datum289.translatedRoot
  exponent := Elkies28.K28Z033.datum287.exponent
  root0 := Elkies28.K28Z033.datum287.root
  root1 := Elkies28.K28Z033.datum288.root
  root2 := Elkies28.K28Z033.datum289.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147130)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80704, by decide⟩ ⟨80705, by decide⟩ ⟨80706, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147130) = [(80704, 2), (80705, 2), (80706, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum287 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum288 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum289 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum287 (mem403 Elkies28.K28Z033.datum287 hm0) ⟨80704, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum288 (mem403 Elkies28.K28Z033.datum288 hm1) ⟨80705, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum289 (mem403 Elkies28.K28Z033.datum289 hm2) ⟨80706, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147130

namespace Row147131
local instance : Fact (Nat.Prime 1031119) := ⟨Elkies28.K28Z033.datum292.prime⟩
noncomputable def split : SplitData 1031119 where
  t0 := Elkies28.K28Z033.datum292.translatedRoot
  t1 := Elkies28.K28Z033.datum293.translatedRoot
  t2 := Elkies28.K28Z033.datum294.translatedRoot
  exponent := Elkies28.K28Z033.datum292.exponent
  root0 := Elkies28.K28Z033.datum292.root
  root1 := Elkies28.K28Z033.datum293.root
  root2 := Elkies28.K28Z033.datum294.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147131)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80709, by decide⟩ ⟨80710, by decide⟩ ⟨80711, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147131) = [(80709, 2), (80710, 2), (80711, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum292 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum293 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum294 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum292 (mem403 Elkies28.K28Z033.datum292 hm0) ⟨80709, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum293 (mem403 Elkies28.K28Z033.datum293 hm1) ⟨80710, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum294 (mem403 Elkies28.K28Z033.datum294 hm2) ⟨80711, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147131

namespace Row147132
local instance : Fact (Nat.Prime 1031161) := ⟨Elkies28.K28Z033.datum295.prime⟩
noncomputable def split : SplitData 1031161 where
  t0 := Elkies28.K28Z033.datum295.translatedRoot
  t1 := Elkies28.K28Z033.datum296.translatedRoot
  t2 := Elkies28.K28Z033.datum297.translatedRoot
  exponent := Elkies28.K28Z033.datum295.exponent
  root0 := Elkies28.K28Z033.datum295.root
  root1 := Elkies28.K28Z033.datum296.root
  root2 := Elkies28.K28Z033.datum297.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147132)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80712, by decide⟩ ⟨80713, by decide⟩ ⟨80714, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147132) = [(80712, 2), (80713, 2), (80714, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum295 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum296 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum297 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum295 (mem403 Elkies28.K28Z033.datum295 hm0) ⟨80712, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum296 (mem403 Elkies28.K28Z033.datum296 hm1) ⟨80713, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum297 (mem403 Elkies28.K28Z033.datum297 hm2) ⟨80714, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147132

namespace Row147133
local instance : Fact (Nat.Prime 1031231) := ⟨Elkies28.K28Z033.datum298.prime⟩
noncomputable def split : SplitData 1031231 where
  t0 := Elkies28.K28Z033.datum298.translatedRoot
  t1 := Elkies28.K28Z033.datum299.translatedRoot
  t2 := Elkies28.K28Z033.datum300.translatedRoot
  exponent := Elkies28.K28Z033.datum298.exponent
  root0 := Elkies28.K28Z033.datum298.root
  root1 := Elkies28.K28Z033.datum299.root
  root2 := Elkies28.K28Z033.datum300.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147133)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80715, by decide⟩ ⟨80716, by decide⟩ ⟨80717, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147133) = [(80715, 2), (80716, 2), (80717, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum298 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum299 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum300 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum298 (mem403 Elkies28.K28Z033.datum298 hm0) ⟨80715, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum299 (mem403 Elkies28.K28Z033.datum299 hm1) ⟨80716, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum300 (mem403 Elkies28.K28Z033.datum300 hm2) ⟨80717, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147133

namespace Row147134
local instance : Fact (Nat.Prime 1031399) := ⟨Elkies28.K28Z033.datum306.prime⟩
noncomputable def split : SplitData 1031399 where
  t0 := Elkies28.K28Z033.datum306.translatedRoot
  t1 := Elkies28.K28Z033.datum307.translatedRoot
  t2 := Elkies28.K28Z033.datum308.translatedRoot
  exponent := Elkies28.K28Z033.datum306.exponent
  root0 := Elkies28.K28Z033.datum306.root
  root1 := Elkies28.K28Z033.datum307.root
  root2 := Elkies28.K28Z033.datum308.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147134)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80723, by decide⟩ ⟨80724, by decide⟩ ⟨80725, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147134) = [(80723, 2), (80724, 2), (80725, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum306 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum307 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum308 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum306 (mem403 Elkies28.K28Z033.datum306 hm0) ⟨80723, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum307 (mem403 Elkies28.K28Z033.datum307 hm1) ⟨80724, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum308 (mem403 Elkies28.K28Z033.datum308 hm2) ⟨80725, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147134

namespace Row147135
local instance : Fact (Nat.Prime 1031531) := ⟨Elkies28.K28Z033.datum315.prime⟩
noncomputable def split : SplitData 1031531 where
  t0 := Elkies28.K28Z033.datum315.translatedRoot
  t1 := Elkies28.K28Z033.datum316.translatedRoot
  t2 := Elkies28.K28Z033.datum317.translatedRoot
  exponent := Elkies28.K28Z033.datum315.exponent
  root0 := Elkies28.K28Z033.datum315.root
  root1 := Elkies28.K28Z033.datum316.root
  root2 := Elkies28.K28Z033.datum317.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147135)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80732, by decide⟩ ⟨80733, by decide⟩ ⟨80734, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147135) = [(80732, 2), (80733, 2), (80734, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum315 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum316 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum317 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum315 (mem403 Elkies28.K28Z033.datum315 hm0) ⟨80732, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum316 (mem403 Elkies28.K28Z033.datum316 hm1) ⟨80733, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum317 (mem403 Elkies28.K28Z033.datum317 hm2) ⟨80734, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147135

namespace Row147136
local instance : Fact (Nat.Prime 1031813) := ⟨Elkies28.K28Z033.datum331.prime⟩
noncomputable def split : SplitData 1031813 where
  t0 := Elkies28.K28Z033.datum331.translatedRoot
  t1 := Elkies28.K28Z033.datum332.translatedRoot
  t2 := Elkies28.K28Z033.datum333.translatedRoot
  exponent := Elkies28.K28Z033.datum331.exponent
  root0 := Elkies28.K28Z033.datum331.root
  root1 := Elkies28.K28Z033.datum332.root
  root2 := Elkies28.K28Z033.datum333.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147136)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80748, by decide⟩ ⟨80749, by decide⟩ ⟨80750, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147136) = [(80748, 2), (80749, 2), (80750, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum331 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum332 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum333 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum331 (mem403 Elkies28.K28Z033.datum331 hm0) ⟨80748, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum332 (mem403 Elkies28.K28Z033.datum332 hm1) ⟨80749, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum333 (mem403 Elkies28.K28Z033.datum333 hm2) ⟨80750, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147136

namespace Row147137
local instance : Fact (Nat.Prime 1031869) := ⟨Elkies28.K28Z033.datum336.prime⟩
noncomputable def split : SplitData 1031869 where
  t0 := Elkies28.K28Z033.datum336.translatedRoot
  t1 := Elkies28.K28Z033.datum337.translatedRoot
  t2 := Elkies28.K28Z033.datum338.translatedRoot
  exponent := Elkies28.K28Z033.datum336.exponent
  root0 := Elkies28.K28Z033.datum336.root
  root1 := Elkies28.K28Z033.datum337.root
  root2 := Elkies28.K28Z033.datum338.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147137)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80753, by decide⟩ ⟨80754, by decide⟩ ⟨80755, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147137) = [(80753, 2), (80754, 2), (80755, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum336 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum337 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum338 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum336 (mem403 Elkies28.K28Z033.datum336 hm0) ⟨80753, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum337 (mem403 Elkies28.K28Z033.datum337 hm1) ⟨80754, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum338 (mem403 Elkies28.K28Z033.datum338 hm2) ⟨80755, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147137

namespace Row147138
local instance : Fact (Nat.Prime 1031999) := ⟨Elkies28.K28Z033.datum340.prime⟩
noncomputable def split : SplitData 1031999 where
  t0 := Elkies28.K28Z033.datum340.translatedRoot
  t1 := Elkies28.K28Z033.datum341.translatedRoot
  t2 := Elkies28.K28Z033.datum342.translatedRoot
  exponent := Elkies28.K28Z033.datum340.exponent
  root0 := Elkies28.K28Z033.datum340.root
  root1 := Elkies28.K28Z033.datum341.root
  root2 := Elkies28.K28Z033.datum342.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147138)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80757, by decide⟩ ⟨80758, by decide⟩ ⟨80759, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147138) = [(80757, 2), (80758, 2), (80759, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum340 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum341 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum342 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum340 (mem403 Elkies28.K28Z033.datum340 hm0) ⟨80757, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum341 (mem403 Elkies28.K28Z033.datum341 hm1) ⟨80758, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum342 (mem403 Elkies28.K28Z033.datum342 hm2) ⟨80759, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147138

namespace Row147139
local instance : Fact (Nat.Prime 1032049) := ⟨Elkies28.K28Z033.datum345.prime⟩
noncomputable def split : SplitData 1032049 where
  t0 := Elkies28.K28Z033.datum345.translatedRoot
  t1 := Elkies28.K28Z033.datum346.translatedRoot
  t2 := Elkies28.K28Z033.datum347.translatedRoot
  exponent := Elkies28.K28Z033.datum345.exponent
  root0 := Elkies28.K28Z033.datum345.root
  root1 := Elkies28.K28Z033.datum346.root
  root2 := Elkies28.K28Z033.datum347.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147139)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80762, by decide⟩ ⟨80763, by decide⟩ ⟨80764, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147139) = [(80762, 2), (80763, 2), (80764, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum345 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum346 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum347 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum345 (mem403 Elkies28.K28Z033.datum345 hm0) ⟨80762, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum346 (mem403 Elkies28.K28Z033.datum346 hm1) ⟨80763, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum347 (mem403 Elkies28.K28Z033.datum347 hm2) ⟨80764, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147139

namespace Row147140
local instance : Fact (Nat.Prime 1032131) := ⟨Elkies28.K28Z033.datum350.prime⟩
noncomputable def split : SplitData 1032131 where
  t0 := Elkies28.K28Z033.datum350.translatedRoot
  t1 := Elkies28.K28Z033.datum351.translatedRoot
  t2 := Elkies28.K28Z033.datum352.translatedRoot
  exponent := Elkies28.K28Z033.datum350.exponent
  root0 := Elkies28.K28Z033.datum350.root
  root1 := Elkies28.K28Z033.datum351.root
  root2 := Elkies28.K28Z033.datum352.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147140)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80767, by decide⟩ ⟨80768, by decide⟩ ⟨80769, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147140) = [(80767, 2), (80768, 2), (80769, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum350 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum351 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum352 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum350 (mem403 Elkies28.K28Z033.datum350 hm0) ⟨80767, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum351 (mem403 Elkies28.K28Z033.datum351 hm1) ⟨80768, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum352 (mem403 Elkies28.K28Z033.datum352 hm2) ⟨80769, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147140

namespace Row147141
local instance : Fact (Nat.Prime 1032221) := ⟨Elkies28.K28Z033.datum354.prime⟩
noncomputable def split : SplitData 1032221 where
  t0 := Elkies28.K28Z033.datum354.translatedRoot
  t1 := Elkies28.K28Z033.datum355.translatedRoot
  t2 := Elkies28.K28Z033.datum356.translatedRoot
  exponent := Elkies28.K28Z033.datum354.exponent
  root0 := Elkies28.K28Z033.datum354.root
  root1 := Elkies28.K28Z033.datum355.root
  root2 := Elkies28.K28Z033.datum356.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147141)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80771, by decide⟩ ⟨80772, by decide⟩ ⟨80773, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147141) = [(80771, 2), (80772, 2), (80773, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum354 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum355 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum356 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum354 (mem403 Elkies28.K28Z033.datum354 hm0) ⟨80771, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum355 (mem403 Elkies28.K28Z033.datum355 hm1) ⟨80772, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum356 (mem403 Elkies28.K28Z033.datum356 hm2) ⟨80773, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147141

namespace Row147142
local instance : Fact (Nat.Prime 1032349) := ⟨Elkies28.K28Z033.datum361.prime⟩
noncomputable def split : SplitData 1032349 where
  t0 := Elkies28.K28Z033.datum361.translatedRoot
  t1 := Elkies28.K28Z033.datum362.translatedRoot
  t2 := Elkies28.K28Z033.datum363.translatedRoot
  exponent := Elkies28.K28Z033.datum361.exponent
  root0 := Elkies28.K28Z033.datum361.root
  root1 := Elkies28.K28Z033.datum362.root
  root2 := Elkies28.K28Z033.datum363.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147142)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80778, by decide⟩ ⟨80779, by decide⟩ ⟨80780, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147142) = [(80778, 2), (80779, 2), (80780, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum361 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum362 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum363 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum361 (mem403 Elkies28.K28Z033.datum361 hm0) ⟨80778, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum362 (mem403 Elkies28.K28Z033.datum362 hm1) ⟨80779, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum363 (mem403 Elkies28.K28Z033.datum363 hm2) ⟨80780, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147142

namespace Row147143
local instance : Fact (Nat.Prime 1032391) := ⟨Elkies28.K28Z033.datum365.prime⟩
noncomputable def split : SplitData 1032391 where
  t0 := Elkies28.K28Z033.datum365.translatedRoot
  t1 := Elkies28.K28Z033.datum366.translatedRoot
  t2 := Elkies28.K28Z033.datum367.translatedRoot
  exponent := Elkies28.K28Z033.datum365.exponent
  root0 := Elkies28.K28Z033.datum365.root
  root1 := Elkies28.K28Z033.datum366.root
  root2 := Elkies28.K28Z033.datum367.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147143)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80782, by decide⟩ ⟨80783, by decide⟩ ⟨80784, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147143) = [(80782, 2), (80783, 2), (80784, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum365 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum366 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum367 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum365 (mem403 Elkies28.K28Z033.datum365 hm0) ⟨80782, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum366 (mem403 Elkies28.K28Z033.datum366 hm1) ⟨80783, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum367 (mem403 Elkies28.K28Z033.datum367 hm2) ⟨80784, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147143

namespace Row147144
local instance : Fact (Nat.Prime 1032397) := ⟨Elkies28.K28Z033.datum368.prime⟩
noncomputable def split : SplitData 1032397 where
  t0 := Elkies28.K28Z033.datum368.translatedRoot
  t1 := Elkies28.K28Z033.datum369.translatedRoot
  t2 := Elkies28.K28Z033.datum370.translatedRoot
  exponent := Elkies28.K28Z033.datum368.exponent
  root0 := Elkies28.K28Z033.datum368.root
  root1 := Elkies28.K28Z033.datum369.root
  root2 := Elkies28.K28Z033.datum370.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147144)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80785, by decide⟩ ⟨80786, by decide⟩ ⟨80787, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147144) = [(80785, 2), (80786, 2), (80787, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum368 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum369 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum370 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum368 (mem403 Elkies28.K28Z033.datum368 hm0) ⟨80785, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum369 (mem403 Elkies28.K28Z033.datum369 hm1) ⟨80786, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum370 (mem403 Elkies28.K28Z033.datum370 hm2) ⟨80787, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147144

namespace Row147145
local instance : Fact (Nat.Prime 1032583) := ⟨Elkies28.K28Z033.datum380.prime⟩
noncomputable def split : SplitData 1032583 where
  t0 := Elkies28.K28Z033.datum380.translatedRoot
  t1 := Elkies28.K28Z033.datum381.translatedRoot
  t2 := Elkies28.K28Z033.datum382.translatedRoot
  exponent := Elkies28.K28Z033.datum380.exponent
  root0 := Elkies28.K28Z033.datum380.root
  root1 := Elkies28.K28Z033.datum381.root
  root2 := Elkies28.K28Z033.datum382.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147145)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80797, by decide⟩ ⟨80798, by decide⟩ ⟨80799, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147145) = [(80797, 2), (80798, 2), (80799, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum380 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum381 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum382 ∈ Elkies28.K28C403.rawData := by simp [Elkies28.K28C403.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum380 (mem403 Elkies28.K28Z033.datum380 hm0) ⟨80797, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum381 (mem403 Elkies28.K28Z033.datum381 hm1) ⟨80798, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum382 (mem403 Elkies28.K28Z033.datum382 hm2) ⟨80799, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147145

namespace Row147146
local instance : Fact (Nat.Prime 1032607) := ⟨Elkies28.K28Z033.datum383.prime⟩
noncomputable def split : SplitData 1032607 where
  t0 := Elkies28.K28Z033.datum383.translatedRoot
  t1 := Elkies28.K28Z033.datum384.translatedRoot
  t2 := Elkies28.K28Z033.datum385.translatedRoot
  exponent := Elkies28.K28Z033.datum383.exponent
  root0 := Elkies28.K28Z033.datum383.root
  root1 := Elkies28.K28Z033.datum384.root
  root2 := Elkies28.K28Z033.datum385.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147146)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80800, by decide⟩ ⟨80801, by decide⟩ ⟨80802, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147146) = [(80800, 2), (80801, 2), (80802, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum383 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum384 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum385 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum383 (mem404 Elkies28.K28Z033.datum383 hm0) ⟨80800, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum384 (mem404 Elkies28.K28Z033.datum384 hm1) ⟨80801, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum385 (mem404 Elkies28.K28Z033.datum385 hm2) ⟨80802, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147146

namespace Row147147
local instance : Fact (Nat.Prime 1032617) := ⟨Elkies28.K28Z033.datum386.prime⟩
noncomputable def split : SplitData 1032617 where
  t0 := Elkies28.K28Z033.datum386.translatedRoot
  t1 := Elkies28.K28Z033.datum387.translatedRoot
  t2 := Elkies28.K28Z033.datum388.translatedRoot
  exponent := Elkies28.K28Z033.datum386.exponent
  root0 := Elkies28.K28Z033.datum386.root
  root1 := Elkies28.K28Z033.datum387.root
  root2 := Elkies28.K28Z033.datum388.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147147)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80803, by decide⟩ ⟨80804, by decide⟩ ⟨80805, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147147) = [(80803, 2), (80804, 2), (80805, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum386 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum387 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum388 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum386 (mem404 Elkies28.K28Z033.datum386 hm0) ⟨80803, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum387 (mem404 Elkies28.K28Z033.datum387 hm1) ⟨80804, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum388 (mem404 Elkies28.K28Z033.datum388 hm2) ⟨80805, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147147

def part000 : List (Fin 149155) := [rowFin 147048, rowFin 147049, rowFin 147050, rowFin 147051, rowFin 147052, rowFin 147053, rowFin 147054, rowFin 147055, rowFin 147056, rowFin 147057]

def part001 : List (Fin 149155) := [rowFin 147058, rowFin 147059, rowFin 147060, rowFin 147061, rowFin 147062, rowFin 147063, rowFin 147064, rowFin 147065, rowFin 147066, rowFin 147067]

def part002 : List (Fin 149155) := [rowFin 147068, rowFin 147069, rowFin 147070, rowFin 147071, rowFin 147072, rowFin 147073, rowFin 147074, rowFin 147075, rowFin 147076, rowFin 147077]

def part003 : List (Fin 149155) := [rowFin 147078, rowFin 147079, rowFin 147080, rowFin 147081, rowFin 147082, rowFin 147083, rowFin 147084, rowFin 147085, rowFin 147086, rowFin 147087]

def part004 : List (Fin 149155) := [rowFin 147088, rowFin 147089, rowFin 147090, rowFin 147091, rowFin 147092, rowFin 147093, rowFin 147094, rowFin 147095, rowFin 147096, rowFin 147097]

def part005 : List (Fin 149155) := [rowFin 147098, rowFin 147099, rowFin 147100, rowFin 147101, rowFin 147102, rowFin 147103, rowFin 147104, rowFin 147105, rowFin 147106, rowFin 147107]

def part006 : List (Fin 149155) := [rowFin 147108, rowFin 147109, rowFin 147110, rowFin 147111, rowFin 147112, rowFin 147113, rowFin 147114, rowFin 147115, rowFin 147116, rowFin 147117]

def part007 : List (Fin 149155) := [rowFin 147118, rowFin 147119, rowFin 147120, rowFin 147121, rowFin 147122, rowFin 147123, rowFin 147124, rowFin 147125, rowFin 147126, rowFin 147127]

def part008 : List (Fin 149155) := [rowFin 147128, rowFin 147129, rowFin 147130, rowFin 147131, rowFin 147132, rowFin 147133, rowFin 147134, rowFin 147135, rowFin 147136, rowFin 147137]

def part009 : List (Fin 149155) := [rowFin 147138, rowFin 147139, rowFin 147140, rowFin 147141, rowFin 147142, rowFin 147143, rowFin 147144, rowFin 147145, rowFin 147146, rowFin 147147]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147048.done (And.intro Row147049.done (And.intro Row147050.done (And.intro Row147051.done (And.intro Row147052.done (And.intro Row147053.done (And.intro Row147054.done (And.intro Row147055.done (And.intro Row147056.done (Row147057.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147058.done (And.intro Row147059.done (And.intro Row147060.done (And.intro Row147061.done (And.intro Row147062.done (And.intro Row147063.done (And.intro Row147064.done (And.intro Row147065.done (And.intro Row147066.done (Row147067.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147068.done (And.intro Row147069.done (And.intro Row147070.done (And.intro Row147071.done (And.intro Row147072.done (And.intro Row147073.done (And.intro Row147074.done (And.intro Row147075.done (And.intro Row147076.done (Row147077.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147078.done (And.intro Row147079.done (And.intro Row147080.done (And.intro Row147081.done (And.intro Row147082.done (And.intro Row147083.done (And.intro Row147084.done (And.intro Row147085.done (And.intro Row147086.done (Row147087.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147088.done (And.intro Row147089.done (And.intro Row147090.done (And.intro Row147091.done (And.intro Row147092.done (And.intro Row147093.done (And.intro Row147094.done (And.intro Row147095.done (And.intro Row147096.done (Row147097.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147098.done (And.intro Row147099.done (And.intro Row147100.done (And.intro Row147101.done (And.intro Row147102.done (And.intro Row147103.done (And.intro Row147104.done (And.intro Row147105.done (And.intro Row147106.done (Row147107.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147108.done (And.intro Row147109.done (And.intro Row147110.done (And.intro Row147111.done (And.intro Row147112.done (And.intro Row147113.done (And.intro Row147114.done (And.intro Row147115.done (And.intro Row147116.done (Row147117.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147118.done (And.intro Row147119.done (And.intro Row147120.done (And.intro Row147121.done (And.intro Row147122.done (And.intro Row147123.done (And.intro Row147124.done (And.intro Row147125.done (And.intro Row147126.done (Row147127.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147128.done (And.intro Row147129.done (And.intro Row147130.done (And.intro Row147131.done (And.intro Row147132.done (And.intro Row147133.done (And.intro Row147134.done (And.intro Row147135.done (And.intro Row147136.done (Row147137.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147138.done (And.intro Row147139.done (And.intro Row147140.done (And.intro Row147141.done (And.intro Row147142.done (And.intro Row147143.done (And.intro Row147144.done (And.intro Row147145.done (And.intro Row147146.done (Row147147.done)))))))))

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
end Elkies28.ScalarShards.G135
