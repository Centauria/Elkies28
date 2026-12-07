import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Z021

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G115
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem342 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C342.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N005.rawData,
    Elkies28.K28T00N042.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr h))))))))))))))

private lemma mem343 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C343.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N005.rawData,
    Elkies28.K28T00N042.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr h)))))))))))))

private lemma mem344 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C344.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N005.rawData,
    Elkies28.K28T00N043.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))))))))))))))

private lemma mem345 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C345.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N005.rawData,
    Elkies28.K28T00N043.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))

namespace Row145048
local instance : Fact (Nat.Prime 863689) := ⟨Elkies28.K28Z021.datum014.prime⟩
noncomputable def split : SplitData 863689 where
  t0 := Elkies28.K28Z021.datum014.translatedRoot
  t1 := Elkies28.K28Z021.datum015.translatedRoot
  t2 := Elkies28.K28Z021.datum016.translatedRoot
  exponent := Elkies28.K28Z021.datum014.exponent
  root0 := Elkies28.K28Z021.datum014.root
  root1 := Elkies28.K28Z021.datum015.root
  root2 := Elkies28.K28Z021.datum016.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145048)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68431, by decide⟩ ⟨68432, by decide⟩ ⟨68433, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145048) = [(68431, 2), (68432, 2), (68433, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum014 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum015 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum016 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum014 (mem342 Elkies28.K28Z021.datum014 hm0) ⟨68431, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum015 (mem342 Elkies28.K28Z021.datum015 hm1) ⟨68432, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum016 (mem342 Elkies28.K28Z021.datum016 hm2) ⟨68433, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145048

namespace Row145049
local instance : Fact (Nat.Prime 863771) := ⟨Elkies28.K28Z021.datum019.prime⟩
noncomputable def split : SplitData 863771 where
  t0 := Elkies28.K28Z021.datum019.translatedRoot
  t1 := Elkies28.K28Z021.datum020.translatedRoot
  t2 := Elkies28.K28Z021.datum021.translatedRoot
  exponent := Elkies28.K28Z021.datum019.exponent
  root0 := Elkies28.K28Z021.datum019.root
  root1 := Elkies28.K28Z021.datum020.root
  root2 := Elkies28.K28Z021.datum021.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145049)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68436, by decide⟩ ⟨68437, by decide⟩ ⟨68438, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145049) = [(68436, 2), (68437, 2), (68438, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum019 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum020 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum021 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum019 (mem342 Elkies28.K28Z021.datum019 hm0) ⟨68436, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum020 (mem342 Elkies28.K28Z021.datum020 hm1) ⟨68437, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum021 (mem342 Elkies28.K28Z021.datum021 hm2) ⟨68438, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145049

namespace Row145050
local instance : Fact (Nat.Prime 863833) := ⟨Elkies28.K28Z021.datum025.prime⟩
noncomputable def split : SplitData 863833 where
  t0 := Elkies28.K28Z021.datum025.translatedRoot
  t1 := Elkies28.K28Z021.datum026.translatedRoot
  t2 := Elkies28.K28Z021.datum027.translatedRoot
  exponent := Elkies28.K28Z021.datum025.exponent
  root0 := Elkies28.K28Z021.datum025.root
  root1 := Elkies28.K28Z021.datum026.root
  root2 := Elkies28.K28Z021.datum027.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145050)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68442, by decide⟩ ⟨68443, by decide⟩ ⟨68444, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145050) = [(68442, 2), (68443, 2), (68444, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum025 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum026 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum027 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum025 (mem342 Elkies28.K28Z021.datum025 hm0) ⟨68442, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum026 (mem342 Elkies28.K28Z021.datum026 hm1) ⟨68443, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum027 (mem342 Elkies28.K28Z021.datum027 hm2) ⟨68444, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145050

namespace Row145051
local instance : Fact (Nat.Prime 863909) := ⟨Elkies28.K28Z021.datum033.prime⟩
noncomputable def split : SplitData 863909 where
  t0 := Elkies28.K28Z021.datum033.translatedRoot
  t1 := Elkies28.K28Z021.datum034.translatedRoot
  t2 := Elkies28.K28Z021.datum035.translatedRoot
  exponent := Elkies28.K28Z021.datum033.exponent
  root0 := Elkies28.K28Z021.datum033.root
  root1 := Elkies28.K28Z021.datum034.root
  root2 := Elkies28.K28Z021.datum035.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145051)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68450, by decide⟩ ⟨68451, by decide⟩ ⟨68452, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145051) = [(68450, 2), (68451, 2), (68452, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum033 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum034 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum035 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum033 (mem342 Elkies28.K28Z021.datum033 hm0) ⟨68450, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum034 (mem342 Elkies28.K28Z021.datum034 hm1) ⟨68451, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum035 (mem342 Elkies28.K28Z021.datum035 hm2) ⟨68452, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145051

namespace Row145052
local instance : Fact (Nat.Prime 863959) := ⟨Elkies28.K28Z021.datum038.prime⟩
noncomputable def split : SplitData 863959 where
  t0 := Elkies28.K28Z021.datum038.translatedRoot
  t1 := Elkies28.K28Z021.datum039.translatedRoot
  t2 := Elkies28.K28Z021.datum040.translatedRoot
  exponent := Elkies28.K28Z021.datum038.exponent
  root0 := Elkies28.K28Z021.datum038.root
  root1 := Elkies28.K28Z021.datum039.root
  root2 := Elkies28.K28Z021.datum040.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145052)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68455, by decide⟩ ⟨68456, by decide⟩ ⟨68457, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145052) = [(68455, 2), (68456, 2), (68457, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum038 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum039 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum040 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum038 (mem342 Elkies28.K28Z021.datum038 hm0) ⟨68455, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum039 (mem342 Elkies28.K28Z021.datum039 hm1) ⟨68456, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum040 (mem342 Elkies28.K28Z021.datum040 hm2) ⟨68457, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145052

namespace Row145053
local instance : Fact (Nat.Prime 863983) := ⟨Elkies28.K28Z021.datum041.prime⟩
noncomputable def split : SplitData 863983 where
  t0 := Elkies28.K28Z021.datum041.translatedRoot
  t1 := Elkies28.K28Z021.datum042.translatedRoot
  t2 := Elkies28.K28Z021.datum043.translatedRoot
  exponent := Elkies28.K28Z021.datum041.exponent
  root0 := Elkies28.K28Z021.datum041.root
  root1 := Elkies28.K28Z021.datum042.root
  root2 := Elkies28.K28Z021.datum043.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145053)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68458, by decide⟩ ⟨68459, by decide⟩ ⟨68460, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145053) = [(68458, 2), (68459, 2), (68460, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum041 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum042 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum043 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum041 (mem342 Elkies28.K28Z021.datum041 hm0) ⟨68458, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum042 (mem342 Elkies28.K28Z021.datum042 hm1) ⟨68459, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum043 (mem342 Elkies28.K28Z021.datum043 hm2) ⟨68460, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145053

namespace Row145054
local instance : Fact (Nat.Prime 864047) := ⟨Elkies28.K28Z021.datum047.prime⟩
noncomputable def split : SplitData 864047 where
  t0 := Elkies28.K28Z021.datum047.translatedRoot
  t1 := Elkies28.K28Z021.datum048.translatedRoot
  t2 := Elkies28.K28Z021.datum049.translatedRoot
  exponent := Elkies28.K28Z021.datum047.exponent
  root0 := Elkies28.K28Z021.datum047.root
  root1 := Elkies28.K28Z021.datum048.root
  root2 := Elkies28.K28Z021.datum049.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145054)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68464, by decide⟩ ⟨68465, by decide⟩ ⟨68466, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145054) = [(68464, 2), (68465, 2), (68466, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum047 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum048 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum049 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum047 (mem342 Elkies28.K28Z021.datum047 hm0) ⟨68464, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum048 (mem342 Elkies28.K28Z021.datum048 hm1) ⟨68465, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum049 (mem342 Elkies28.K28Z021.datum049 hm2) ⟨68466, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145054

namespace Row145055
local instance : Fact (Nat.Prime 864049) := ⟨Elkies28.K28Z021.datum050.prime⟩
noncomputable def split : SplitData 864049 where
  t0 := Elkies28.K28Z021.datum050.translatedRoot
  t1 := Elkies28.K28Z021.datum051.translatedRoot
  t2 := Elkies28.K28Z021.datum052.translatedRoot
  exponent := Elkies28.K28Z021.datum050.exponent
  root0 := Elkies28.K28Z021.datum050.root
  root1 := Elkies28.K28Z021.datum051.root
  root2 := Elkies28.K28Z021.datum052.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145055)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68467, by decide⟩ ⟨68468, by decide⟩ ⟨68469, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145055) = [(68467, 2), (68468, 2), (68469, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum050 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum051 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum052 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum050 (mem342 Elkies28.K28Z021.datum050 hm0) ⟨68467, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum051 (mem342 Elkies28.K28Z021.datum051 hm1) ⟨68468, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum052 (mem342 Elkies28.K28Z021.datum052 hm2) ⟨68469, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145055

namespace Row145056
local instance : Fact (Nat.Prime 864131) := ⟨Elkies28.K28Z021.datum060.prime⟩
noncomputable def split : SplitData 864131 where
  t0 := Elkies28.K28Z021.datum060.translatedRoot
  t1 := Elkies28.K28Z021.datum061.translatedRoot
  t2 := Elkies28.K28Z021.datum062.translatedRoot
  exponent := Elkies28.K28Z021.datum060.exponent
  root0 := Elkies28.K28Z021.datum060.root
  root1 := Elkies28.K28Z021.datum061.root
  root2 := Elkies28.K28Z021.datum062.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145056)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68477, by decide⟩ ⟨68478, by decide⟩ ⟨68479, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145056) = [(68477, 2), (68478, 2), (68479, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum060 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum061 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum062 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum060 (mem342 Elkies28.K28Z021.datum060 hm0) ⟨68477, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum061 (mem342 Elkies28.K28Z021.datum061 hm1) ⟨68478, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum062 (mem342 Elkies28.K28Z021.datum062 hm2) ⟨68479, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145056

namespace Row145057
local instance : Fact (Nat.Prime 864379) := ⟨Elkies28.K28Z021.datum079.prime⟩
noncomputable def split : SplitData 864379 where
  t0 := Elkies28.K28Z021.datum079.translatedRoot
  t1 := Elkies28.K28Z021.datum080.translatedRoot
  t2 := Elkies28.K28Z021.datum081.translatedRoot
  exponent := Elkies28.K28Z021.datum079.exponent
  root0 := Elkies28.K28Z021.datum079.root
  root1 := Elkies28.K28Z021.datum080.root
  root2 := Elkies28.K28Z021.datum081.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145057)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68496, by decide⟩ ⟨68497, by decide⟩ ⟨68498, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145057) = [(68496, 2), (68497, 2), (68498, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum079 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum080 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum081 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum079 (mem342 Elkies28.K28Z021.datum079 hm0) ⟨68496, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum080 (mem342 Elkies28.K28Z021.datum080 hm1) ⟨68497, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum081 (mem342 Elkies28.K28Z021.datum081 hm2) ⟨68498, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145057

namespace Row145058
local instance : Fact (Nat.Prime 864691) := ⟨Elkies28.K28Z021.datum094.prime⟩
noncomputable def split : SplitData 864691 where
  t0 := Elkies28.K28Z021.datum094.translatedRoot
  t1 := Elkies28.K28Z021.datum095.translatedRoot
  t2 := Elkies28.K28Z021.datum096.translatedRoot
  exponent := Elkies28.K28Z021.datum094.exponent
  root0 := Elkies28.K28Z021.datum094.root
  root1 := Elkies28.K28Z021.datum095.root
  root2 := Elkies28.K28Z021.datum096.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145058)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68511, by decide⟩ ⟨68512, by decide⟩ ⟨68513, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145058) = [(68511, 2), (68512, 2), (68513, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum094 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum095 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum096 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum094 (mem342 Elkies28.K28Z021.datum094 hm0) ⟨68511, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum095 (mem342 Elkies28.K28Z021.datum095 hm1) ⟨68512, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum096 (mem342 Elkies28.K28Z021.datum096 hm2) ⟨68513, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145058

namespace Row145059
local instance : Fact (Nat.Prime 864707) := ⟨Elkies28.K28Z021.datum097.prime⟩
noncomputable def split : SplitData 864707 where
  t0 := Elkies28.K28Z021.datum097.translatedRoot
  t1 := Elkies28.K28Z021.datum098.translatedRoot
  t2 := Elkies28.K28Z021.datum099.translatedRoot
  exponent := Elkies28.K28Z021.datum097.exponent
  root0 := Elkies28.K28Z021.datum097.root
  root1 := Elkies28.K28Z021.datum098.root
  root2 := Elkies28.K28Z021.datum099.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145059)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68514, by decide⟩ ⟨68515, by decide⟩ ⟨68516, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145059) = [(68514, 2), (68515, 2), (68516, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum097 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum098 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum099 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum097 (mem342 Elkies28.K28Z021.datum097 hm0) ⟨68514, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum098 (mem342 Elkies28.K28Z021.datum098 hm1) ⟨68515, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum099 (mem342 Elkies28.K28Z021.datum099 hm2) ⟨68516, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145059

namespace Row145060
local instance : Fact (Nat.Prime 864757) := ⟨Elkies28.K28Z021.datum101.prime⟩
noncomputable def split : SplitData 864757 where
  t0 := Elkies28.K28Z021.datum101.translatedRoot
  t1 := Elkies28.K28Z021.datum102.translatedRoot
  t2 := Elkies28.K28Z021.datum103.translatedRoot
  exponent := Elkies28.K28Z021.datum101.exponent
  root0 := Elkies28.K28Z021.datum101.root
  root1 := Elkies28.K28Z021.datum102.root
  root2 := Elkies28.K28Z021.datum103.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145060)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68518, by decide⟩ ⟨68519, by decide⟩ ⟨68520, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145060) = [(68518, 2), (68519, 2), (68520, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum101 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum102 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum103 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum101 (mem342 Elkies28.K28Z021.datum101 hm0) ⟨68518, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum102 (mem342 Elkies28.K28Z021.datum102 hm1) ⟨68519, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum103 (mem342 Elkies28.K28Z021.datum103 hm2) ⟨68520, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145060

namespace Row145061
local instance : Fact (Nat.Prime 864911) := ⟨Elkies28.K28Z021.datum108.prime⟩
noncomputable def split : SplitData 864911 where
  t0 := Elkies28.K28Z021.datum108.translatedRoot
  t1 := Elkies28.K28Z021.datum109.translatedRoot
  t2 := Elkies28.K28Z021.datum110.translatedRoot
  exponent := Elkies28.K28Z021.datum108.exponent
  root0 := Elkies28.K28Z021.datum108.root
  root1 := Elkies28.K28Z021.datum109.root
  root2 := Elkies28.K28Z021.datum110.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145061)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68525, by decide⟩ ⟨68526, by decide⟩ ⟨68527, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145061) = [(68525, 2), (68526, 2), (68527, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum108 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum109 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum110 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum108 (mem342 Elkies28.K28Z021.datum108 hm0) ⟨68525, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum109 (mem342 Elkies28.K28Z021.datum109 hm1) ⟨68526, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum110 (mem342 Elkies28.K28Z021.datum110 hm2) ⟨68527, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145061

namespace Row145062
local instance : Fact (Nat.Prime 865057) := ⟨Elkies28.K28Z021.datum118.prime⟩
noncomputable def split : SplitData 865057 where
  t0 := Elkies28.K28Z021.datum118.translatedRoot
  t1 := Elkies28.K28Z021.datum119.translatedRoot
  t2 := Elkies28.K28Z021.datum120.translatedRoot
  exponent := Elkies28.K28Z021.datum118.exponent
  root0 := Elkies28.K28Z021.datum118.root
  root1 := Elkies28.K28Z021.datum119.root
  root2 := Elkies28.K28Z021.datum120.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145062)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68535, by decide⟩ ⟨68536, by decide⟩ ⟨68537, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145062) = [(68535, 2), (68536, 2), (68537, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum118 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum119 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum120 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum118 (mem342 Elkies28.K28Z021.datum118 hm0) ⟨68535, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum119 (mem342 Elkies28.K28Z021.datum119 hm1) ⟨68536, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum120 (mem342 Elkies28.K28Z021.datum120 hm2) ⟨68537, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145062

namespace Row145063
local instance : Fact (Nat.Prime 865177) := ⟨Elkies28.K28Z021.datum126.prime⟩
noncomputable def split : SplitData 865177 where
  t0 := Elkies28.K28Z021.datum126.translatedRoot
  t1 := Elkies28.K28Z021.datum127.translatedRoot
  t2 := Elkies28.K28Z021.datum128.translatedRoot
  exponent := Elkies28.K28Z021.datum126.exponent
  root0 := Elkies28.K28Z021.datum126.root
  root1 := Elkies28.K28Z021.datum127.root
  root2 := Elkies28.K28Z021.datum128.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145063)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68543, by decide⟩ ⟨68544, by decide⟩ ⟨68545, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145063) = [(68543, 2), (68544, 2), (68545, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum126 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum127 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum128 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum126 (mem342 Elkies28.K28Z021.datum126 hm0) ⟨68543, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum127 (mem342 Elkies28.K28Z021.datum127 hm1) ⟨68544, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum128 (mem342 Elkies28.K28Z021.datum128 hm2) ⟨68545, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145063

namespace Row145064
local instance : Fact (Nat.Prime 865217) := ⟨Elkies28.K28Z021.datum131.prime⟩
noncomputable def split : SplitData 865217 where
  t0 := Elkies28.K28Z021.datum131.translatedRoot
  t1 := Elkies28.K28Z021.datum132.translatedRoot
  t2 := Elkies28.K28Z021.datum133.translatedRoot
  exponent := Elkies28.K28Z021.datum131.exponent
  root0 := Elkies28.K28Z021.datum131.root
  root1 := Elkies28.K28Z021.datum132.root
  root2 := Elkies28.K28Z021.datum133.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145064)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68548, by decide⟩ ⟨68549, by decide⟩ ⟨68550, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145064) = [(68548, 2), (68549, 2), (68550, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum131 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum132 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum133 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum131 (mem342 Elkies28.K28Z021.datum131 hm0) ⟨68548, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum132 (mem342 Elkies28.K28Z021.datum132 hm1) ⟨68549, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum133 (mem342 Elkies28.K28Z021.datum133 hm2) ⟨68550, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145064

namespace Row145065
local instance : Fact (Nat.Prime 865253) := ⟨Elkies28.K28Z021.datum135.prime⟩
noncomputable def split : SplitData 865253 where
  t0 := Elkies28.K28Z021.datum135.translatedRoot
  t1 := Elkies28.K28Z021.datum136.translatedRoot
  t2 := Elkies28.K28Z021.datum137.translatedRoot
  exponent := Elkies28.K28Z021.datum135.exponent
  root0 := Elkies28.K28Z021.datum135.root
  root1 := Elkies28.K28Z021.datum136.root
  root2 := Elkies28.K28Z021.datum137.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145065)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68552, by decide⟩ ⟨68553, by decide⟩ ⟨68554, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145065) = [(68552, 2), (68553, 2), (68554, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum135 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum136 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum137 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum135 (mem342 Elkies28.K28Z021.datum135 hm0) ⟨68552, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum136 (mem342 Elkies28.K28Z021.datum136 hm1) ⟨68553, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum137 (mem342 Elkies28.K28Z021.datum137 hm2) ⟨68554, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145065

namespace Row145066
local instance : Fact (Nat.Prime 865301) := ⟨Elkies28.K28Z021.datum140.prime⟩
noncomputable def split : SplitData 865301 where
  t0 := Elkies28.K28Z021.datum140.translatedRoot
  t1 := Elkies28.K28Z021.datum141.translatedRoot
  t2 := Elkies28.K28Z021.datum142.translatedRoot
  exponent := Elkies28.K28Z021.datum140.exponent
  root0 := Elkies28.K28Z021.datum140.root
  root1 := Elkies28.K28Z021.datum141.root
  root2 := Elkies28.K28Z021.datum142.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145066)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68557, by decide⟩ ⟨68558, by decide⟩ ⟨68559, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145066) = [(68557, 2), (68558, 2), (68559, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum140 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum141 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum142 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum140 (mem342 Elkies28.K28Z021.datum140 hm0) ⟨68557, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum141 (mem342 Elkies28.K28Z021.datum141 hm1) ⟨68558, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum142 (mem342 Elkies28.K28Z021.datum142 hm2) ⟨68559, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145066

namespace Row145067
local instance : Fact (Nat.Prime 865327) := ⟨Elkies28.K28Z021.datum144.prime⟩
noncomputable def split : SplitData 865327 where
  t0 := Elkies28.K28Z021.datum144.translatedRoot
  t1 := Elkies28.K28Z021.datum145.translatedRoot
  t2 := Elkies28.K28Z021.datum146.translatedRoot
  exponent := Elkies28.K28Z021.datum144.exponent
  root0 := Elkies28.K28Z021.datum144.root
  root1 := Elkies28.K28Z021.datum145.root
  root2 := Elkies28.K28Z021.datum146.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145067)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68561, by decide⟩ ⟨68562, by decide⟩ ⟨68563, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145067) = [(68561, 2), (68562, 2), (68563, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum144 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum145 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum146 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum144 (mem342 Elkies28.K28Z021.datum144 hm0) ⟨68561, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum145 (mem342 Elkies28.K28Z021.datum145 hm1) ⟨68562, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum146 (mem342 Elkies28.K28Z021.datum146 hm2) ⟨68563, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145067

namespace Row145068
local instance : Fact (Nat.Prime 865379) := ⟨Elkies28.K28Z021.datum151.prime⟩
noncomputable def split : SplitData 865379 where
  t0 := Elkies28.K28Z021.datum151.translatedRoot
  t1 := Elkies28.K28Z021.datum152.translatedRoot
  t2 := Elkies28.K28Z021.datum153.translatedRoot
  exponent := Elkies28.K28Z021.datum151.exponent
  root0 := Elkies28.K28Z021.datum151.root
  root1 := Elkies28.K28Z021.datum152.root
  root2 := Elkies28.K28Z021.datum153.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145068)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68568, by decide⟩ ⟨68569, by decide⟩ ⟨68570, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145068) = [(68568, 2), (68569, 2), (68570, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum151 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum152 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum153 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum151 (mem342 Elkies28.K28Z021.datum151 hm0) ⟨68568, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum152 (mem342 Elkies28.K28Z021.datum152 hm1) ⟨68569, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum153 (mem342 Elkies28.K28Z021.datum153 hm2) ⟨68570, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145068

namespace Row145069
local instance : Fact (Nat.Prime 865409) := ⟨Elkies28.K28Z021.datum154.prime⟩
noncomputable def split : SplitData 865409 where
  t0 := Elkies28.K28Z021.datum154.translatedRoot
  t1 := Elkies28.K28Z021.datum155.translatedRoot
  t2 := Elkies28.K28Z021.datum156.translatedRoot
  exponent := Elkies28.K28Z021.datum154.exponent
  root0 := Elkies28.K28Z021.datum154.root
  root1 := Elkies28.K28Z021.datum155.root
  root2 := Elkies28.K28Z021.datum156.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145069)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68571, by decide⟩ ⟨68572, by decide⟩ ⟨68573, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145069) = [(68571, 2), (68572, 2), (68573, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum154 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum155 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum156 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum154 (mem342 Elkies28.K28Z021.datum154 hm0) ⟨68571, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum155 (mem342 Elkies28.K28Z021.datum155 hm1) ⟨68572, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum156 (mem342 Elkies28.K28Z021.datum156 hm2) ⟨68573, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145069

namespace Row145070
local instance : Fact (Nat.Prime 865577) := ⟨Elkies28.K28Z021.datum159.prime⟩
noncomputable def split : SplitData 865577 where
  t0 := Elkies28.K28Z021.datum159.translatedRoot
  t1 := Elkies28.K28Z021.datum160.translatedRoot
  t2 := Elkies28.K28Z021.datum161.translatedRoot
  exponent := Elkies28.K28Z021.datum159.exponent
  root0 := Elkies28.K28Z021.datum159.root
  root1 := Elkies28.K28Z021.datum160.root
  root2 := Elkies28.K28Z021.datum161.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145070)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68576, by decide⟩ ⟨68577, by decide⟩ ⟨68578, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145070) = [(68576, 2), (68577, 2), (68578, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum159 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum160 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum161 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum159 (mem342 Elkies28.K28Z021.datum159 hm0) ⟨68576, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum160 (mem342 Elkies28.K28Z021.datum160 hm1) ⟨68577, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum161 (mem342 Elkies28.K28Z021.datum161 hm2) ⟨68578, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145070

namespace Row145071
local instance : Fact (Nat.Prime 865597) := ⟨Elkies28.K28Z021.datum163.prime⟩
noncomputable def split : SplitData 865597 where
  t0 := Elkies28.K28Z021.datum163.translatedRoot
  t1 := Elkies28.K28Z021.datum164.translatedRoot
  t2 := Elkies28.K28Z021.datum165.translatedRoot
  exponent := Elkies28.K28Z021.datum163.exponent
  root0 := Elkies28.K28Z021.datum163.root
  root1 := Elkies28.K28Z021.datum164.root
  root2 := Elkies28.K28Z021.datum165.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145071)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68580, by decide⟩ ⟨68581, by decide⟩ ⟨68582, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145071) = [(68580, 2), (68581, 2), (68582, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum163 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum164 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum165 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum163 (mem342 Elkies28.K28Z021.datum163 hm0) ⟨68580, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum164 (mem342 Elkies28.K28Z021.datum164 hm1) ⟨68581, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum165 (mem342 Elkies28.K28Z021.datum165 hm2) ⟨68582, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145071

namespace Row145072
local instance : Fact (Nat.Prime 865637) := ⟨Elkies28.K28Z021.datum167.prime⟩
noncomputable def split : SplitData 865637 where
  t0 := Elkies28.K28Z021.datum167.translatedRoot
  t1 := Elkies28.K28Z021.datum168.translatedRoot
  t2 := Elkies28.K28Z021.datum169.translatedRoot
  exponent := Elkies28.K28Z021.datum167.exponent
  root0 := Elkies28.K28Z021.datum167.root
  root1 := Elkies28.K28Z021.datum168.root
  root2 := Elkies28.K28Z021.datum169.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145072)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68584, by decide⟩ ⟨68585, by decide⟩ ⟨68586, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145072) = [(68584, 2), (68585, 2), (68586, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum167 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum168 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum169 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum167 (mem342 Elkies28.K28Z021.datum167 hm0) ⟨68584, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum168 (mem342 Elkies28.K28Z021.datum168 hm1) ⟨68585, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum169 (mem342 Elkies28.K28Z021.datum169 hm2) ⟨68586, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145072

namespace Row145073
local instance : Fact (Nat.Prime 865661) := ⟨Elkies28.K28Z021.datum171.prime⟩
noncomputable def split : SplitData 865661 where
  t0 := Elkies28.K28Z021.datum171.translatedRoot
  t1 := Elkies28.K28Z021.datum172.translatedRoot
  t2 := Elkies28.K28Z021.datum173.translatedRoot
  exponent := Elkies28.K28Z021.datum171.exponent
  root0 := Elkies28.K28Z021.datum171.root
  root1 := Elkies28.K28Z021.datum172.root
  root2 := Elkies28.K28Z021.datum173.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145073)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68588, by decide⟩ ⟨68589, by decide⟩ ⟨68590, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145073) = [(68588, 2), (68589, 2), (68590, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum171 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum172 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum173 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum171 (mem342 Elkies28.K28Z021.datum171 hm0) ⟨68588, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum172 (mem342 Elkies28.K28Z021.datum172 hm1) ⟨68589, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum173 (mem342 Elkies28.K28Z021.datum173 hm2) ⟨68590, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145073

namespace Row145074
local instance : Fact (Nat.Prime 865771) := ⟨Elkies28.K28Z021.datum178.prime⟩
noncomputable def split : SplitData 865771 where
  t0 := Elkies28.K28Z021.datum178.translatedRoot
  t1 := Elkies28.K28Z021.datum179.translatedRoot
  t2 := Elkies28.K28Z021.datum180.translatedRoot
  exponent := Elkies28.K28Z021.datum178.exponent
  root0 := Elkies28.K28Z021.datum178.root
  root1 := Elkies28.K28Z021.datum179.root
  root2 := Elkies28.K28Z021.datum180.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145074)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68595, by decide⟩ ⟨68596, by decide⟩ ⟨68597, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145074) = [(68595, 2), (68596, 2), (68597, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum178 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum179 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum180 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum178 (mem342 Elkies28.K28Z021.datum178 hm0) ⟨68595, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum179 (mem342 Elkies28.K28Z021.datum179 hm1) ⟨68596, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum180 (mem342 Elkies28.K28Z021.datum180 hm2) ⟨68597, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145074

namespace Row145075
local instance : Fact (Nat.Prime 865783) := ⟨Elkies28.K28Z021.datum181.prime⟩
noncomputable def split : SplitData 865783 where
  t0 := Elkies28.K28Z021.datum181.translatedRoot
  t1 := Elkies28.K28Z021.datum182.translatedRoot
  t2 := Elkies28.K28Z021.datum183.translatedRoot
  exponent := Elkies28.K28Z021.datum181.exponent
  root0 := Elkies28.K28Z021.datum181.root
  root1 := Elkies28.K28Z021.datum182.root
  root2 := Elkies28.K28Z021.datum183.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145075)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68598, by decide⟩ ⟨68599, by decide⟩ ⟨68600, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145075) = [(68598, 2), (68599, 2), (68600, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum181 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum182 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum183 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum181 (mem342 Elkies28.K28Z021.datum181 hm0) ⟨68598, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum182 (mem342 Elkies28.K28Z021.datum182 hm1) ⟨68599, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum183 (mem343 Elkies28.K28Z021.datum183 hm2) ⟨68600, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145075

namespace Row145076
local instance : Fact (Nat.Prime 865817) := ⟨Elkies28.K28Z021.datum185.prime⟩
noncomputable def split : SplitData 865817 where
  t0 := Elkies28.K28Z021.datum185.translatedRoot
  t1 := Elkies28.K28Z021.datum186.translatedRoot
  t2 := Elkies28.K28Z021.datum187.translatedRoot
  exponent := Elkies28.K28Z021.datum185.exponent
  root0 := Elkies28.K28Z021.datum185.root
  root1 := Elkies28.K28Z021.datum186.root
  root2 := Elkies28.K28Z021.datum187.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145076)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68602, by decide⟩ ⟨68603, by decide⟩ ⟨68604, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145076) = [(68602, 2), (68603, 2), (68604, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum185 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum186 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum187 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum185 (mem343 Elkies28.K28Z021.datum185 hm0) ⟨68602, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum186 (mem343 Elkies28.K28Z021.datum186 hm1) ⟨68603, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum187 (mem343 Elkies28.K28Z021.datum187 hm2) ⟨68604, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145076

namespace Row145077
local instance : Fact (Nat.Prime 865993) := ⟨Elkies28.K28Z021.datum193.prime⟩
noncomputable def split : SplitData 865993 where
  t0 := Elkies28.K28Z021.datum193.translatedRoot
  t1 := Elkies28.K28Z021.datum194.translatedRoot
  t2 := Elkies28.K28Z021.datum195.translatedRoot
  exponent := Elkies28.K28Z021.datum193.exponent
  root0 := Elkies28.K28Z021.datum193.root
  root1 := Elkies28.K28Z021.datum194.root
  root2 := Elkies28.K28Z021.datum195.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145077)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68610, by decide⟩ ⟨68611, by decide⟩ ⟨68612, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145077) = [(68610, 2), (68611, 2), (68612, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum193 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum194 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum195 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum193 (mem343 Elkies28.K28Z021.datum193 hm0) ⟨68610, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum194 (mem343 Elkies28.K28Z021.datum194 hm1) ⟨68611, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum195 (mem343 Elkies28.K28Z021.datum195 hm2) ⟨68612, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145077

namespace Row145078
local instance : Fact (Nat.Prime 866011) := ⟨Elkies28.K28Z021.datum197.prime⟩
noncomputable def split : SplitData 866011 where
  t0 := Elkies28.K28Z021.datum197.translatedRoot
  t1 := Elkies28.K28Z021.datum198.translatedRoot
  t2 := Elkies28.K28Z021.datum199.translatedRoot
  exponent := Elkies28.K28Z021.datum197.exponent
  root0 := Elkies28.K28Z021.datum197.root
  root1 := Elkies28.K28Z021.datum198.root
  root2 := Elkies28.K28Z021.datum199.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145078)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68614, by decide⟩ ⟨68615, by decide⟩ ⟨68616, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145078) = [(68614, 2), (68615, 2), (68616, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum197 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum198 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum199 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum197 (mem343 Elkies28.K28Z021.datum197 hm0) ⟨68614, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum198 (mem343 Elkies28.K28Z021.datum198 hm1) ⟨68615, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum199 (mem343 Elkies28.K28Z021.datum199 hm2) ⟨68616, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145078

namespace Row145079
local instance : Fact (Nat.Prime 866093) := ⟨Elkies28.K28Z021.datum203.prime⟩
noncomputable def split : SplitData 866093 where
  t0 := Elkies28.K28Z021.datum203.translatedRoot
  t1 := Elkies28.K28Z021.datum204.translatedRoot
  t2 := Elkies28.K28Z021.datum205.translatedRoot
  exponent := Elkies28.K28Z021.datum203.exponent
  root0 := Elkies28.K28Z021.datum203.root
  root1 := Elkies28.K28Z021.datum204.root
  root2 := Elkies28.K28Z021.datum205.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145079)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68620, by decide⟩ ⟨68621, by decide⟩ ⟨68622, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145079) = [(68620, 2), (68621, 2), (68622, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum203 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum204 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum205 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum203 (mem343 Elkies28.K28Z021.datum203 hm0) ⟨68620, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum204 (mem343 Elkies28.K28Z021.datum204 hm1) ⟨68621, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum205 (mem343 Elkies28.K28Z021.datum205 hm2) ⟨68622, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145079

namespace Row145080
local instance : Fact (Nat.Prime 866279) := ⟨Elkies28.K28Z021.datum212.prime⟩
noncomputable def split : SplitData 866279 where
  t0 := Elkies28.K28Z021.datum212.translatedRoot
  t1 := Elkies28.K28Z021.datum213.translatedRoot
  t2 := Elkies28.K28Z021.datum214.translatedRoot
  exponent := Elkies28.K28Z021.datum212.exponent
  root0 := Elkies28.K28Z021.datum212.root
  root1 := Elkies28.K28Z021.datum213.root
  root2 := Elkies28.K28Z021.datum214.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145080)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68629, by decide⟩ ⟨68630, by decide⟩ ⟨68631, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145080) = [(68629, 2), (68630, 2), (68631, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum212 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum213 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum214 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum212 (mem343 Elkies28.K28Z021.datum212 hm0) ⟨68629, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum213 (mem343 Elkies28.K28Z021.datum213 hm1) ⟨68630, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum214 (mem343 Elkies28.K28Z021.datum214 hm2) ⟨68631, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145080

namespace Row145081
local instance : Fact (Nat.Prime 866471) := ⟨Elkies28.K28Z021.datum221.prime⟩
noncomputable def split : SplitData 866471 where
  t0 := Elkies28.K28Z021.datum221.translatedRoot
  t1 := Elkies28.K28Z021.datum222.translatedRoot
  t2 := Elkies28.K28Z021.datum223.translatedRoot
  exponent := Elkies28.K28Z021.datum221.exponent
  root0 := Elkies28.K28Z021.datum221.root
  root1 := Elkies28.K28Z021.datum222.root
  root2 := Elkies28.K28Z021.datum223.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145081)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68638, by decide⟩ ⟨68639, by decide⟩ ⟨68640, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145081) = [(68638, 2), (68639, 2), (68640, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum221 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum222 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum223 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum221 (mem343 Elkies28.K28Z021.datum221 hm0) ⟨68638, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum222 (mem343 Elkies28.K28Z021.datum222 hm1) ⟨68639, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum223 (mem343 Elkies28.K28Z021.datum223 hm2) ⟨68640, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145081

namespace Row145082
local instance : Fact (Nat.Prime 866519) := ⟨Elkies28.K28Z021.datum225.prime⟩
noncomputable def split : SplitData 866519 where
  t0 := Elkies28.K28Z021.datum225.translatedRoot
  t1 := Elkies28.K28Z021.datum226.translatedRoot
  t2 := Elkies28.K28Z021.datum227.translatedRoot
  exponent := Elkies28.K28Z021.datum225.exponent
  root0 := Elkies28.K28Z021.datum225.root
  root1 := Elkies28.K28Z021.datum226.root
  root2 := Elkies28.K28Z021.datum227.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145082)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68642, by decide⟩ ⟨68643, by decide⟩ ⟨68644, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145082) = [(68642, 2), (68643, 2), (68644, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum225 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum226 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum227 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum225 (mem343 Elkies28.K28Z021.datum225 hm0) ⟨68642, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum226 (mem343 Elkies28.K28Z021.datum226 hm1) ⟨68643, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum227 (mem343 Elkies28.K28Z021.datum227 hm2) ⟨68644, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145082

namespace Row145083
local instance : Fact (Nat.Prime 866743) := ⟨Elkies28.K28Z021.datum238.prime⟩
noncomputable def split : SplitData 866743 where
  t0 := Elkies28.K28Z021.datum238.translatedRoot
  t1 := Elkies28.K28Z021.datum239.translatedRoot
  t2 := Elkies28.K28Z021.datum240.translatedRoot
  exponent := Elkies28.K28Z021.datum238.exponent
  root0 := Elkies28.K28Z021.datum238.root
  root1 := Elkies28.K28Z021.datum239.root
  root2 := Elkies28.K28Z021.datum240.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145083)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68655, by decide⟩ ⟨68656, by decide⟩ ⟨68657, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145083) = [(68655, 2), (68656, 2), (68657, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum238 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum239 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum240 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum238 (mem343 Elkies28.K28Z021.datum238 hm0) ⟨68655, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum239 (mem343 Elkies28.K28Z021.datum239 hm1) ⟨68656, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum240 (mem343 Elkies28.K28Z021.datum240 hm2) ⟨68657, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145083

namespace Row145084
local instance : Fact (Nat.Prime 866777) := ⟨Elkies28.K28Z021.datum242.prime⟩
noncomputable def split : SplitData 866777 where
  t0 := Elkies28.K28Z021.datum242.translatedRoot
  t1 := Elkies28.K28Z021.datum243.translatedRoot
  t2 := Elkies28.K28Z021.datum244.translatedRoot
  exponent := Elkies28.K28Z021.datum242.exponent
  root0 := Elkies28.K28Z021.datum242.root
  root1 := Elkies28.K28Z021.datum243.root
  root2 := Elkies28.K28Z021.datum244.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145084)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68659, by decide⟩ ⟨68660, by decide⟩ ⟨68661, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145084) = [(68659, 2), (68660, 2), (68661, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum242 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum243 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum244 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum242 (mem343 Elkies28.K28Z021.datum242 hm0) ⟨68659, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum243 (mem343 Elkies28.K28Z021.datum243 hm1) ⟨68660, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum244 (mem343 Elkies28.K28Z021.datum244 hm2) ⟨68661, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145084

namespace Row145085
local instance : Fact (Nat.Prime 866843) := ⟨Elkies28.K28Z021.datum246.prime⟩
noncomputable def split : SplitData 866843 where
  t0 := Elkies28.K28Z021.datum246.translatedRoot
  t1 := Elkies28.K28Z021.datum247.translatedRoot
  t2 := Elkies28.K28Z021.datum248.translatedRoot
  exponent := Elkies28.K28Z021.datum246.exponent
  root0 := Elkies28.K28Z021.datum246.root
  root1 := Elkies28.K28Z021.datum247.root
  root2 := Elkies28.K28Z021.datum248.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145085)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68663, by decide⟩ ⟨68664, by decide⟩ ⟨68665, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145085) = [(68663, 2), (68664, 2), (68665, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum246 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum247 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum248 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum246 (mem343 Elkies28.K28Z021.datum246 hm0) ⟨68663, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum247 (mem343 Elkies28.K28Z021.datum247 hm1) ⟨68664, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum248 (mem343 Elkies28.K28Z021.datum248 hm2) ⟨68665, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145085

namespace Row145086
local instance : Fact (Nat.Prime 866963) := ⟨Elkies28.K28Z021.datum255.prime⟩
noncomputable def split : SplitData 866963 where
  t0 := Elkies28.K28Z021.datum255.translatedRoot
  t1 := Elkies28.K28Z021.datum256.translatedRoot
  t2 := Elkies28.K28Z021.datum257.translatedRoot
  exponent := Elkies28.K28Z021.datum255.exponent
  root0 := Elkies28.K28Z021.datum255.root
  root1 := Elkies28.K28Z021.datum256.root
  root2 := Elkies28.K28Z021.datum257.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145086)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68672, by decide⟩ ⟨68673, by decide⟩ ⟨68674, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145086) = [(68672, 2), (68673, 2), (68674, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum255 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum256 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum257 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum255 (mem343 Elkies28.K28Z021.datum255 hm0) ⟨68672, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum256 (mem343 Elkies28.K28Z021.datum256 hm1) ⟨68673, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum257 (mem343 Elkies28.K28Z021.datum257 hm2) ⟨68674, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145086

namespace Row145087
local instance : Fact (Nat.Prime 867023) := ⟨Elkies28.K28Z021.datum260.prime⟩
noncomputable def split : SplitData 867023 where
  t0 := Elkies28.K28Z021.datum260.translatedRoot
  t1 := Elkies28.K28Z021.datum261.translatedRoot
  t2 := Elkies28.K28Z021.datum262.translatedRoot
  exponent := Elkies28.K28Z021.datum260.exponent
  root0 := Elkies28.K28Z021.datum260.root
  root1 := Elkies28.K28Z021.datum261.root
  root2 := Elkies28.K28Z021.datum262.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145087)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68677, by decide⟩ ⟨68678, by decide⟩ ⟨68679, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145087) = [(68677, 2), (68678, 2), (68679, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum260 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum261 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum262 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum260 (mem343 Elkies28.K28Z021.datum260 hm0) ⟨68677, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum261 (mem343 Elkies28.K28Z021.datum261 hm1) ⟨68678, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum262 (mem343 Elkies28.K28Z021.datum262 hm2) ⟨68679, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145087

namespace Row145088
local instance : Fact (Nat.Prime 867067) := ⟨Elkies28.K28Z021.datum264.prime⟩
noncomputable def split : SplitData 867067 where
  t0 := Elkies28.K28Z021.datum264.translatedRoot
  t1 := Elkies28.K28Z021.datum265.translatedRoot
  t2 := Elkies28.K28Z021.datum266.translatedRoot
  exponent := Elkies28.K28Z021.datum264.exponent
  root0 := Elkies28.K28Z021.datum264.root
  root1 := Elkies28.K28Z021.datum265.root
  root2 := Elkies28.K28Z021.datum266.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145088)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68681, by decide⟩ ⟨68682, by decide⟩ ⟨68683, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145088) = [(68681, 2), (68682, 2), (68683, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum264 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum265 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum266 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum264 (mem343 Elkies28.K28Z021.datum264 hm0) ⟨68681, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum265 (mem343 Elkies28.K28Z021.datum265 hm1) ⟨68682, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum266 (mem343 Elkies28.K28Z021.datum266 hm2) ⟨68683, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145088

namespace Row145089
local instance : Fact (Nat.Prime 867079) := ⟨Elkies28.K28Z021.datum267.prime⟩
noncomputable def split : SplitData 867079 where
  t0 := Elkies28.K28Z021.datum267.translatedRoot
  t1 := Elkies28.K28Z021.datum268.translatedRoot
  t2 := Elkies28.K28Z021.datum269.translatedRoot
  exponent := Elkies28.K28Z021.datum267.exponent
  root0 := Elkies28.K28Z021.datum267.root
  root1 := Elkies28.K28Z021.datum268.root
  root2 := Elkies28.K28Z021.datum269.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145089)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68684, by decide⟩ ⟨68685, by decide⟩ ⟨68686, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145089) = [(68684, 2), (68685, 2), (68686, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum267 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum268 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum269 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum267 (mem343 Elkies28.K28Z021.datum267 hm0) ⟨68684, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum268 (mem343 Elkies28.K28Z021.datum268 hm1) ⟨68685, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum269 (mem343 Elkies28.K28Z021.datum269 hm2) ⟨68686, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145089

namespace Row145090
local instance : Fact (Nat.Prime 867121) := ⟨Elkies28.K28Z021.datum271.prime⟩
noncomputable def split : SplitData 867121 where
  t0 := Elkies28.K28Z021.datum271.translatedRoot
  t1 := Elkies28.K28Z021.datum272.translatedRoot
  t2 := Elkies28.K28Z021.datum273.translatedRoot
  exponent := Elkies28.K28Z021.datum271.exponent
  root0 := Elkies28.K28Z021.datum271.root
  root1 := Elkies28.K28Z021.datum272.root
  root2 := Elkies28.K28Z021.datum273.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145090)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68688, by decide⟩ ⟨68689, by decide⟩ ⟨68690, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145090) = [(68688, 2), (68689, 2), (68690, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum271 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum272 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum273 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum271 (mem343 Elkies28.K28Z021.datum271 hm0) ⟨68688, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum272 (mem343 Elkies28.K28Z021.datum272 hm1) ⟨68689, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum273 (mem343 Elkies28.K28Z021.datum273 hm2) ⟨68690, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145090

namespace Row145091
local instance : Fact (Nat.Prime 867337) := ⟨Elkies28.K28Z021.datum285.prime⟩
noncomputable def split : SplitData 867337 where
  t0 := Elkies28.K28Z021.datum285.translatedRoot
  t1 := Elkies28.K28Z021.datum286.translatedRoot
  t2 := Elkies28.K28Z021.datum287.translatedRoot
  exponent := Elkies28.K28Z021.datum285.exponent
  root0 := Elkies28.K28Z021.datum285.root
  root1 := Elkies28.K28Z021.datum286.root
  root2 := Elkies28.K28Z021.datum287.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145091)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68702, by decide⟩ ⟨68703, by decide⟩ ⟨68704, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145091) = [(68702, 2), (68703, 2), (68704, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum285 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum286 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum287 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum285 (mem343 Elkies28.K28Z021.datum285 hm0) ⟨68702, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum286 (mem343 Elkies28.K28Z021.datum286 hm1) ⟨68703, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum287 (mem343 Elkies28.K28Z021.datum287 hm2) ⟨68704, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145091

namespace Row145092
local instance : Fact (Nat.Prime 867371) := ⟨Elkies28.K28Z021.datum289.prime⟩
noncomputable def split : SplitData 867371 where
  t0 := Elkies28.K28Z021.datum289.translatedRoot
  t1 := Elkies28.K28Z021.datum290.translatedRoot
  t2 := Elkies28.K28Z021.datum291.translatedRoot
  exponent := Elkies28.K28Z021.datum289.exponent
  root0 := Elkies28.K28Z021.datum289.root
  root1 := Elkies28.K28Z021.datum290.root
  root2 := Elkies28.K28Z021.datum291.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145092)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68706, by decide⟩ ⟨68707, by decide⟩ ⟨68708, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145092) = [(68706, 2), (68707, 2), (68708, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum289 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum290 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum291 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum289 (mem343 Elkies28.K28Z021.datum289 hm0) ⟨68706, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum290 (mem343 Elkies28.K28Z021.datum290 hm1) ⟨68707, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum291 (mem343 Elkies28.K28Z021.datum291 hm2) ⟨68708, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145092

namespace Row145093
local instance : Fact (Nat.Prime 867401) := ⟨Elkies28.K28Z021.datum293.prime⟩
noncomputable def split : SplitData 867401 where
  t0 := Elkies28.K28Z021.datum293.translatedRoot
  t1 := Elkies28.K28Z021.datum294.translatedRoot
  t2 := Elkies28.K28Z021.datum295.translatedRoot
  exponent := Elkies28.K28Z021.datum293.exponent
  root0 := Elkies28.K28Z021.datum293.root
  root1 := Elkies28.K28Z021.datum294.root
  root2 := Elkies28.K28Z021.datum295.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145093)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68710, by decide⟩ ⟨68711, by decide⟩ ⟨68712, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145093) = [(68710, 2), (68711, 2), (68712, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum293 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum294 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum295 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum293 (mem343 Elkies28.K28Z021.datum293 hm0) ⟨68710, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum294 (mem343 Elkies28.K28Z021.datum294 hm1) ⟨68711, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum295 (mem343 Elkies28.K28Z021.datum295 hm2) ⟨68712, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145093

namespace Row145094
local instance : Fact (Nat.Prime 867413) := ⟨Elkies28.K28Z021.datum297.prime⟩
noncomputable def split : SplitData 867413 where
  t0 := Elkies28.K28Z021.datum297.translatedRoot
  t1 := Elkies28.K28Z021.datum298.translatedRoot
  t2 := Elkies28.K28Z021.datum299.translatedRoot
  exponent := Elkies28.K28Z021.datum297.exponent
  root0 := Elkies28.K28Z021.datum297.root
  root1 := Elkies28.K28Z021.datum298.root
  root2 := Elkies28.K28Z021.datum299.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145094)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68714, by decide⟩ ⟨68715, by decide⟩ ⟨68716, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145094) = [(68714, 2), (68715, 2), (68716, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum297 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum298 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum299 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum297 (mem343 Elkies28.K28Z021.datum297 hm0) ⟨68714, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum298 (mem343 Elkies28.K28Z021.datum298 hm1) ⟨68715, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum299 (mem343 Elkies28.K28Z021.datum299 hm2) ⟨68716, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145094

namespace Row145095
local instance : Fact (Nat.Prime 867443) := ⟨Elkies28.K28Z021.datum300.prime⟩
noncomputable def split : SplitData 867443 where
  t0 := Elkies28.K28Z021.datum300.translatedRoot
  t1 := Elkies28.K28Z021.datum301.translatedRoot
  t2 := Elkies28.K28Z021.datum302.translatedRoot
  exponent := Elkies28.K28Z021.datum300.exponent
  root0 := Elkies28.K28Z021.datum300.root
  root1 := Elkies28.K28Z021.datum301.root
  root2 := Elkies28.K28Z021.datum302.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145095)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68717, by decide⟩ ⟨68718, by decide⟩ ⟨68719, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145095) = [(68717, 2), (68718, 2), (68719, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum300 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum301 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum302 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum300 (mem343 Elkies28.K28Z021.datum300 hm0) ⟨68717, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum301 (mem343 Elkies28.K28Z021.datum301 hm1) ⟨68718, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum302 (mem343 Elkies28.K28Z021.datum302 hm2) ⟨68719, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145095

namespace Row145096
local instance : Fact (Nat.Prime 867509) := ⟨Elkies28.K28Z021.datum307.prime⟩
noncomputable def split : SplitData 867509 where
  t0 := Elkies28.K28Z021.datum307.translatedRoot
  t1 := Elkies28.K28Z021.datum308.translatedRoot
  t2 := Elkies28.K28Z021.datum309.translatedRoot
  exponent := Elkies28.K28Z021.datum307.exponent
  root0 := Elkies28.K28Z021.datum307.root
  root1 := Elkies28.K28Z021.datum308.root
  root2 := Elkies28.K28Z021.datum309.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145096)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68724, by decide⟩ ⟨68725, by decide⟩ ⟨68726, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145096) = [(68724, 2), (68725, 2), (68726, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum307 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum308 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum309 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum307 (mem343 Elkies28.K28Z021.datum307 hm0) ⟨68724, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum308 (mem343 Elkies28.K28Z021.datum308 hm1) ⟨68725, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum309 (mem343 Elkies28.K28Z021.datum309 hm2) ⟨68726, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145096

namespace Row145097
local instance : Fact (Nat.Prime 867641) := ⟨Elkies28.K28Z021.datum320.prime⟩
noncomputable def split : SplitData 867641 where
  t0 := Elkies28.K28Z021.datum320.translatedRoot
  t1 := Elkies28.K28Z021.datum321.translatedRoot
  t2 := Elkies28.K28Z021.datum322.translatedRoot
  exponent := Elkies28.K28Z021.datum320.exponent
  root0 := Elkies28.K28Z021.datum320.root
  root1 := Elkies28.K28Z021.datum321.root
  root2 := Elkies28.K28Z021.datum322.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145097)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68737, by decide⟩ ⟨68738, by decide⟩ ⟨68739, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145097) = [(68737, 2), (68738, 2), (68739, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum320 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum321 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum322 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum320 (mem343 Elkies28.K28Z021.datum320 hm0) ⟨68737, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum321 (mem343 Elkies28.K28Z021.datum321 hm1) ⟨68738, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum322 (mem343 Elkies28.K28Z021.datum322 hm2) ⟨68739, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145097

namespace Row145098
local instance : Fact (Nat.Prime 867743) := ⟨Elkies28.K28Z021.datum329.prime⟩
noncomputable def split : SplitData 867743 where
  t0 := Elkies28.K28Z021.datum329.translatedRoot
  t1 := Elkies28.K28Z021.datum330.translatedRoot
  t2 := Elkies28.K28Z021.datum331.translatedRoot
  exponent := Elkies28.K28Z021.datum329.exponent
  root0 := Elkies28.K28Z021.datum329.root
  root1 := Elkies28.K28Z021.datum330.root
  root2 := Elkies28.K28Z021.datum331.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145098)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68746, by decide⟩ ⟨68747, by decide⟩ ⟨68748, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145098) = [(68746, 2), (68747, 2), (68748, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum329 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum330 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum331 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum329 (mem343 Elkies28.K28Z021.datum329 hm0) ⟨68746, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum330 (mem343 Elkies28.K28Z021.datum330 hm1) ⟨68747, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum331 (mem343 Elkies28.K28Z021.datum331 hm2) ⟨68748, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145098

namespace Row145099
local instance : Fact (Nat.Prime 867803) := ⟨Elkies28.K28Z021.datum333.prime⟩
noncomputable def split : SplitData 867803 where
  t0 := Elkies28.K28Z021.datum333.translatedRoot
  t1 := Elkies28.K28Z021.datum334.translatedRoot
  t2 := Elkies28.K28Z021.datum335.translatedRoot
  exponent := Elkies28.K28Z021.datum333.exponent
  root0 := Elkies28.K28Z021.datum333.root
  root1 := Elkies28.K28Z021.datum334.root
  root2 := Elkies28.K28Z021.datum335.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145099)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68750, by decide⟩ ⟨68751, by decide⟩ ⟨68752, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145099) = [(68750, 2), (68751, 2), (68752, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum333 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum334 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum335 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum333 (mem343 Elkies28.K28Z021.datum333 hm0) ⟨68750, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum334 (mem343 Elkies28.K28Z021.datum334 hm1) ⟨68751, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum335 (mem343 Elkies28.K28Z021.datum335 hm2) ⟨68752, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145099

namespace Row145100
local instance : Fact (Nat.Prime 867913) := ⟨Elkies28.K28Z021.datum342.prime⟩
noncomputable def split : SplitData 867913 where
  t0 := Elkies28.K28Z021.datum342.translatedRoot
  t1 := Elkies28.K28Z021.datum343.translatedRoot
  t2 := Elkies28.K28Z021.datum344.translatedRoot
  exponent := Elkies28.K28Z021.datum342.exponent
  root0 := Elkies28.K28Z021.datum342.root
  root1 := Elkies28.K28Z021.datum343.root
  root2 := Elkies28.K28Z021.datum344.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145100)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68759, by decide⟩ ⟨68760, by decide⟩ ⟨68761, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145100) = [(68759, 2), (68760, 2), (68761, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum342 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum343 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum344 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum342 (mem343 Elkies28.K28Z021.datum342 hm0) ⟨68759, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum343 (mem343 Elkies28.K28Z021.datum343 hm1) ⟨68760, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum344 (mem343 Elkies28.K28Z021.datum344 hm2) ⟨68761, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145100

namespace Row145101
local instance : Fact (Nat.Prime 868151) := ⟨Elkies28.K28Z021.datum354.prime⟩
noncomputable def split : SplitData 868151 where
  t0 := Elkies28.K28Z021.datum354.translatedRoot
  t1 := Elkies28.K28Z021.datum355.translatedRoot
  t2 := Elkies28.K28Z021.datum356.translatedRoot
  exponent := Elkies28.K28Z021.datum354.exponent
  root0 := Elkies28.K28Z021.datum354.root
  root1 := Elkies28.K28Z021.datum355.root
  root2 := Elkies28.K28Z021.datum356.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145101)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68771, by decide⟩ ⟨68772, by decide⟩ ⟨68773, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145101) = [(68771, 2), (68772, 2), (68773, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum354 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum355 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum356 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum354 (mem343 Elkies28.K28Z021.datum354 hm0) ⟨68771, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum355 (mem343 Elkies28.K28Z021.datum355 hm1) ⟨68772, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum356 (mem343 Elkies28.K28Z021.datum356 hm2) ⟨68773, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145101

namespace Row145102
local instance : Fact (Nat.Prime 868171) := ⟨Elkies28.K28Z021.datum357.prime⟩
noncomputable def split : SplitData 868171 where
  t0 := Elkies28.K28Z021.datum357.translatedRoot
  t1 := Elkies28.K28Z021.datum358.translatedRoot
  t2 := Elkies28.K28Z021.datum359.translatedRoot
  exponent := Elkies28.K28Z021.datum357.exponent
  root0 := Elkies28.K28Z021.datum357.root
  root1 := Elkies28.K28Z021.datum358.root
  root2 := Elkies28.K28Z021.datum359.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145102)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68774, by decide⟩ ⟨68775, by decide⟩ ⟨68776, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145102) = [(68774, 2), (68775, 2), (68776, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum357 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum358 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum359 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum357 (mem343 Elkies28.K28Z021.datum357 hm0) ⟨68774, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum358 (mem343 Elkies28.K28Z021.datum358 hm1) ⟨68775, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum359 (mem343 Elkies28.K28Z021.datum359 hm2) ⟨68776, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145102

namespace Row145103
local instance : Fact (Nat.Prime 868211) := ⟨Elkies28.K28Z021.datum361.prime⟩
noncomputable def split : SplitData 868211 where
  t0 := Elkies28.K28Z021.datum361.translatedRoot
  t1 := Elkies28.K28Z021.datum362.translatedRoot
  t2 := Elkies28.K28Z021.datum363.translatedRoot
  exponent := Elkies28.K28Z021.datum361.exponent
  root0 := Elkies28.K28Z021.datum361.root
  root1 := Elkies28.K28Z021.datum362.root
  root2 := Elkies28.K28Z021.datum363.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145103)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68778, by decide⟩ ⟨68779, by decide⟩ ⟨68780, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145103) = [(68778, 2), (68779, 2), (68780, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum361 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum362 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum363 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum361 (mem343 Elkies28.K28Z021.datum361 hm0) ⟨68778, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum362 (mem343 Elkies28.K28Z021.datum362 hm1) ⟨68779, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum363 (mem343 Elkies28.K28Z021.datum363 hm2) ⟨68780, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145103

namespace Row145104
local instance : Fact (Nat.Prime 868489) := ⟨Elkies28.K28Z021.datum373.prime⟩
noncomputable def split : SplitData 868489 where
  t0 := Elkies28.K28Z021.datum373.translatedRoot
  t1 := Elkies28.K28Z021.datum374.translatedRoot
  t2 := Elkies28.K28Z021.datum375.translatedRoot
  exponent := Elkies28.K28Z021.datum373.exponent
  root0 := Elkies28.K28Z021.datum373.root
  root1 := Elkies28.K28Z021.datum374.root
  root2 := Elkies28.K28Z021.datum375.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145104)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68790, by decide⟩ ⟨68791, by decide⟩ ⟨68792, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145104) = [(68790, 2), (68791, 2), (68792, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum373 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum374 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum375 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum373 (mem343 Elkies28.K28Z021.datum373 hm0) ⟨68790, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum374 (mem343 Elkies28.K28Z021.datum374 hm1) ⟨68791, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum375 (mem343 Elkies28.K28Z021.datum375 hm2) ⟨68792, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145104

namespace Row145105
local instance : Fact (Nat.Prime 868493) := ⟨Elkies28.K28Z021.datum376.prime⟩
noncomputable def split : SplitData 868493 where
  t0 := Elkies28.K28Z021.datum376.translatedRoot
  t1 := Elkies28.K28Z021.datum377.translatedRoot
  t2 := Elkies28.K28Z021.datum378.translatedRoot
  exponent := Elkies28.K28Z021.datum376.exponent
  root0 := Elkies28.K28Z021.datum376.root
  root1 := Elkies28.K28Z021.datum377.root
  root2 := Elkies28.K28Z021.datum378.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145105)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68793, by decide⟩ ⟨68794, by decide⟩ ⟨68795, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145105) = [(68793, 2), (68794, 2), (68795, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum376 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum377 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum378 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum376 (mem343 Elkies28.K28Z021.datum376 hm0) ⟨68793, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum377 (mem343 Elkies28.K28Z021.datum377 hm1) ⟨68794, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum378 (mem343 Elkies28.K28Z021.datum378 hm2) ⟨68795, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145105

namespace Row145106
local instance : Fact (Nat.Prime 868559) := ⟨Elkies28.K28Z021.datum381.prime⟩
noncomputable def split : SplitData 868559 where
  t0 := Elkies28.K28Z021.datum381.translatedRoot
  t1 := Elkies28.K28Z021.datum382.translatedRoot
  t2 := Elkies28.K28Z021.datum383.translatedRoot
  exponent := Elkies28.K28Z021.datum381.exponent
  root0 := Elkies28.K28Z021.datum381.root
  root1 := Elkies28.K28Z021.datum382.root
  root2 := Elkies28.K28Z021.datum383.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145106)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68798, by decide⟩ ⟨68799, by decide⟩ ⟨68800, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145106) = [(68798, 2), (68799, 2), (68800, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum381 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum382 ∈ Elkies28.K28C343.rawData := by simp [Elkies28.K28C343.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum383 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum381 (mem343 Elkies28.K28Z021.datum381 hm0) ⟨68798, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum382 (mem343 Elkies28.K28Z021.datum382 hm1) ⟨68799, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum383 (mem344 Elkies28.K28Z021.datum383 hm2) ⟨68800, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145106

namespace Row145107
local instance : Fact (Nat.Prime 868561) := ⟨Elkies28.K28Z021.datum384.prime⟩
noncomputable def split : SplitData 868561 where
  t0 := Elkies28.K28Z021.datum384.translatedRoot
  t1 := Elkies28.K28Z021.datum385.translatedRoot
  t2 := Elkies28.K28Z021.datum386.translatedRoot
  exponent := Elkies28.K28Z021.datum384.exponent
  root0 := Elkies28.K28Z021.datum384.root
  root1 := Elkies28.K28Z021.datum385.root
  root2 := Elkies28.K28Z021.datum386.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145107)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68801, by decide⟩ ⟨68802, by decide⟩ ⟨68803, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145107) = [(68801, 2), (68802, 2), (68803, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum384 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum385 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum386 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum384 (mem344 Elkies28.K28Z021.datum384 hm0) ⟨68801, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum385 (mem344 Elkies28.K28Z021.datum385 hm1) ⟨68802, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum386 (mem344 Elkies28.K28Z021.datum386 hm2) ⟨68803, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145107

namespace Row145108
local instance : Fact (Nat.Prime 868603) := ⟨Elkies28.K28Z021.datum388.prime⟩
noncomputable def split : SplitData 868603 where
  t0 := Elkies28.K28Z021.datum388.translatedRoot
  t1 := Elkies28.K28Z021.datum389.translatedRoot
  t2 := Elkies28.K28Z021.datum390.translatedRoot
  exponent := Elkies28.K28Z021.datum388.exponent
  root0 := Elkies28.K28Z021.datum388.root
  root1 := Elkies28.K28Z021.datum389.root
  root2 := Elkies28.K28Z021.datum390.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145108)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68805, by decide⟩ ⟨68806, by decide⟩ ⟨68807, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145108) = [(68805, 2), (68806, 2), (68807, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum388 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum389 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum390 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum388 (mem344 Elkies28.K28Z021.datum388 hm0) ⟨68805, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum389 (mem344 Elkies28.K28Z021.datum389 hm1) ⟨68806, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum390 (mem344 Elkies28.K28Z021.datum390 hm2) ⟨68807, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145108

namespace Row145109
local instance : Fact (Nat.Prime 868771) := ⟨Elkies28.K28Z021.datum396.prime⟩
noncomputable def split : SplitData 868771 where
  t0 := Elkies28.K28Z021.datum396.translatedRoot
  t1 := Elkies28.K28Z021.datum397.translatedRoot
  t2 := Elkies28.K28Z021.datum398.translatedRoot
  exponent := Elkies28.K28Z021.datum396.exponent
  root0 := Elkies28.K28Z021.datum396.root
  root1 := Elkies28.K28Z021.datum397.root
  root2 := Elkies28.K28Z021.datum398.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145109)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68813, by decide⟩ ⟨68814, by decide⟩ ⟨68815, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145109) = [(68813, 2), (68814, 2), (68815, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum396 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum397 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum398 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum396 (mem344 Elkies28.K28Z021.datum396 hm0) ⟨68813, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum397 (mem344 Elkies28.K28Z021.datum397 hm1) ⟨68814, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum398 (mem344 Elkies28.K28Z021.datum398 hm2) ⟨68815, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145109

namespace Row145110
local instance : Fact (Nat.Prime 868873) := ⟨Elkies28.K28Z021.datum404.prime⟩
noncomputable def split : SplitData 868873 where
  t0 := Elkies28.K28Z021.datum404.translatedRoot
  t1 := Elkies28.K28Z021.datum405.translatedRoot
  t2 := Elkies28.K28Z021.datum406.translatedRoot
  exponent := Elkies28.K28Z021.datum404.exponent
  root0 := Elkies28.K28Z021.datum404.root
  root1 := Elkies28.K28Z021.datum405.root
  root2 := Elkies28.K28Z021.datum406.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145110)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68821, by decide⟩ ⟨68822, by decide⟩ ⟨68823, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145110) = [(68821, 2), (68822, 2), (68823, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum404 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum405 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum406 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum404 (mem344 Elkies28.K28Z021.datum404 hm0) ⟨68821, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum405 (mem344 Elkies28.K28Z021.datum405 hm1) ⟨68822, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum406 (mem344 Elkies28.K28Z021.datum406 hm2) ⟨68823, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145110

namespace Row145111
local instance : Fact (Nat.Prime 869039) := ⟨Elkies28.K28Z021.datum415.prime⟩
noncomputable def split : SplitData 869039 where
  t0 := Elkies28.K28Z021.datum415.translatedRoot
  t1 := Elkies28.K28Z021.datum416.translatedRoot
  t2 := Elkies28.K28Z021.datum417.translatedRoot
  exponent := Elkies28.K28Z021.datum415.exponent
  root0 := Elkies28.K28Z021.datum415.root
  root1 := Elkies28.K28Z021.datum416.root
  root2 := Elkies28.K28Z021.datum417.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145111)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68832, by decide⟩ ⟨68833, by decide⟩ ⟨68834, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145111) = [(68832, 2), (68833, 2), (68834, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum415 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum416 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum417 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum415 (mem344 Elkies28.K28Z021.datum415 hm0) ⟨68832, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum416 (mem344 Elkies28.K28Z021.datum416 hm1) ⟨68833, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum417 (mem344 Elkies28.K28Z021.datum417 hm2) ⟨68834, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145111

namespace Row145112
local instance : Fact (Nat.Prime 869053) := ⟨Elkies28.K28Z021.datum418.prime⟩
noncomputable def split : SplitData 869053 where
  t0 := Elkies28.K28Z021.datum418.translatedRoot
  t1 := Elkies28.K28Z021.datum419.translatedRoot
  t2 := Elkies28.K28Z021.datum420.translatedRoot
  exponent := Elkies28.K28Z021.datum418.exponent
  root0 := Elkies28.K28Z021.datum418.root
  root1 := Elkies28.K28Z021.datum419.root
  root2 := Elkies28.K28Z021.datum420.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145112)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68835, by decide⟩ ⟨68836, by decide⟩ ⟨68837, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145112) = [(68835, 2), (68836, 2), (68837, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum418 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum419 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum420 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum418 (mem344 Elkies28.K28Z021.datum418 hm0) ⟨68835, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum419 (mem344 Elkies28.K28Z021.datum419 hm1) ⟨68836, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum420 (mem344 Elkies28.K28Z021.datum420 hm2) ⟨68837, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145112

namespace Row145113
local instance : Fact (Nat.Prime 869173) := ⟨Elkies28.K28Z021.datum422.prime⟩
noncomputable def split : SplitData 869173 where
  t0 := Elkies28.K28Z021.datum422.translatedRoot
  t1 := Elkies28.K28Z021.datum423.translatedRoot
  t2 := Elkies28.K28Z021.datum424.translatedRoot
  exponent := Elkies28.K28Z021.datum422.exponent
  root0 := Elkies28.K28Z021.datum422.root
  root1 := Elkies28.K28Z021.datum423.root
  root2 := Elkies28.K28Z021.datum424.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145113)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68839, by decide⟩ ⟨68840, by decide⟩ ⟨68841, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145113) = [(68839, 2), (68840, 2), (68841, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum422 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum423 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum424 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum422 (mem344 Elkies28.K28Z021.datum422 hm0) ⟨68839, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum423 (mem344 Elkies28.K28Z021.datum423 hm1) ⟨68840, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum424 (mem344 Elkies28.K28Z021.datum424 hm2) ⟨68841, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145113

namespace Row145114
local instance : Fact (Nat.Prime 869233) := ⟨Elkies28.K28Z021.datum426.prime⟩
noncomputable def split : SplitData 869233 where
  t0 := Elkies28.K28Z021.datum426.translatedRoot
  t1 := Elkies28.K28Z021.datum427.translatedRoot
  t2 := Elkies28.K28Z021.datum428.translatedRoot
  exponent := Elkies28.K28Z021.datum426.exponent
  root0 := Elkies28.K28Z021.datum426.root
  root1 := Elkies28.K28Z021.datum427.root
  root2 := Elkies28.K28Z021.datum428.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145114)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68843, by decide⟩ ⟨68844, by decide⟩ ⟨68845, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145114) = [(68843, 2), (68844, 2), (68845, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum426 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum427 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum428 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum426 (mem344 Elkies28.K28Z021.datum426 hm0) ⟨68843, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum427 (mem344 Elkies28.K28Z021.datum427 hm1) ⟨68844, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum428 (mem344 Elkies28.K28Z021.datum428 hm2) ⟨68845, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145114

namespace Row145115
local instance : Fact (Nat.Prime 869293) := ⟨Elkies28.K28Z021.datum434.prime⟩
noncomputable def split : SplitData 869293 where
  t0 := Elkies28.K28Z021.datum434.translatedRoot
  t1 := Elkies28.K28Z021.datum435.translatedRoot
  t2 := Elkies28.K28Z021.datum436.translatedRoot
  exponent := Elkies28.K28Z021.datum434.exponent
  root0 := Elkies28.K28Z021.datum434.root
  root1 := Elkies28.K28Z021.datum435.root
  root2 := Elkies28.K28Z021.datum436.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145115)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68851, by decide⟩ ⟨68852, by decide⟩ ⟨68853, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145115) = [(68851, 2), (68852, 2), (68853, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum434 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum435 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum436 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum434 (mem344 Elkies28.K28Z021.datum434 hm0) ⟨68851, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum435 (mem344 Elkies28.K28Z021.datum435 hm1) ⟨68852, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum436 (mem344 Elkies28.K28Z021.datum436 hm2) ⟨68853, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145115

namespace Row145116
local instance : Fact (Nat.Prime 869317) := ⟨Elkies28.K28Z021.datum438.prime⟩
noncomputable def split : SplitData 869317 where
  t0 := Elkies28.K28Z021.datum438.translatedRoot
  t1 := Elkies28.K28Z021.datum439.translatedRoot
  t2 := Elkies28.K28Z021.datum440.translatedRoot
  exponent := Elkies28.K28Z021.datum438.exponent
  root0 := Elkies28.K28Z021.datum438.root
  root1 := Elkies28.K28Z021.datum439.root
  root2 := Elkies28.K28Z021.datum440.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145116)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68855, by decide⟩ ⟨68856, by decide⟩ ⟨68857, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145116) = [(68855, 2), (68856, 2), (68857, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum438 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum439 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum440 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum438 (mem344 Elkies28.K28Z021.datum438 hm0) ⟨68855, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum439 (mem344 Elkies28.K28Z021.datum439 hm1) ⟨68856, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum440 (mem344 Elkies28.K28Z021.datum440 hm2) ⟨68857, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145116

namespace Row145117
local instance : Fact (Nat.Prime 869501) := ⟨Elkies28.K28Z021.datum450.prime⟩
noncomputable def split : SplitData 869501 where
  t0 := Elkies28.K28Z021.datum450.translatedRoot
  t1 := Elkies28.K28Z021.datum451.translatedRoot
  t2 := Elkies28.K28Z021.datum452.translatedRoot
  exponent := Elkies28.K28Z021.datum450.exponent
  root0 := Elkies28.K28Z021.datum450.root
  root1 := Elkies28.K28Z021.datum451.root
  root2 := Elkies28.K28Z021.datum452.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145117)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68867, by decide⟩ ⟨68868, by decide⟩ ⟨68869, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145117) = [(68867, 2), (68868, 2), (68869, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum450 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum451 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum452 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum450 (mem344 Elkies28.K28Z021.datum450 hm0) ⟨68867, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum451 (mem344 Elkies28.K28Z021.datum451 hm1) ⟨68868, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum452 (mem344 Elkies28.K28Z021.datum452 hm2) ⟨68869, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145117

namespace Row145118
local instance : Fact (Nat.Prime 869563) := ⟨Elkies28.K28Z021.datum455.prime⟩
noncomputable def split : SplitData 869563 where
  t0 := Elkies28.K28Z021.datum455.translatedRoot
  t1 := Elkies28.K28Z021.datum456.translatedRoot
  t2 := Elkies28.K28Z021.datum457.translatedRoot
  exponent := Elkies28.K28Z021.datum455.exponent
  root0 := Elkies28.K28Z021.datum455.root
  root1 := Elkies28.K28Z021.datum456.root
  root2 := Elkies28.K28Z021.datum457.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145118)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68872, by decide⟩ ⟨68873, by decide⟩ ⟨68874, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145118) = [(68872, 2), (68873, 2), (68874, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum455 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum456 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum457 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum455 (mem344 Elkies28.K28Z021.datum455 hm0) ⟨68872, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum456 (mem344 Elkies28.K28Z021.datum456 hm1) ⟨68873, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum457 (mem344 Elkies28.K28Z021.datum457 hm2) ⟨68874, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145118

namespace Row145119
local instance : Fact (Nat.Prime 869707) := ⟨Elkies28.K28Z021.datum463.prime⟩
noncomputable def split : SplitData 869707 where
  t0 := Elkies28.K28Z021.datum463.translatedRoot
  t1 := Elkies28.K28Z021.datum464.translatedRoot
  t2 := Elkies28.K28Z021.datum465.translatedRoot
  exponent := Elkies28.K28Z021.datum463.exponent
  root0 := Elkies28.K28Z021.datum463.root
  root1 := Elkies28.K28Z021.datum464.root
  root2 := Elkies28.K28Z021.datum465.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145119)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68880, by decide⟩ ⟨68881, by decide⟩ ⟨68882, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145119) = [(68880, 2), (68881, 2), (68882, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum463 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum464 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum465 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum463 (mem344 Elkies28.K28Z021.datum463 hm0) ⟨68880, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum464 (mem344 Elkies28.K28Z021.datum464 hm1) ⟨68881, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum465 (mem344 Elkies28.K28Z021.datum465 hm2) ⟨68882, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145119

namespace Row145120
local instance : Fact (Nat.Prime 869717) := ⟨Elkies28.K28Z021.datum466.prime⟩
noncomputable def split : SplitData 869717 where
  t0 := Elkies28.K28Z021.datum466.translatedRoot
  t1 := Elkies28.K28Z021.datum467.translatedRoot
  t2 := Elkies28.K28Z021.datum468.translatedRoot
  exponent := Elkies28.K28Z021.datum466.exponent
  root0 := Elkies28.K28Z021.datum466.root
  root1 := Elkies28.K28Z021.datum467.root
  root2 := Elkies28.K28Z021.datum468.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145120)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68883, by decide⟩ ⟨68884, by decide⟩ ⟨68885, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145120) = [(68883, 2), (68884, 2), (68885, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum466 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum467 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum468 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum466 (mem344 Elkies28.K28Z021.datum466 hm0) ⟨68883, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum467 (mem344 Elkies28.K28Z021.datum467 hm1) ⟨68884, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum468 (mem344 Elkies28.K28Z021.datum468 hm2) ⟨68885, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145120

namespace Row145121
local instance : Fact (Nat.Prime 869773) := ⟨Elkies28.K28Z021.datum470.prime⟩
noncomputable def split : SplitData 869773 where
  t0 := Elkies28.K28Z021.datum470.translatedRoot
  t1 := Elkies28.K28Z021.datum471.translatedRoot
  t2 := Elkies28.K28Z021.datum472.translatedRoot
  exponent := Elkies28.K28Z021.datum470.exponent
  root0 := Elkies28.K28Z021.datum470.root
  root1 := Elkies28.K28Z021.datum471.root
  root2 := Elkies28.K28Z021.datum472.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145121)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68887, by decide⟩ ⟨68888, by decide⟩ ⟨68889, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145121) = [(68887, 2), (68888, 2), (68889, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum470 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum471 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum472 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum470 (mem344 Elkies28.K28Z021.datum470 hm0) ⟨68887, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum471 (mem344 Elkies28.K28Z021.datum471 hm1) ⟨68888, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum472 (mem344 Elkies28.K28Z021.datum472 hm2) ⟨68889, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145121

namespace Row145122
local instance : Fact (Nat.Prime 869779) := ⟨Elkies28.K28Z021.datum474.prime⟩
noncomputable def split : SplitData 869779 where
  t0 := Elkies28.K28Z021.datum474.translatedRoot
  t1 := Elkies28.K28Z021.datum475.translatedRoot
  t2 := Elkies28.K28Z021.datum476.translatedRoot
  exponent := Elkies28.K28Z021.datum474.exponent
  root0 := Elkies28.K28Z021.datum474.root
  root1 := Elkies28.K28Z021.datum475.root
  root2 := Elkies28.K28Z021.datum476.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145122)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68891, by decide⟩ ⟨68892, by decide⟩ ⟨68893, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145122) = [(68891, 2), (68892, 2), (68893, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum474 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum475 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum476 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum474 (mem344 Elkies28.K28Z021.datum474 hm0) ⟨68891, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum475 (mem344 Elkies28.K28Z021.datum475 hm1) ⟨68892, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum476 (mem344 Elkies28.K28Z021.datum476 hm2) ⟨68893, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145122

namespace Row145123
local instance : Fact (Nat.Prime 869807) := ⟨Elkies28.K28Z021.datum477.prime⟩
noncomputable def split : SplitData 869807 where
  t0 := Elkies28.K28Z021.datum477.translatedRoot
  t1 := Elkies28.K28Z021.datum478.translatedRoot
  t2 := Elkies28.K28Z021.datum479.translatedRoot
  exponent := Elkies28.K28Z021.datum477.exponent
  root0 := Elkies28.K28Z021.datum477.root
  root1 := Elkies28.K28Z021.datum478.root
  root2 := Elkies28.K28Z021.datum479.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145123)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68894, by decide⟩ ⟨68895, by decide⟩ ⟨68896, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145123) = [(68894, 2), (68895, 2), (68896, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum477 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum478 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum479 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum477 (mem344 Elkies28.K28Z021.datum477 hm0) ⟨68894, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum478 (mem344 Elkies28.K28Z021.datum478 hm1) ⟨68895, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum479 (mem344 Elkies28.K28Z021.datum479 hm2) ⟨68896, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145123

namespace Row145124
local instance : Fact (Nat.Prime 869849) := ⟨Elkies28.K28Z021.datum481.prime⟩
noncomputable def split : SplitData 869849 where
  t0 := Elkies28.K28Z021.datum481.translatedRoot
  t1 := Elkies28.K28Z021.datum482.translatedRoot
  t2 := Elkies28.K28Z021.datum483.translatedRoot
  exponent := Elkies28.K28Z021.datum481.exponent
  root0 := Elkies28.K28Z021.datum481.root
  root1 := Elkies28.K28Z021.datum482.root
  root2 := Elkies28.K28Z021.datum483.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145124)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68898, by decide⟩ ⟨68899, by decide⟩ ⟨68900, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145124) = [(68898, 2), (68899, 2), (68900, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum481 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum482 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum483 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum481 (mem344 Elkies28.K28Z021.datum481 hm0) ⟨68898, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum482 (mem344 Elkies28.K28Z021.datum482 hm1) ⟨68899, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum483 (mem344 Elkies28.K28Z021.datum483 hm2) ⟨68900, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145124

namespace Row145125
local instance : Fact (Nat.Prime 869887) := ⟨Elkies28.K28Z021.datum486.prime⟩
noncomputable def split : SplitData 869887 where
  t0 := Elkies28.K28Z021.datum486.translatedRoot
  t1 := Elkies28.K28Z021.datum487.translatedRoot
  t2 := Elkies28.K28Z021.datum488.translatedRoot
  exponent := Elkies28.K28Z021.datum486.exponent
  root0 := Elkies28.K28Z021.datum486.root
  root1 := Elkies28.K28Z021.datum487.root
  root2 := Elkies28.K28Z021.datum488.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145125)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68903, by decide⟩ ⟨68904, by decide⟩ ⟨68905, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145125) = [(68903, 2), (68904, 2), (68905, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum486 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum487 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum488 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum486 (mem344 Elkies28.K28Z021.datum486 hm0) ⟨68903, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum487 (mem344 Elkies28.K28Z021.datum487 hm1) ⟨68904, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum488 (mem344 Elkies28.K28Z021.datum488 hm2) ⟨68905, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145125

namespace Row145126
local instance : Fact (Nat.Prime 869893) := ⟨Elkies28.K28Z021.datum489.prime⟩
noncomputable def split : SplitData 869893 where
  t0 := Elkies28.K28Z021.datum489.translatedRoot
  t1 := Elkies28.K28Z021.datum490.translatedRoot
  t2 := Elkies28.K28Z021.datum491.translatedRoot
  exponent := Elkies28.K28Z021.datum489.exponent
  root0 := Elkies28.K28Z021.datum489.root
  root1 := Elkies28.K28Z021.datum490.root
  root2 := Elkies28.K28Z021.datum491.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145126)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68906, by decide⟩ ⟨68907, by decide⟩ ⟨68908, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145126) = [(68906, 2), (68907, 2), (68908, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum489 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum490 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum491 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum489 (mem344 Elkies28.K28Z021.datum489 hm0) ⟨68906, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum490 (mem344 Elkies28.K28Z021.datum490 hm1) ⟨68907, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum491 (mem344 Elkies28.K28Z021.datum491 hm2) ⟨68908, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145126

namespace Row145127
local instance : Fact (Nat.Prime 870013) := ⟨Elkies28.K28Z021.datum496.prime⟩
noncomputable def split : SplitData 870013 where
  t0 := Elkies28.K28Z021.datum496.translatedRoot
  t1 := Elkies28.K28Z021.datum497.translatedRoot
  t2 := Elkies28.K28Z021.datum498.translatedRoot
  exponent := Elkies28.K28Z021.datum496.exponent
  root0 := Elkies28.K28Z021.datum496.root
  root1 := Elkies28.K28Z021.datum497.root
  root2 := Elkies28.K28Z021.datum498.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145127)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68913, by decide⟩ ⟨68914, by decide⟩ ⟨68915, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145127) = [(68913, 2), (68914, 2), (68915, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum496 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum497 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum498 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum496 (mem344 Elkies28.K28Z021.datum496 hm0) ⟨68913, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum497 (mem344 Elkies28.K28Z021.datum497 hm1) ⟨68914, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum498 (mem344 Elkies28.K28Z021.datum498 hm2) ⟨68915, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145127

namespace Row145128
local instance : Fact (Nat.Prime 870047) := ⟨Elkies28.K28Z021.datum500.prime⟩
noncomputable def split : SplitData 870047 where
  t0 := Elkies28.K28Z021.datum500.translatedRoot
  t1 := Elkies28.K28Z021.datum501.translatedRoot
  t2 := Elkies28.K28Z021.datum502.translatedRoot
  exponent := Elkies28.K28Z021.datum500.exponent
  root0 := Elkies28.K28Z021.datum500.root
  root1 := Elkies28.K28Z021.datum501.root
  root2 := Elkies28.K28Z021.datum502.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145128)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68917, by decide⟩ ⟨68918, by decide⟩ ⟨68919, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145128) = [(68917, 2), (68918, 2), (68919, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum500 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum501 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum502 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum500 (mem344 Elkies28.K28Z021.datum500 hm0) ⟨68917, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum501 (mem344 Elkies28.K28Z021.datum501 hm1) ⟨68918, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum502 (mem344 Elkies28.K28Z021.datum502 hm2) ⟨68919, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145128

namespace Row145129
local instance : Fact (Nat.Prime 870049) := ⟨Elkies28.K28Z021.datum503.prime⟩
noncomputable def split : SplitData 870049 where
  t0 := Elkies28.K28Z021.datum503.translatedRoot
  t1 := Elkies28.K28Z021.datum504.translatedRoot
  t2 := Elkies28.K28Z021.datum505.translatedRoot
  exponent := Elkies28.K28Z021.datum503.exponent
  root0 := Elkies28.K28Z021.datum503.root
  root1 := Elkies28.K28Z021.datum504.root
  root2 := Elkies28.K28Z021.datum505.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145129)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68920, by decide⟩ ⟨68921, by decide⟩ ⟨68922, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145129) = [(68920, 2), (68921, 2), (68922, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum503 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum504 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum505 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum503 (mem344 Elkies28.K28Z021.datum503 hm0) ⟨68920, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum504 (mem344 Elkies28.K28Z021.datum504 hm1) ⟨68921, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum505 (mem344 Elkies28.K28Z021.datum505 hm2) ⟨68922, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145129

namespace Row145130
local instance : Fact (Nat.Prime 870109) := ⟨Elkies28.K28Z021.datum509.prime⟩
noncomputable def split : SplitData 870109 where
  t0 := Elkies28.K28Z021.datum509.translatedRoot
  t1 := Elkies28.K28Z021.datum510.translatedRoot
  t2 := Elkies28.K28Z021.datum511.translatedRoot
  exponent := Elkies28.K28Z021.datum509.exponent
  root0 := Elkies28.K28Z021.datum509.root
  root1 := Elkies28.K28Z021.datum510.root
  root2 := Elkies28.K28Z021.datum511.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145130)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68926, by decide⟩ ⟨68927, by decide⟩ ⟨68928, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145130) = [(68926, 2), (68927, 2), (68928, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum509 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum510 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum511 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum509 (mem344 Elkies28.K28Z021.datum509 hm0) ⟨68926, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum510 (mem344 Elkies28.K28Z021.datum510 hm1) ⟨68927, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum511 (mem344 Elkies28.K28Z021.datum511 hm2) ⟨68928, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145130

namespace Row145131
local instance : Fact (Nat.Prime 870127) := ⟨Elkies28.K28Z021.datum512.prime⟩
noncomputable def split : SplitData 870127 where
  t0 := Elkies28.K28Z021.datum512.translatedRoot
  t1 := Elkies28.K28Z021.datum513.translatedRoot
  t2 := Elkies28.K28Z021.datum514.translatedRoot
  exponent := Elkies28.K28Z021.datum512.exponent
  root0 := Elkies28.K28Z021.datum512.root
  root1 := Elkies28.K28Z021.datum513.root
  root2 := Elkies28.K28Z021.datum514.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145131)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68929, by decide⟩ ⟨68930, by decide⟩ ⟨68931, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145131) = [(68929, 2), (68930, 2), (68931, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum512 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum513 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum514 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum512 (mem344 Elkies28.K28Z021.datum512 hm0) ⟨68929, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum513 (mem344 Elkies28.K28Z021.datum513 hm1) ⟨68930, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum514 (mem344 Elkies28.K28Z021.datum514 hm2) ⟨68931, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145131

namespace Row145132
local instance : Fact (Nat.Prime 870151) := ⟨Elkies28.K28Z021.datum517.prime⟩
noncomputable def split : SplitData 870151 where
  t0 := Elkies28.K28Z021.datum517.translatedRoot
  t1 := Elkies28.K28Z021.datum518.translatedRoot
  t2 := Elkies28.K28Z021.datum519.translatedRoot
  exponent := Elkies28.K28Z021.datum517.exponent
  root0 := Elkies28.K28Z021.datum517.root
  root1 := Elkies28.K28Z021.datum518.root
  root2 := Elkies28.K28Z021.datum519.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145132)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68934, by decide⟩ ⟨68935, by decide⟩ ⟨68936, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145132) = [(68934, 2), (68935, 2), (68936, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum517 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum518 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum519 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum517 (mem344 Elkies28.K28Z021.datum517 hm0) ⟨68934, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum518 (mem344 Elkies28.K28Z021.datum518 hm1) ⟨68935, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum519 (mem344 Elkies28.K28Z021.datum519 hm2) ⟨68936, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145132

namespace Row145133
local instance : Fact (Nat.Prime 870169) := ⟨Elkies28.K28Z021.datum521.prime⟩
noncomputable def split : SplitData 870169 where
  t0 := Elkies28.K28Z021.datum521.translatedRoot
  t1 := Elkies28.K28Z021.datum522.translatedRoot
  t2 := Elkies28.K28Z021.datum523.translatedRoot
  exponent := Elkies28.K28Z021.datum521.exponent
  root0 := Elkies28.K28Z021.datum521.root
  root1 := Elkies28.K28Z021.datum522.root
  root2 := Elkies28.K28Z021.datum523.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145133)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68938, by decide⟩ ⟨68939, by decide⟩ ⟨68940, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145133) = [(68938, 2), (68939, 2), (68940, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum521 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum522 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum523 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum521 (mem344 Elkies28.K28Z021.datum521 hm0) ⟨68938, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum522 (mem344 Elkies28.K28Z021.datum522 hm1) ⟨68939, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum523 (mem344 Elkies28.K28Z021.datum523 hm2) ⟨68940, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145133

namespace Row145134
local instance : Fact (Nat.Prime 870241) := ⟨Elkies28.K28Z021.datum530.prime⟩
noncomputable def split : SplitData 870241 where
  t0 := Elkies28.K28Z021.datum530.translatedRoot
  t1 := Elkies28.K28Z021.datum531.translatedRoot
  t2 := Elkies28.K28Z021.datum532.translatedRoot
  exponent := Elkies28.K28Z021.datum530.exponent
  root0 := Elkies28.K28Z021.datum530.root
  root1 := Elkies28.K28Z021.datum531.root
  root2 := Elkies28.K28Z021.datum532.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145134)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68947, by decide⟩ ⟨68948, by decide⟩ ⟨68949, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145134) = [(68947, 2), (68948, 2), (68949, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum530 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum531 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum532 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum530 (mem344 Elkies28.K28Z021.datum530 hm0) ⟨68947, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum531 (mem344 Elkies28.K28Z021.datum531 hm1) ⟨68948, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum532 (mem344 Elkies28.K28Z021.datum532 hm2) ⟨68949, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145134

namespace Row145135
local instance : Fact (Nat.Prime 870391) := ⟨Elkies28.K28Z021.datum534.prime⟩
noncomputable def split : SplitData 870391 where
  t0 := Elkies28.K28Z021.datum534.translatedRoot
  t1 := Elkies28.K28Z021.datum535.translatedRoot
  t2 := Elkies28.K28Z021.datum536.translatedRoot
  exponent := Elkies28.K28Z021.datum534.exponent
  root0 := Elkies28.K28Z021.datum534.root
  root1 := Elkies28.K28Z021.datum535.root
  root2 := Elkies28.K28Z021.datum536.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145135)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68951, by decide⟩ ⟨68952, by decide⟩ ⟨68953, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145135) = [(68951, 2), (68952, 2), (68953, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum534 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum535 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum536 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum534 (mem344 Elkies28.K28Z021.datum534 hm0) ⟨68951, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum535 (mem344 Elkies28.K28Z021.datum535 hm1) ⟨68952, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum536 (mem344 Elkies28.K28Z021.datum536 hm2) ⟨68953, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145135

namespace Row145136
local instance : Fact (Nat.Prime 870517) := ⟨Elkies28.K28Z021.datum545.prime⟩
noncomputable def split : SplitData 870517 where
  t0 := Elkies28.K28Z021.datum545.translatedRoot
  t1 := Elkies28.K28Z021.datum546.translatedRoot
  t2 := Elkies28.K28Z021.datum547.translatedRoot
  exponent := Elkies28.K28Z021.datum545.exponent
  root0 := Elkies28.K28Z021.datum545.root
  root1 := Elkies28.K28Z021.datum546.root
  root2 := Elkies28.K28Z021.datum547.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145136)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68962, by decide⟩ ⟨68963, by decide⟩ ⟨68964, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145136) = [(68962, 2), (68963, 2), (68964, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum545 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum546 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum547 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum545 (mem344 Elkies28.K28Z021.datum545 hm0) ⟨68962, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum546 (mem344 Elkies28.K28Z021.datum546 hm1) ⟨68963, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum547 (mem344 Elkies28.K28Z021.datum547 hm2) ⟨68964, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145136

namespace Row145137
local instance : Fact (Nat.Prime 870533) := ⟨Elkies28.K28Z021.datum548.prime⟩
noncomputable def split : SplitData 870533 where
  t0 := Elkies28.K28Z021.datum548.translatedRoot
  t1 := Elkies28.K28Z021.datum549.translatedRoot
  t2 := Elkies28.K28Z021.datum550.translatedRoot
  exponent := Elkies28.K28Z021.datum548.exponent
  root0 := Elkies28.K28Z021.datum548.root
  root1 := Elkies28.K28Z021.datum549.root
  root2 := Elkies28.K28Z021.datum550.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145137)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68965, by decide⟩ ⟨68966, by decide⟩ ⟨68967, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145137) = [(68965, 2), (68966, 2), (68967, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum548 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum549 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum550 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum548 (mem344 Elkies28.K28Z021.datum548 hm0) ⟨68965, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum549 (mem344 Elkies28.K28Z021.datum549 hm1) ⟨68966, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum550 (mem344 Elkies28.K28Z021.datum550 hm2) ⟨68967, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145137

namespace Row145138
local instance : Fact (Nat.Prime 870589) := ⟨Elkies28.K28Z021.datum553.prime⟩
noncomputable def split : SplitData 870589 where
  t0 := Elkies28.K28Z021.datum553.translatedRoot
  t1 := Elkies28.K28Z021.datum554.translatedRoot
  t2 := Elkies28.K28Z021.datum555.translatedRoot
  exponent := Elkies28.K28Z021.datum553.exponent
  root0 := Elkies28.K28Z021.datum553.root
  root1 := Elkies28.K28Z021.datum554.root
  root2 := Elkies28.K28Z021.datum555.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145138)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68970, by decide⟩ ⟨68971, by decide⟩ ⟨68972, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145138) = [(68970, 2), (68971, 2), (68972, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum553 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum554 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum555 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum553 (mem344 Elkies28.K28Z021.datum553 hm0) ⟨68970, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum554 (mem344 Elkies28.K28Z021.datum554 hm1) ⟨68971, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum555 (mem344 Elkies28.K28Z021.datum555 hm2) ⟨68972, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145138

namespace Row145139
local instance : Fact (Nat.Prime 870601) := ⟨Elkies28.K28Z021.datum556.prime⟩
noncomputable def split : SplitData 870601 where
  t0 := Elkies28.K28Z021.datum556.translatedRoot
  t1 := Elkies28.K28Z021.datum557.translatedRoot
  t2 := Elkies28.K28Z021.datum558.translatedRoot
  exponent := Elkies28.K28Z021.datum556.exponent
  root0 := Elkies28.K28Z021.datum556.root
  root1 := Elkies28.K28Z021.datum557.root
  root2 := Elkies28.K28Z021.datum558.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145139)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68973, by decide⟩ ⟨68974, by decide⟩ ⟨68975, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145139) = [(68973, 2), (68974, 2), (68975, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum556 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum557 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum558 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum556 (mem344 Elkies28.K28Z021.datum556 hm0) ⟨68973, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum557 (mem344 Elkies28.K28Z021.datum557 hm1) ⟨68974, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum558 (mem344 Elkies28.K28Z021.datum558 hm2) ⟨68975, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145139

namespace Row145140
local instance : Fact (Nat.Prime 870641) := ⟨Elkies28.K28Z021.datum561.prime⟩
noncomputable def split : SplitData 870641 where
  t0 := Elkies28.K28Z021.datum561.translatedRoot
  t1 := Elkies28.K28Z021.datum562.translatedRoot
  t2 := Elkies28.K28Z021.datum563.translatedRoot
  exponent := Elkies28.K28Z021.datum561.exponent
  root0 := Elkies28.K28Z021.datum561.root
  root1 := Elkies28.K28Z021.datum562.root
  root2 := Elkies28.K28Z021.datum563.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145140)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68978, by decide⟩ ⟨68979, by decide⟩ ⟨68980, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145140) = [(68978, 2), (68979, 2), (68980, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum561 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum562 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum563 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum561 (mem344 Elkies28.K28Z021.datum561 hm0) ⟨68978, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum562 (mem344 Elkies28.K28Z021.datum562 hm1) ⟨68979, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum563 (mem344 Elkies28.K28Z021.datum563 hm2) ⟨68980, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145140

namespace Row145141
local instance : Fact (Nat.Prime 870743) := ⟨Elkies28.K28Z021.datum568.prime⟩
noncomputable def split : SplitData 870743 where
  t0 := Elkies28.K28Z021.datum568.translatedRoot
  t1 := Elkies28.K28Z021.datum569.translatedRoot
  t2 := Elkies28.K28Z021.datum570.translatedRoot
  exponent := Elkies28.K28Z021.datum568.exponent
  root0 := Elkies28.K28Z021.datum568.root
  root1 := Elkies28.K28Z021.datum569.root
  root2 := Elkies28.K28Z021.datum570.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145141)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68985, by decide⟩ ⟨68986, by decide⟩ ⟨68987, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145141) = [(68985, 2), (68986, 2), (68987, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum568 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum569 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum570 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum568 (mem344 Elkies28.K28Z021.datum568 hm0) ⟨68985, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum569 (mem344 Elkies28.K28Z021.datum569 hm1) ⟨68986, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum570 (mem344 Elkies28.K28Z021.datum570 hm2) ⟨68987, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145141

namespace Row145142
local instance : Fact (Nat.Prime 870871) := ⟨Elkies28.K28Z021.datum577.prime⟩
noncomputable def split : SplitData 870871 where
  t0 := Elkies28.K28Z021.datum577.translatedRoot
  t1 := Elkies28.K28Z021.datum578.translatedRoot
  t2 := Elkies28.K28Z021.datum579.translatedRoot
  exponent := Elkies28.K28Z021.datum577.exponent
  root0 := Elkies28.K28Z021.datum577.root
  root1 := Elkies28.K28Z021.datum578.root
  root2 := Elkies28.K28Z021.datum579.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145142)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68994, by decide⟩ ⟨68995, by decide⟩ ⟨68996, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145142) = [(68994, 2), (68995, 2), (68996, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum577 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum578 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum579 ∈ Elkies28.K28C344.rawData := by simp [Elkies28.K28C344.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum577 (mem344 Elkies28.K28Z021.datum577 hm0) ⟨68994, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum578 (mem344 Elkies28.K28Z021.datum578 hm1) ⟨68995, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum579 (mem344 Elkies28.K28Z021.datum579 hm2) ⟨68996, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145142

namespace Row145143
local instance : Fact (Nat.Prime 870983) := ⟨Elkies28.K28Z021.datum585.prime⟩
noncomputable def split : SplitData 870983 where
  t0 := Elkies28.K28Z021.datum585.translatedRoot
  t1 := Elkies28.K28Z021.datum586.translatedRoot
  t2 := Elkies28.K28Z021.datum587.translatedRoot
  exponent := Elkies28.K28Z021.datum585.exponent
  root0 := Elkies28.K28Z021.datum585.root
  root1 := Elkies28.K28Z021.datum586.root
  root2 := Elkies28.K28Z021.datum587.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145143)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69002, by decide⟩ ⟨69003, by decide⟩ ⟨69004, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145143) = [(69002, 2), (69003, 2), (69004, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum585 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum586 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum587 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum585 (mem345 Elkies28.K28Z021.datum585 hm0) ⟨69002, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum586 (mem345 Elkies28.K28Z021.datum586 hm1) ⟨69003, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum587 (mem345 Elkies28.K28Z021.datum587 hm2) ⟨69004, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145143

namespace Row145144
local instance : Fact (Nat.Prime 871163) := ⟨Elkies28.K28Z021.datum594.prime⟩
noncomputable def split : SplitData 871163 where
  t0 := Elkies28.K28Z021.datum594.translatedRoot
  t1 := Elkies28.K28Z021.datum595.translatedRoot
  t2 := Elkies28.K28Z021.datum596.translatedRoot
  exponent := Elkies28.K28Z021.datum594.exponent
  root0 := Elkies28.K28Z021.datum594.root
  root1 := Elkies28.K28Z021.datum595.root
  root2 := Elkies28.K28Z021.datum596.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145144)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69011, by decide⟩ ⟨69012, by decide⟩ ⟨69013, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145144) = [(69011, 2), (69012, 2), (69013, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum594 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum595 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum596 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum594 (mem345 Elkies28.K28Z021.datum594 hm0) ⟨69011, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum595 (mem345 Elkies28.K28Z021.datum595 hm1) ⟨69012, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum596 (mem345 Elkies28.K28Z021.datum596 hm2) ⟨69013, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145144

namespace Row145145
local instance : Fact (Nat.Prime 871229) := ⟨Elkies28.K28Z021.datum599.prime⟩
noncomputable def split : SplitData 871229 where
  t0 := Elkies28.K28Z021.datum599.translatedRoot
  t1 := Elkies28.K28Z021.datum600.translatedRoot
  t2 := Elkies28.K28Z021.datum601.translatedRoot
  exponent := Elkies28.K28Z021.datum599.exponent
  root0 := Elkies28.K28Z021.datum599.root
  root1 := Elkies28.K28Z021.datum600.root
  root2 := Elkies28.K28Z021.datum601.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145145)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69016, by decide⟩ ⟨69017, by decide⟩ ⟨69018, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145145) = [(69016, 2), (69017, 2), (69018, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum599 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum600 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum601 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum599 (mem345 Elkies28.K28Z021.datum599 hm0) ⟨69016, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum600 (mem345 Elkies28.K28Z021.datum600 hm1) ⟨69017, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum601 (mem345 Elkies28.K28Z021.datum601 hm2) ⟨69018, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145145

namespace Row145146
local instance : Fact (Nat.Prime 871231) := ⟨Elkies28.K28Z021.datum602.prime⟩
noncomputable def split : SplitData 871231 where
  t0 := Elkies28.K28Z021.datum602.translatedRoot
  t1 := Elkies28.K28Z021.datum603.translatedRoot
  t2 := Elkies28.K28Z021.datum604.translatedRoot
  exponent := Elkies28.K28Z021.datum602.exponent
  root0 := Elkies28.K28Z021.datum602.root
  root1 := Elkies28.K28Z021.datum603.root
  root2 := Elkies28.K28Z021.datum604.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145146)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69019, by decide⟩ ⟨69020, by decide⟩ ⟨69021, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145146) = [(69019, 2), (69020, 2), (69021, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum602 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum603 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum604 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum602 (mem345 Elkies28.K28Z021.datum602 hm0) ⟨69019, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum603 (mem345 Elkies28.K28Z021.datum603 hm1) ⟨69020, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum604 (mem345 Elkies28.K28Z021.datum604 hm2) ⟨69021, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145146

namespace Row145147
local instance : Fact (Nat.Prime 871259) := ⟨Elkies28.K28Z021.datum605.prime⟩
noncomputable def split : SplitData 871259 where
  t0 := Elkies28.K28Z021.datum605.translatedRoot
  t1 := Elkies28.K28Z021.datum606.translatedRoot
  t2 := Elkies28.K28Z021.datum607.translatedRoot
  exponent := Elkies28.K28Z021.datum605.exponent
  root0 := Elkies28.K28Z021.datum605.root
  root1 := Elkies28.K28Z021.datum606.root
  root2 := Elkies28.K28Z021.datum607.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145147)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨69022, by decide⟩ ⟨69023, by decide⟩ ⟨69024, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145147) = [(69022, 2), (69023, 2), (69024, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum605 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum606 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum607 ∈ Elkies28.K28C345.rawData := by simp [Elkies28.K28C345.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum605 (mem345 Elkies28.K28Z021.datum605 hm0) ⟨69022, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum606 (mem345 Elkies28.K28Z021.datum606 hm1) ⟨69023, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum607 (mem345 Elkies28.K28Z021.datum607 hm2) ⟨69024, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145147

def part000 : List (Fin 149155) := [rowFin 145048, rowFin 145049, rowFin 145050, rowFin 145051, rowFin 145052, rowFin 145053, rowFin 145054, rowFin 145055, rowFin 145056, rowFin 145057]

def part001 : List (Fin 149155) := [rowFin 145058, rowFin 145059, rowFin 145060, rowFin 145061, rowFin 145062, rowFin 145063, rowFin 145064, rowFin 145065, rowFin 145066, rowFin 145067]

def part002 : List (Fin 149155) := [rowFin 145068, rowFin 145069, rowFin 145070, rowFin 145071, rowFin 145072, rowFin 145073, rowFin 145074, rowFin 145075, rowFin 145076, rowFin 145077]

def part003 : List (Fin 149155) := [rowFin 145078, rowFin 145079, rowFin 145080, rowFin 145081, rowFin 145082, rowFin 145083, rowFin 145084, rowFin 145085, rowFin 145086, rowFin 145087]

def part004 : List (Fin 149155) := [rowFin 145088, rowFin 145089, rowFin 145090, rowFin 145091, rowFin 145092, rowFin 145093, rowFin 145094, rowFin 145095, rowFin 145096, rowFin 145097]

def part005 : List (Fin 149155) := [rowFin 145098, rowFin 145099, rowFin 145100, rowFin 145101, rowFin 145102, rowFin 145103, rowFin 145104, rowFin 145105, rowFin 145106, rowFin 145107]

def part006 : List (Fin 149155) := [rowFin 145108, rowFin 145109, rowFin 145110, rowFin 145111, rowFin 145112, rowFin 145113, rowFin 145114, rowFin 145115, rowFin 145116, rowFin 145117]

def part007 : List (Fin 149155) := [rowFin 145118, rowFin 145119, rowFin 145120, rowFin 145121, rowFin 145122, rowFin 145123, rowFin 145124, rowFin 145125, rowFin 145126, rowFin 145127]

def part008 : List (Fin 149155) := [rowFin 145128, rowFin 145129, rowFin 145130, rowFin 145131, rowFin 145132, rowFin 145133, rowFin 145134, rowFin 145135, rowFin 145136, rowFin 145137]

def part009 : List (Fin 149155) := [rowFin 145138, rowFin 145139, rowFin 145140, rowFin 145141, rowFin 145142, rowFin 145143, rowFin 145144, rowFin 145145, rowFin 145146, rowFin 145147]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145048.done (And.intro Row145049.done (And.intro Row145050.done (And.intro Row145051.done (And.intro Row145052.done (And.intro Row145053.done (And.intro Row145054.done (And.intro Row145055.done (And.intro Row145056.done (Row145057.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145058.done (And.intro Row145059.done (And.intro Row145060.done (And.intro Row145061.done (And.intro Row145062.done (And.intro Row145063.done (And.intro Row145064.done (And.intro Row145065.done (And.intro Row145066.done (Row145067.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145068.done (And.intro Row145069.done (And.intro Row145070.done (And.intro Row145071.done (And.intro Row145072.done (And.intro Row145073.done (And.intro Row145074.done (And.intro Row145075.done (And.intro Row145076.done (Row145077.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145078.done (And.intro Row145079.done (And.intro Row145080.done (And.intro Row145081.done (And.intro Row145082.done (And.intro Row145083.done (And.intro Row145084.done (And.intro Row145085.done (And.intro Row145086.done (Row145087.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145088.done (And.intro Row145089.done (And.intro Row145090.done (And.intro Row145091.done (And.intro Row145092.done (And.intro Row145093.done (And.intro Row145094.done (And.intro Row145095.done (And.intro Row145096.done (Row145097.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145098.done (And.intro Row145099.done (And.intro Row145100.done (And.intro Row145101.done (And.intro Row145102.done (And.intro Row145103.done (And.intro Row145104.done (And.intro Row145105.done (And.intro Row145106.done (Row145107.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145108.done (And.intro Row145109.done (And.intro Row145110.done (And.intro Row145111.done (And.intro Row145112.done (And.intro Row145113.done (And.intro Row145114.done (And.intro Row145115.done (And.intro Row145116.done (Row145117.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145118.done (And.intro Row145119.done (And.intro Row145120.done (And.intro Row145121.done (And.intro Row145122.done (And.intro Row145123.done (And.intro Row145124.done (And.intro Row145125.done (And.intro Row145126.done (Row145127.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145128.done (And.intro Row145129.done (And.intro Row145130.done (And.intro Row145131.done (And.intro Row145132.done (And.intro Row145133.done (And.intro Row145134.done (And.intro Row145135.done (And.intro Row145136.done (Row145137.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145138.done (And.intro Row145139.done (And.intro Row145140.done (And.intro Row145141.done (And.intro Row145142.done (And.intro Row145143.done (And.intro Row145144.done (And.intro Row145145.done (And.intro Row145146.done (Row145147.done)))))))))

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
end Elkies28.ScalarShards.G115
