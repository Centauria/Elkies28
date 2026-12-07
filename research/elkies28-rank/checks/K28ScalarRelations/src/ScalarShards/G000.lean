import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28R000
import roots.K28R001
import roots.K28R002

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G000
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem000 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C000.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N000.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))))))))))))))))))))

private lemma mem001 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C001.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N000.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))))))))

private lemma mem002 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C002.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N000.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))))))

private lemma mem003 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C003.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N000.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))))))

namespace Row133645
local instance : Fact (Nat.Prime 41) := ⟨Elkies28.K28R000.datum002.prime⟩
noncomputable def split : SplitData 41 where
  t0 := Elkies28.K28R000.datum002.translatedRoot
  t1 := Elkies28.K28R000.datum003.translatedRoot
  t2 := Elkies28.K28R000.datum004.translatedRoot
  exponent := Elkies28.K28R000.datum002.exponent
  root0 := Elkies28.K28R000.datum002.root
  root1 := Elkies28.K28R000.datum003.root
  root2 := Elkies28.K28R000.datum004.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133645)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17, by decide⟩ ⟨18, by decide⟩ ⟨19, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133645) = [(17, 2), (18, 2), (19, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum002 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum003 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum004 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R000.datum002 (mem000 Elkies28.K28R000.datum002 hm0) ⟨17, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R000.datum003 (mem000 Elkies28.K28R000.datum003 hm1) ⟨18, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R000.datum004 (mem000 Elkies28.K28R000.datum004 hm2) ⟨19, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133645

namespace Row133646
local instance : Fact (Nat.Prime 59) := ⟨Elkies28.K28R000.datum007.prime⟩
noncomputable def split : SplitData 59 where
  t0 := Elkies28.K28R000.datum007.translatedRoot
  t1 := Elkies28.K28R000.datum008.translatedRoot
  t2 := Elkies28.K28R000.datum009.translatedRoot
  exponent := Elkies28.K28R000.datum007.exponent
  root0 := Elkies28.K28R000.datum007.root
  root1 := Elkies28.K28R000.datum008.root
  root2 := Elkies28.K28R000.datum009.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133646)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨22, by decide⟩ ⟨23, by decide⟩ ⟨24, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133646) = [(22, 2), (23, 2), (24, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum007 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum008 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum009 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R000.datum007 (mem000 Elkies28.K28R000.datum007 hm0) ⟨22, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R000.datum008 (mem000 Elkies28.K28R000.datum008 hm1) ⟨23, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R000.datum009 (mem000 Elkies28.K28R000.datum009 hm2) ⟨24, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133646

namespace Row133647
local instance : Fact (Nat.Prime 107) := ⟨Elkies28.K28R000.datum016.prime⟩
noncomputable def split : SplitData 107 where
  t0 := Elkies28.K28R000.datum016.translatedRoot
  t1 := Elkies28.K28R000.datum017.translatedRoot
  t2 := Elkies28.K28R000.datum018.translatedRoot
  exponent := Elkies28.K28R000.datum016.exponent
  root0 := Elkies28.K28R000.datum016.root
  root1 := Elkies28.K28R000.datum017.root
  root2 := Elkies28.K28R000.datum018.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133647)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31, by decide⟩ ⟨32, by decide⟩ ⟨33, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133647) = [(31, 2), (32, 2), (33, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum016 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum017 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum018 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R000.datum016 (mem000 Elkies28.K28R000.datum016 hm0) ⟨31, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R000.datum017 (mem000 Elkies28.K28R000.datum017 hm1) ⟨32, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R000.datum018 (mem000 Elkies28.K28R000.datum018 hm2) ⟨33, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133647

namespace Row133648
local instance : Fact (Nat.Prime 131) := ⟨Elkies28.K28R000.datum020.prime⟩
noncomputable def split : SplitData 131 where
  t0 := Elkies28.K28R000.datum020.translatedRoot
  t1 := Elkies28.K28R000.datum021.translatedRoot
  t2 := Elkies28.K28R000.datum022.translatedRoot
  exponent := Elkies28.K28R000.datum020.exponent
  root0 := Elkies28.K28R000.datum020.root
  root1 := Elkies28.K28R000.datum021.root
  root2 := Elkies28.K28R000.datum022.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133648)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35, by decide⟩ ⟨36, by decide⟩ ⟨37, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133648) = [(35, 2), (36, 2), (37, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum020 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum021 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum022 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R000.datum020 (mem000 Elkies28.K28R000.datum020 hm0) ⟨35, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R000.datum021 (mem000 Elkies28.K28R000.datum021 hm1) ⟨36, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R000.datum022 (mem000 Elkies28.K28R000.datum022 hm2) ⟨37, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133648

namespace Row133649
local instance : Fact (Nat.Prime 137) := ⟨Elkies28.K28R000.datum023.prime⟩
noncomputable def split : SplitData 137 where
  t0 := Elkies28.K28R000.datum023.translatedRoot
  t1 := Elkies28.K28R000.datum024.translatedRoot
  t2 := Elkies28.K28R000.datum025.translatedRoot
  exponent := Elkies28.K28R000.datum023.exponent
  root0 := Elkies28.K28R000.datum023.root
  root1 := Elkies28.K28R000.datum024.root
  root2 := Elkies28.K28R000.datum025.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133649)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38, by decide⟩ ⟨39, by decide⟩ ⟨40, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133649) = [(38, 2), (39, 2), (40, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum023 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum024 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum025 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R000.datum023 (mem000 Elkies28.K28R000.datum023 hm0) ⟨38, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R000.datum024 (mem000 Elkies28.K28R000.datum024 hm1) ⟨39, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R000.datum025 (mem000 Elkies28.K28R000.datum025 hm2) ⟨40, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133649

namespace Row133650
local instance : Fact (Nat.Prime 211) := ⟨Elkies28.K28R000.datum033.prime⟩
noncomputable def split : SplitData 211 where
  t0 := Elkies28.K28R000.datum033.translatedRoot
  t1 := Elkies28.K28R000.datum034.translatedRoot
  t2 := Elkies28.K28R000.datum035.translatedRoot
  exponent := Elkies28.K28R000.datum033.exponent
  root0 := Elkies28.K28R000.datum033.root
  root1 := Elkies28.K28R000.datum034.root
  root2 := Elkies28.K28R000.datum035.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133650)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48, by decide⟩ ⟨49, by decide⟩ ⟨50, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133650) = [(48, 2), (49, 2), (50, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum033 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum034 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum035 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R000.datum033 (mem000 Elkies28.K28R000.datum033 hm0) ⟨48, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R000.datum034 (mem000 Elkies28.K28R000.datum034 hm1) ⟨49, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R000.datum035 (mem000 Elkies28.K28R000.datum035 hm2) ⟨50, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133650

namespace Row133651
local instance : Fact (Nat.Prime 251) := ⟨Elkies28.K28R000.datum039.prime⟩
noncomputable def split : SplitData 251 where
  t0 := Elkies28.K28R000.datum039.translatedRoot
  t1 := Elkies28.K28R000.datum040.translatedRoot
  t2 := Elkies28.K28R000.datum041.translatedRoot
  exponent := Elkies28.K28R000.datum039.exponent
  root0 := Elkies28.K28R000.datum039.root
  root1 := Elkies28.K28R000.datum040.root
  root2 := Elkies28.K28R000.datum041.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133651)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54, by decide⟩ ⟨55, by decide⟩ ⟨56, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133651) = [(54, 2), (55, 2), (56, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum039 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum040 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum041 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R000.datum039 (mem000 Elkies28.K28R000.datum039 hm0) ⟨54, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R000.datum040 (mem000 Elkies28.K28R000.datum040 hm1) ⟨55, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R000.datum041 (mem000 Elkies28.K28R000.datum041 hm2) ⟨56, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133651

namespace Row133652
local instance : Fact (Nat.Prime 269) := ⟨Elkies28.K28R000.datum044.prime⟩
noncomputable def split : SplitData 269 where
  t0 := Elkies28.K28R000.datum044.translatedRoot
  t1 := Elkies28.K28R000.datum045.translatedRoot
  t2 := Elkies28.K28R000.datum046.translatedRoot
  exponent := Elkies28.K28R000.datum044.exponent
  root0 := Elkies28.K28R000.datum044.root
  root1 := Elkies28.K28R000.datum045.root
  root2 := Elkies28.K28R000.datum046.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133652)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59, by decide⟩ ⟨60, by decide⟩ ⟨61, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133652) = [(59, 2), (60, 2), (61, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum044 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum045 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum046 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R000.datum044 (mem000 Elkies28.K28R000.datum044 hm0) ⟨59, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R000.datum045 (mem000 Elkies28.K28R000.datum045 hm1) ⟨60, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R000.datum046 (mem000 Elkies28.K28R000.datum046 hm2) ⟨61, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133652

namespace Row133653
local instance : Fact (Nat.Prime 271) := ⟨Elkies28.K28R000.datum047.prime⟩
noncomputable def split : SplitData 271 where
  t0 := Elkies28.K28R000.datum047.translatedRoot
  t1 := Elkies28.K28R000.datum048.translatedRoot
  t2 := Elkies28.K28R000.datum049.translatedRoot
  exponent := Elkies28.K28R000.datum047.exponent
  root0 := Elkies28.K28R000.datum047.root
  root1 := Elkies28.K28R000.datum048.root
  root2 := Elkies28.K28R000.datum049.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133653)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62, by decide⟩ ⟨63, by decide⟩ ⟨64, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133653) = [(62, 2), (63, 2), (64, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum047 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum048 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum049 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R000.datum047 (mem000 Elkies28.K28R000.datum047 hm0) ⟨62, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R000.datum048 (mem000 Elkies28.K28R000.datum048 hm1) ⟨63, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R000.datum049 (mem000 Elkies28.K28R000.datum049 hm2) ⟨64, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133653

namespace Row133654
local instance : Fact (Nat.Prime 337) := ⟨Elkies28.K28R000.datum056.prime⟩
noncomputable def split : SplitData 337 where
  t0 := Elkies28.K28R000.datum056.translatedRoot
  t1 := Elkies28.K28R000.datum057.translatedRoot
  t2 := Elkies28.K28R000.datum058.translatedRoot
  exponent := Elkies28.K28R000.datum056.exponent
  root0 := Elkies28.K28R000.datum056.root
  root1 := Elkies28.K28R000.datum057.root
  root2 := Elkies28.K28R000.datum058.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133654)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨71, by decide⟩ ⟨72, by decide⟩ ⟨73, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133654) = [(71, 2), (72, 2), (73, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum056 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum057 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum058 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R000.datum056 (mem000 Elkies28.K28R000.datum056 hm0) ⟨71, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R000.datum057 (mem000 Elkies28.K28R000.datum057 hm1) ⟨72, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R000.datum058 (mem000 Elkies28.K28R000.datum058 hm2) ⟨73, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133654

namespace Row133655
local instance : Fact (Nat.Prime 347) := ⟨Elkies28.K28R000.datum059.prime⟩
noncomputable def split : SplitData 347 where
  t0 := Elkies28.K28R000.datum059.translatedRoot
  t1 := Elkies28.K28R000.datum060.translatedRoot
  t2 := Elkies28.K28R000.datum061.translatedRoot
  exponent := Elkies28.K28R000.datum059.exponent
  root0 := Elkies28.K28R000.datum059.root
  root1 := Elkies28.K28R000.datum060.root
  root2 := Elkies28.K28R000.datum061.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133655)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74, by decide⟩ ⟨75, by decide⟩ ⟨76, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133655) = [(74, 2), (75, 2), (76, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum059 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum060 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum061 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R000.datum059 (mem000 Elkies28.K28R000.datum059 hm0) ⟨74, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R000.datum060 (mem000 Elkies28.K28R000.datum060 hm1) ⟨75, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R000.datum061 (mem000 Elkies28.K28R000.datum061 hm2) ⟨76, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133655

namespace Row133656
local instance : Fact (Nat.Prime 373) := ⟨Elkies28.K28R000.datum064.prime⟩
noncomputable def split : SplitData 373 where
  t0 := Elkies28.K28R000.datum064.translatedRoot
  t1 := Elkies28.K28R000.datum065.translatedRoot
  t2 := Elkies28.K28R000.datum066.translatedRoot
  exponent := Elkies28.K28R000.datum064.exponent
  root0 := Elkies28.K28R000.datum064.root
  root1 := Elkies28.K28R000.datum065.root
  root2 := Elkies28.K28R000.datum066.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133656)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79, by decide⟩ ⟨80, by decide⟩ ⟨81, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133656) = [(79, 2), (80, 2), (81, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum064 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum065 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum066 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R000.datum064 (mem000 Elkies28.K28R000.datum064 hm0) ⟨79, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R000.datum065 (mem000 Elkies28.K28R000.datum065 hm1) ⟨80, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R000.datum066 (mem000 Elkies28.K28R000.datum066 hm2) ⟨81, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133656

namespace Row133657
local instance : Fact (Nat.Prime 409) := ⟨Elkies28.K28R000.datum070.prime⟩
noncomputable def split : SplitData 409 where
  t0 := Elkies28.K28R000.datum070.translatedRoot
  t1 := Elkies28.K28R000.datum071.translatedRoot
  t2 := Elkies28.K28R000.datum072.translatedRoot
  exponent := Elkies28.K28R000.datum070.exponent
  root0 := Elkies28.K28R000.datum070.root
  root1 := Elkies28.K28R000.datum071.root
  root2 := Elkies28.K28R000.datum072.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133657)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85, by decide⟩ ⟨86, by decide⟩ ⟨87, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133657) = [(85, 2), (86, 2), (87, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum070 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum071 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum072 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R000.datum070 (mem000 Elkies28.K28R000.datum070 hm0) ⟨85, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R000.datum071 (mem000 Elkies28.K28R000.datum071 hm1) ⟨86, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R000.datum072 (mem000 Elkies28.K28R000.datum072 hm2) ⟨87, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133657

namespace Row133658
local instance : Fact (Nat.Prime 433) := ⟨Elkies28.K28R000.datum075.prime⟩
noncomputable def split : SplitData 433 where
  t0 := Elkies28.K28R000.datum075.translatedRoot
  t1 := Elkies28.K28R000.datum076.translatedRoot
  t2 := Elkies28.K28R000.datum077.translatedRoot
  exponent := Elkies28.K28R000.datum075.exponent
  root0 := Elkies28.K28R000.datum075.root
  root1 := Elkies28.K28R000.datum076.root
  root2 := Elkies28.K28R000.datum077.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133658)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90, by decide⟩ ⟨91, by decide⟩ ⟨92, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133658) = [(90, 2), (91, 2), (92, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum075 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum076 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum077 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R000.datum075 (mem000 Elkies28.K28R000.datum075 hm0) ⟨90, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R000.datum076 (mem000 Elkies28.K28R000.datum076 hm1) ⟨91, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R000.datum077 (mem000 Elkies28.K28R000.datum077 hm2) ⟨92, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133658

namespace Row133659
local instance : Fact (Nat.Prime 541) := ⟨Elkies28.K28R000.datum087.prime⟩
noncomputable def split : SplitData 541 where
  t0 := Elkies28.K28R000.datum087.translatedRoot
  t1 := Elkies28.K28R000.datum088.translatedRoot
  t2 := Elkies28.K28R000.datum089.translatedRoot
  exponent := Elkies28.K28R000.datum087.exponent
  root0 := Elkies28.K28R000.datum087.root
  root1 := Elkies28.K28R000.datum088.root
  root2 := Elkies28.K28R000.datum089.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133659)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨102, by decide⟩ ⟨103, by decide⟩ ⟨104, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133659) = [(102, 2), (103, 2), (104, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum087 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum088 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum089 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R000.datum087 (mem000 Elkies28.K28R000.datum087 hm0) ⟨102, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R000.datum088 (mem000 Elkies28.K28R000.datum088 hm1) ⟨103, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R000.datum089 (mem000 Elkies28.K28R000.datum089 hm2) ⟨104, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133659

namespace Row133660
local instance : Fact (Nat.Prime 547) := ⟨Elkies28.K28R000.datum090.prime⟩
noncomputable def split : SplitData 547 where
  t0 := Elkies28.K28R000.datum090.translatedRoot
  t1 := Elkies28.K28R000.datum091.translatedRoot
  t2 := Elkies28.K28R000.datum092.translatedRoot
  exponent := Elkies28.K28R000.datum090.exponent
  root0 := Elkies28.K28R000.datum090.root
  root1 := Elkies28.K28R000.datum091.root
  root2 := Elkies28.K28R000.datum092.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133660)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨105, by decide⟩ ⟨106, by decide⟩ ⟨107, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133660) = [(105, 2), (106, 2), (107, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum090 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum091 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum092 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R000.datum090 (mem000 Elkies28.K28R000.datum090 hm0) ⟨105, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R000.datum091 (mem000 Elkies28.K28R000.datum091 hm1) ⟨106, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R000.datum092 (mem000 Elkies28.K28R000.datum092 hm2) ⟨107, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133660

namespace Row133661
local instance : Fact (Nat.Prime 557) := ⟨Elkies28.K28R000.datum093.prime⟩
noncomputable def split : SplitData 557 where
  t0 := Elkies28.K28R000.datum093.translatedRoot
  t1 := Elkies28.K28R000.datum094.translatedRoot
  t2 := Elkies28.K28R000.datum095.translatedRoot
  exponent := Elkies28.K28R000.datum093.exponent
  root0 := Elkies28.K28R000.datum093.root
  root1 := Elkies28.K28R000.datum094.root
  root2 := Elkies28.K28R000.datum095.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133661)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨108, by decide⟩ ⟨109, by decide⟩ ⟨110, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133661) = [(108, 2), (109, 2), (110, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum093 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum094 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum095 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R000.datum093 (mem000 Elkies28.K28R000.datum093 hm0) ⟨108, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R000.datum094 (mem000 Elkies28.K28R000.datum094 hm1) ⟨109, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R000.datum095 (mem000 Elkies28.K28R000.datum095 hm2) ⟨110, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133661

namespace Row133662
local instance : Fact (Nat.Prime 577) := ⟨Elkies28.K28R000.datum098.prime⟩
noncomputable def split : SplitData 577 where
  t0 := Elkies28.K28R000.datum098.translatedRoot
  t1 := Elkies28.K28R000.datum099.translatedRoot
  t2 := Elkies28.K28R000.datum100.translatedRoot
  exponent := Elkies28.K28R000.datum098.exponent
  root0 := Elkies28.K28R000.datum098.root
  root1 := Elkies28.K28R000.datum099.root
  root2 := Elkies28.K28R000.datum100.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133662)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨113, by decide⟩ ⟨114, by decide⟩ ⟨115, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133662) = [(113, 2), (114, 2), (115, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum098 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum099 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum100 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R000.datum098 (mem000 Elkies28.K28R000.datum098 hm0) ⟨113, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R000.datum099 (mem000 Elkies28.K28R000.datum099 hm1) ⟨114, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R000.datum100 (mem000 Elkies28.K28R000.datum100 hm2) ⟨115, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133662

namespace Row133663
local instance : Fact (Nat.Prime 619) := ⟨Elkies28.K28R000.datum106.prime⟩
noncomputable def split : SplitData 619 where
  t0 := Elkies28.K28R000.datum106.translatedRoot
  t1 := Elkies28.K28R000.datum107.translatedRoot
  t2 := Elkies28.K28R000.datum108.translatedRoot
  exponent := Elkies28.K28R000.datum106.exponent
  root0 := Elkies28.K28R000.datum106.root
  root1 := Elkies28.K28R000.datum107.root
  root2 := Elkies28.K28R000.datum108.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133663)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨121, by decide⟩ ⟨122, by decide⟩ ⟨123, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133663) = [(121, 2), (122, 2), (123, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum106 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum107 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum108 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R000.datum106 (mem000 Elkies28.K28R000.datum106 hm0) ⟨121, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R000.datum107 (mem000 Elkies28.K28R000.datum107 hm1) ⟨122, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R000.datum108 (mem000 Elkies28.K28R000.datum108 hm2) ⟨123, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133663

namespace Row133664
local instance : Fact (Nat.Prime 641) := ⟨Elkies28.K28R000.datum109.prime⟩
noncomputable def split : SplitData 641 where
  t0 := Elkies28.K28R000.datum109.translatedRoot
  t1 := Elkies28.K28R000.datum110.translatedRoot
  t2 := Elkies28.K28R000.datum111.translatedRoot
  exponent := Elkies28.K28R000.datum109.exponent
  root0 := Elkies28.K28R000.datum109.root
  root1 := Elkies28.K28R000.datum110.root
  root2 := Elkies28.K28R000.datum111.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133664)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨124, by decide⟩ ⟨125, by decide⟩ ⟨126, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133664) = [(124, 2), (125, 2), (126, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum109 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum110 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum111 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R000.datum109 (mem000 Elkies28.K28R000.datum109 hm0) ⟨124, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R000.datum110 (mem000 Elkies28.K28R000.datum110 hm1) ⟨125, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R000.datum111 (mem000 Elkies28.K28R000.datum111 hm2) ⟨126, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133664

namespace Row133665
local instance : Fact (Nat.Prime 643) := ⟨Elkies28.K28R000.datum112.prime⟩
noncomputable def split : SplitData 643 where
  t0 := Elkies28.K28R000.datum112.translatedRoot
  t1 := Elkies28.K28R000.datum113.translatedRoot
  t2 := Elkies28.K28R000.datum114.translatedRoot
  exponent := Elkies28.K28R000.datum112.exponent
  root0 := Elkies28.K28R000.datum112.root
  root1 := Elkies28.K28R000.datum113.root
  root2 := Elkies28.K28R000.datum114.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133665)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨127, by decide⟩ ⟨128, by decide⟩ ⟨129, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133665) = [(127, 2), (128, 2), (129, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum112 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum113 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum114 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R000.datum112 (mem000 Elkies28.K28R000.datum112 hm0) ⟨127, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R000.datum113 (mem000 Elkies28.K28R000.datum113 hm1) ⟨128, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R000.datum114 (mem000 Elkies28.K28R000.datum114 hm2) ⟨129, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133665

namespace Row133666
local instance : Fact (Nat.Prime 659) := ⟨Elkies28.K28R000.datum116.prime⟩
noncomputable def split : SplitData 659 where
  t0 := Elkies28.K28R000.datum116.translatedRoot
  t1 := Elkies28.K28R000.datum117.translatedRoot
  t2 := Elkies28.K28R000.datum118.translatedRoot
  exponent := Elkies28.K28R000.datum116.exponent
  root0 := Elkies28.K28R000.datum116.root
  root1 := Elkies28.K28R000.datum117.root
  root2 := Elkies28.K28R000.datum118.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133666)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨131, by decide⟩ ⟨132, by decide⟩ ⟨133, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133666) = [(131, 2), (132, 2), (133, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum116 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum117 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum118 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R000.datum116 (mem000 Elkies28.K28R000.datum116 hm0) ⟨131, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R000.datum117 (mem000 Elkies28.K28R000.datum117 hm1) ⟨132, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R000.datum118 (mem000 Elkies28.K28R000.datum118 hm2) ⟨133, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133666

namespace Row133667
local instance : Fact (Nat.Prime 709) := ⟨Elkies28.K28R000.datum121.prime⟩
noncomputable def split : SplitData 709 where
  t0 := Elkies28.K28R000.datum121.translatedRoot
  t1 := Elkies28.K28R000.datum122.translatedRoot
  t2 := Elkies28.K28R000.datum123.translatedRoot
  exponent := Elkies28.K28R000.datum121.exponent
  root0 := Elkies28.K28R000.datum121.root
  root1 := Elkies28.K28R000.datum122.root
  root2 := Elkies28.K28R000.datum123.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133667)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨136, by decide⟩ ⟨137, by decide⟩ ⟨138, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133667) = [(136, 2), (137, 2), (138, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum121 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum122 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum123 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R000.datum121 (mem000 Elkies28.K28R000.datum121 hm0) ⟨136, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R000.datum122 (mem000 Elkies28.K28R000.datum122 hm1) ⟨137, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R000.datum123 (mem000 Elkies28.K28R000.datum123 hm2) ⟨138, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133667

namespace Row133668
local instance : Fact (Nat.Prime 769) := ⟨Elkies28.K28R000.datum131.prime⟩
noncomputable def split : SplitData 769 where
  t0 := Elkies28.K28R000.datum131.translatedRoot
  t1 := Elkies28.K28R000.datum132.translatedRoot
  t2 := Elkies28.K28R000.datum133.translatedRoot
  exponent := Elkies28.K28R000.datum131.exponent
  root0 := Elkies28.K28R000.datum131.root
  root1 := Elkies28.K28R000.datum132.root
  root2 := Elkies28.K28R000.datum133.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133668)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨146, by decide⟩ ⟨147, by decide⟩ ⟨148, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133668) = [(146, 2), (147, 2), (148, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum131 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum132 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum133 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R000.datum131 (mem000 Elkies28.K28R000.datum131 hm0) ⟨146, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R000.datum132 (mem000 Elkies28.K28R000.datum132 hm1) ⟨147, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R000.datum133 (mem000 Elkies28.K28R000.datum133 hm2) ⟨148, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133668

namespace Row133669
local instance : Fact (Nat.Prime 773) := ⟨Elkies28.K28R000.datum134.prime⟩
noncomputable def split : SplitData 773 where
  t0 := Elkies28.K28R000.datum134.translatedRoot
  t1 := Elkies28.K28R000.datum135.translatedRoot
  t2 := Elkies28.K28R000.datum136.translatedRoot
  exponent := Elkies28.K28R000.datum134.exponent
  root0 := Elkies28.K28R000.datum134.root
  root1 := Elkies28.K28R000.datum135.root
  root2 := Elkies28.K28R000.datum136.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133669)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨149, by decide⟩ ⟨150, by decide⟩ ⟨151, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133669) = [(149, 2), (150, 2), (151, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum134 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum135 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum136 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R000.datum134 (mem000 Elkies28.K28R000.datum134 hm0) ⟨149, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R000.datum135 (mem000 Elkies28.K28R000.datum135 hm1) ⟨150, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R000.datum136 (mem000 Elkies28.K28R000.datum136 hm2) ⟨151, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133669

namespace Row133670
local instance : Fact (Nat.Prime 797) := ⟨Elkies28.K28R000.datum138.prime⟩
noncomputable def split : SplitData 797 where
  t0 := Elkies28.K28R000.datum138.translatedRoot
  t1 := Elkies28.K28R000.datum139.translatedRoot
  t2 := Elkies28.K28R000.datum140.translatedRoot
  exponent := Elkies28.K28R000.datum138.exponent
  root0 := Elkies28.K28R000.datum138.root
  root1 := Elkies28.K28R000.datum139.root
  root2 := Elkies28.K28R000.datum140.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133670)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨153, by decide⟩ ⟨154, by decide⟩ ⟨155, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133670) = [(153, 2), (154, 2), (155, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum138 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum139 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum140 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R000.datum138 (mem000 Elkies28.K28R000.datum138 hm0) ⟨153, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R000.datum139 (mem000 Elkies28.K28R000.datum139 hm1) ⟨154, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R000.datum140 (mem000 Elkies28.K28R000.datum140 hm2) ⟨155, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133670

namespace Row133671
local instance : Fact (Nat.Prime 821) := ⟨Elkies28.K28R000.datum142.prime⟩
noncomputable def split : SplitData 821 where
  t0 := Elkies28.K28R000.datum142.translatedRoot
  t1 := Elkies28.K28R000.datum143.translatedRoot
  t2 := Elkies28.K28R000.datum144.translatedRoot
  exponent := Elkies28.K28R000.datum142.exponent
  root0 := Elkies28.K28R000.datum142.root
  root1 := Elkies28.K28R000.datum143.root
  root2 := Elkies28.K28R000.datum144.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133671)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨157, by decide⟩ ⟨158, by decide⟩ ⟨159, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133671) = [(157, 2), (158, 2), (159, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum142 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum143 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum144 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R000.datum142 (mem000 Elkies28.K28R000.datum142 hm0) ⟨157, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R000.datum143 (mem000 Elkies28.K28R000.datum143 hm1) ⟨158, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R000.datum144 (mem000 Elkies28.K28R000.datum144 hm2) ⟨159, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133671

namespace Row133672
local instance : Fact (Nat.Prime 907) := ⟨Elkies28.K28R000.datum153.prime⟩
noncomputable def split : SplitData 907 where
  t0 := Elkies28.K28R000.datum153.translatedRoot
  t1 := Elkies28.K28R000.datum154.translatedRoot
  t2 := Elkies28.K28R000.datum155.translatedRoot
  exponent := Elkies28.K28R000.datum153.exponent
  root0 := Elkies28.K28R000.datum153.root
  root1 := Elkies28.K28R000.datum154.root
  root2 := Elkies28.K28R000.datum155.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133672)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨168, by decide⟩ ⟨169, by decide⟩ ⟨170, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133672) = [(168, 2), (169, 2), (170, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum153 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum154 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum155 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R000.datum153 (mem000 Elkies28.K28R000.datum153 hm0) ⟨168, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R000.datum154 (mem000 Elkies28.K28R000.datum154 hm1) ⟨169, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R000.datum155 (mem000 Elkies28.K28R000.datum155 hm2) ⟨170, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133672

namespace Row133673
local instance : Fact (Nat.Prime 947) := ⟨Elkies28.K28R000.datum159.prime⟩
noncomputable def split : SplitData 947 where
  t0 := Elkies28.K28R000.datum159.translatedRoot
  t1 := Elkies28.K28R000.datum160.translatedRoot
  t2 := Elkies28.K28R000.datum161.translatedRoot
  exponent := Elkies28.K28R000.datum159.exponent
  root0 := Elkies28.K28R000.datum159.root
  root1 := Elkies28.K28R000.datum160.root
  root2 := Elkies28.K28R000.datum161.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133673)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨174, by decide⟩ ⟨175, by decide⟩ ⟨176, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133673) = [(174, 2), (175, 2), (176, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum159 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum160 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum161 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R000.datum159 (mem000 Elkies28.K28R000.datum159 hm0) ⟨174, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R000.datum160 (mem000 Elkies28.K28R000.datum160 hm1) ⟨175, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R000.datum161 (mem000 Elkies28.K28R000.datum161 hm2) ⟨176, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133673

namespace Row133674
local instance : Fact (Nat.Prime 953) := ⟨Elkies28.K28R000.datum162.prime⟩
noncomputable def split : SplitData 953 where
  t0 := Elkies28.K28R000.datum162.translatedRoot
  t1 := Elkies28.K28R000.datum163.translatedRoot
  t2 := Elkies28.K28R000.datum164.translatedRoot
  exponent := Elkies28.K28R000.datum162.exponent
  root0 := Elkies28.K28R000.datum162.root
  root1 := Elkies28.K28R000.datum163.root
  root2 := Elkies28.K28R000.datum164.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133674)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨177, by decide⟩ ⟨178, by decide⟩ ⟨179, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133674) = [(177, 2), (178, 2), (179, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum162 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum163 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum164 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R000.datum162 (mem000 Elkies28.K28R000.datum162 hm0) ⟨177, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R000.datum163 (mem000 Elkies28.K28R000.datum163 hm1) ⟨178, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R000.datum164 (mem000 Elkies28.K28R000.datum164 hm2) ⟨179, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133674

namespace Row133675
local instance : Fact (Nat.Prime 967) := ⟨Elkies28.K28R000.datum165.prime⟩
noncomputable def split : SplitData 967 where
  t0 := Elkies28.K28R000.datum165.translatedRoot
  t1 := Elkies28.K28R000.datum166.translatedRoot
  t2 := Elkies28.K28R000.datum167.translatedRoot
  exponent := Elkies28.K28R000.datum165.exponent
  root0 := Elkies28.K28R000.datum165.root
  root1 := Elkies28.K28R000.datum166.root
  root2 := Elkies28.K28R000.datum167.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133675)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨180, by decide⟩ ⟨181, by decide⟩ ⟨182, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133675) = [(180, 2), (181, 2), (182, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum165 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum166 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum167 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R000.datum165 (mem000 Elkies28.K28R000.datum165 hm0) ⟨180, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R000.datum166 (mem000 Elkies28.K28R000.datum166 hm1) ⟨181, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R000.datum167 (mem000 Elkies28.K28R000.datum167 hm2) ⟨182, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133675

namespace Row133676
local instance : Fact (Nat.Prime 997) := ⟨Elkies28.K28R000.datum170.prime⟩
noncomputable def split : SplitData 997 where
  t0 := Elkies28.K28R000.datum170.translatedRoot
  t1 := Elkies28.K28R000.datum171.translatedRoot
  t2 := Elkies28.K28R000.datum172.translatedRoot
  exponent := Elkies28.K28R000.datum170.exponent
  root0 := Elkies28.K28R000.datum170.root
  root1 := Elkies28.K28R000.datum171.root
  root2 := Elkies28.K28R000.datum172.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133676)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨185, by decide⟩ ⟨186, by decide⟩ ⟨187, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133676) = [(185, 2), (186, 2), (187, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum170 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum171 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum172 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R000.datum170 (mem000 Elkies28.K28R000.datum170 hm0) ⟨185, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R000.datum171 (mem000 Elkies28.K28R000.datum171 hm1) ⟨186, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R000.datum172 (mem000 Elkies28.K28R000.datum172 hm2) ⟨187, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133676

namespace Row133677
local instance : Fact (Nat.Prime 1013) := ⟨Elkies28.K28R000.datum174.prime⟩
noncomputable def split : SplitData 1013 where
  t0 := Elkies28.K28R000.datum174.translatedRoot
  t1 := Elkies28.K28R000.datum175.translatedRoot
  t2 := Elkies28.K28R000.datum176.translatedRoot
  exponent := Elkies28.K28R000.datum174.exponent
  root0 := Elkies28.K28R000.datum174.root
  root1 := Elkies28.K28R000.datum175.root
  root2 := Elkies28.K28R000.datum176.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133677)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨189, by decide⟩ ⟨190, by decide⟩ ⟨191, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133677) = [(189, 2), (190, 2), (191, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum174 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum175 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum176 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R000.datum174 (mem000 Elkies28.K28R000.datum174 hm0) ⟨189, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R000.datum175 (mem000 Elkies28.K28R000.datum175 hm1) ⟨190, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R000.datum176 (mem000 Elkies28.K28R000.datum176 hm2) ⟨191, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133677

namespace Row133678
local instance : Fact (Nat.Prime 1019) := ⟨Elkies28.K28R000.datum177.prime⟩
noncomputable def split : SplitData 1019 where
  t0 := Elkies28.K28R000.datum177.translatedRoot
  t1 := Elkies28.K28R000.datum178.translatedRoot
  t2 := Elkies28.K28R000.datum179.translatedRoot
  exponent := Elkies28.K28R000.datum177.exponent
  root0 := Elkies28.K28R000.datum177.root
  root1 := Elkies28.K28R000.datum178.root
  root2 := Elkies28.K28R000.datum179.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133678)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨192, by decide⟩ ⟨193, by decide⟩ ⟨194, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133678) = [(192, 2), (193, 2), (194, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum177 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum178 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum179 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R000.datum177 (mem000 Elkies28.K28R000.datum177 hm0) ⟨192, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R000.datum178 (mem000 Elkies28.K28R000.datum178 hm1) ⟨193, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R000.datum179 (mem000 Elkies28.K28R000.datum179 hm2) ⟨194, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133678

namespace Row133679
local instance : Fact (Nat.Prime 1049) := ⟨Elkies28.K28R000.datum181.prime⟩
noncomputable def split : SplitData 1049 where
  t0 := Elkies28.K28R000.datum181.translatedRoot
  t1 := Elkies28.K28R000.datum182.translatedRoot
  t2 := Elkies28.K28R000.datum183.translatedRoot
  exponent := Elkies28.K28R000.datum181.exponent
  root0 := Elkies28.K28R000.datum181.root
  root1 := Elkies28.K28R000.datum182.root
  root2 := Elkies28.K28R000.datum183.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133679)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨196, by decide⟩ ⟨197, by decide⟩ ⟨198, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133679) = [(196, 2), (197, 2), (198, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum181 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum182 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum183 ∈ Elkies28.K28C000.rawData := by simp [Elkies28.K28C000.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R000.datum181 (mem000 Elkies28.K28R000.datum181 hm0) ⟨196, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R000.datum182 (mem000 Elkies28.K28R000.datum182 hm1) ⟨197, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R000.datum183 (mem000 Elkies28.K28R000.datum183 hm2) ⟨198, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133679

namespace Row133680
local instance : Fact (Nat.Prime 1069) := ⟨Elkies28.K28R000.datum187.prime⟩
noncomputable def split : SplitData 1069 where
  t0 := Elkies28.K28R000.datum187.translatedRoot
  t1 := Elkies28.K28R000.datum188.translatedRoot
  t2 := Elkies28.K28R000.datum189.translatedRoot
  exponent := Elkies28.K28R000.datum187.exponent
  root0 := Elkies28.K28R000.datum187.root
  root1 := Elkies28.K28R000.datum188.root
  root2 := Elkies28.K28R000.datum189.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133680)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨202, by decide⟩ ⟨203, by decide⟩ ⟨204, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133680) = [(202, 2), (203, 2), (204, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum187 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum188 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum189 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R000.datum187 (mem001 Elkies28.K28R000.datum187 hm0) ⟨202, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R000.datum188 (mem001 Elkies28.K28R000.datum188 hm1) ⟨203, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R000.datum189 (mem001 Elkies28.K28R000.datum189 hm2) ⟨204, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133680

namespace Row133681
local instance : Fact (Nat.Prime 1153) := ⟨Elkies28.K28R000.datum198.prime⟩
noncomputable def split : SplitData 1153 where
  t0 := Elkies28.K28R000.datum198.translatedRoot
  t1 := Elkies28.K28R000.datum199.translatedRoot
  t2 := Elkies28.K28R001.datum000.translatedRoot
  exponent := Elkies28.K28R000.datum198.exponent
  root0 := Elkies28.K28R000.datum198.root
  root1 := Elkies28.K28R000.datum199.root
  root2 := Elkies28.K28R001.datum000.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133681)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨213, by decide⟩ ⟨214, by decide⟩ ⟨215, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133681) = [(213, 2), (214, 2), (215, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum198 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum199 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum000 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R000.datum198 (mem001 Elkies28.K28R000.datum198 hm0) ⟨213, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R000.datum199 (mem001 Elkies28.K28R000.datum199 hm1) ⟨214, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R001.datum000 (mem001 Elkies28.K28R001.datum000 hm2) ⟨215, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133681

namespace Row133682
local instance : Fact (Nat.Prime 1181) := ⟨Elkies28.K28R001.datum003.prime⟩
noncomputable def split : SplitData 1181 where
  t0 := Elkies28.K28R001.datum003.translatedRoot
  t1 := Elkies28.K28R001.datum004.translatedRoot
  t2 := Elkies28.K28R001.datum005.translatedRoot
  exponent := Elkies28.K28R001.datum003.exponent
  root0 := Elkies28.K28R001.datum003.root
  root1 := Elkies28.K28R001.datum004.root
  root2 := Elkies28.K28R001.datum005.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133682)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨218, by decide⟩ ⟨219, by decide⟩ ⟨220, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133682) = [(218, 2), (219, 2), (220, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum003 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum004 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum005 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R001.datum003 (mem001 Elkies28.K28R001.datum003 hm0) ⟨218, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R001.datum004 (mem001 Elkies28.K28R001.datum004 hm1) ⟨219, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R001.datum005 (mem001 Elkies28.K28R001.datum005 hm2) ⟨220, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133682

namespace Row133683
local instance : Fact (Nat.Prime 1193) := ⟨Elkies28.K28R001.datum006.prime⟩
noncomputable def split : SplitData 1193 where
  t0 := Elkies28.K28R001.datum006.translatedRoot
  t1 := Elkies28.K28R001.datum007.translatedRoot
  t2 := Elkies28.K28R001.datum008.translatedRoot
  exponent := Elkies28.K28R001.datum006.exponent
  root0 := Elkies28.K28R001.datum006.root
  root1 := Elkies28.K28R001.datum007.root
  root2 := Elkies28.K28R001.datum008.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133683)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨221, by decide⟩ ⟨222, by decide⟩ ⟨223, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133683) = [(221, 2), (222, 2), (223, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum006 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum007 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum008 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R001.datum006 (mem001 Elkies28.K28R001.datum006 hm0) ⟨221, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R001.datum007 (mem001 Elkies28.K28R001.datum007 hm1) ⟨222, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R001.datum008 (mem001 Elkies28.K28R001.datum008 hm2) ⟨223, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133683

namespace Row133684
local instance : Fact (Nat.Prime 1237) := ⟨Elkies28.K28R001.datum011.prime⟩
noncomputable def split : SplitData 1237 where
  t0 := Elkies28.K28R001.datum011.translatedRoot
  t1 := Elkies28.K28R001.datum012.translatedRoot
  t2 := Elkies28.K28R001.datum013.translatedRoot
  exponent := Elkies28.K28R001.datum011.exponent
  root0 := Elkies28.K28R001.datum011.root
  root1 := Elkies28.K28R001.datum012.root
  root2 := Elkies28.K28R001.datum013.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133684)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨226, by decide⟩ ⟨227, by decide⟩ ⟨228, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133684) = [(226, 2), (227, 2), (228, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum011 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum012 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum013 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R001.datum011 (mem001 Elkies28.K28R001.datum011 hm0) ⟨226, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R001.datum012 (mem001 Elkies28.K28R001.datum012 hm1) ⟨227, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R001.datum013 (mem001 Elkies28.K28R001.datum013 hm2) ⟨228, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133684

namespace Row133685
local instance : Fact (Nat.Prime 1259) := ⟨Elkies28.K28R001.datum015.prime⟩
noncomputable def split : SplitData 1259 where
  t0 := Elkies28.K28R001.datum015.translatedRoot
  t1 := Elkies28.K28R001.datum016.translatedRoot
  t2 := Elkies28.K28R001.datum017.translatedRoot
  exponent := Elkies28.K28R001.datum015.exponent
  root0 := Elkies28.K28R001.datum015.root
  root1 := Elkies28.K28R001.datum016.root
  root2 := Elkies28.K28R001.datum017.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133685)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨230, by decide⟩ ⟨231, by decide⟩ ⟨232, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133685) = [(230, 2), (231, 2), (232, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum015 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum016 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum017 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R001.datum015 (mem001 Elkies28.K28R001.datum015 hm0) ⟨230, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R001.datum016 (mem001 Elkies28.K28R001.datum016 hm1) ⟨231, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R001.datum017 (mem001 Elkies28.K28R001.datum017 hm2) ⟨232, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133685

namespace Row133686
local instance : Fact (Nat.Prime 1283) := ⟨Elkies28.K28R001.datum018.prime⟩
noncomputable def split : SplitData 1283 where
  t0 := Elkies28.K28R001.datum018.translatedRoot
  t1 := Elkies28.K28R001.datum019.translatedRoot
  t2 := Elkies28.K28R001.datum020.translatedRoot
  exponent := Elkies28.K28R001.datum018.exponent
  root0 := Elkies28.K28R001.datum018.root
  root1 := Elkies28.K28R001.datum019.root
  root2 := Elkies28.K28R001.datum020.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133686)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨233, by decide⟩ ⟨234, by decide⟩ ⟨235, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133686) = [(233, 2), (234, 2), (235, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum018 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum019 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum020 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R001.datum018 (mem001 Elkies28.K28R001.datum018 hm0) ⟨233, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R001.datum019 (mem001 Elkies28.K28R001.datum019 hm1) ⟨234, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R001.datum020 (mem001 Elkies28.K28R001.datum020 hm2) ⟨235, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133686

namespace Row133687
local instance : Fact (Nat.Prime 1297) := ⟨Elkies28.K28R001.datum022.prime⟩
noncomputable def split : SplitData 1297 where
  t0 := Elkies28.K28R001.datum022.translatedRoot
  t1 := Elkies28.K28R001.datum023.translatedRoot
  t2 := Elkies28.K28R001.datum024.translatedRoot
  exponent := Elkies28.K28R001.datum022.exponent
  root0 := Elkies28.K28R001.datum022.root
  root1 := Elkies28.K28R001.datum023.root
  root2 := Elkies28.K28R001.datum024.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133687)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨237, by decide⟩ ⟨238, by decide⟩ ⟨239, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133687) = [(237, 2), (238, 2), (239, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum022 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum023 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum024 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R001.datum022 (mem001 Elkies28.K28R001.datum022 hm0) ⟨237, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R001.datum023 (mem001 Elkies28.K28R001.datum023 hm1) ⟨238, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R001.datum024 (mem001 Elkies28.K28R001.datum024 hm2) ⟨239, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133687

namespace Row133688
local instance : Fact (Nat.Prime 1451) := ⟨Elkies28.K28R001.datum035.prime⟩
noncomputable def split : SplitData 1451 where
  t0 := Elkies28.K28R001.datum035.translatedRoot
  t1 := Elkies28.K28R001.datum036.translatedRoot
  t2 := Elkies28.K28R001.datum037.translatedRoot
  exponent := Elkies28.K28R001.datum035.exponent
  root0 := Elkies28.K28R001.datum035.root
  root1 := Elkies28.K28R001.datum036.root
  root2 := Elkies28.K28R001.datum037.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133688)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨250, by decide⟩ ⟨251, by decide⟩ ⟨252, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133688) = [(250, 2), (251, 2), (252, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum035 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum036 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum037 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R001.datum035 (mem001 Elkies28.K28R001.datum035 hm0) ⟨250, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R001.datum036 (mem001 Elkies28.K28R001.datum036 hm1) ⟨251, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R001.datum037 (mem001 Elkies28.K28R001.datum037 hm2) ⟨252, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133688

namespace Row133689
local instance : Fact (Nat.Prime 1559) := ⟨Elkies28.K28R001.datum047.prime⟩
noncomputable def split : SplitData 1559 where
  t0 := Elkies28.K28R001.datum047.translatedRoot
  t1 := Elkies28.K28R001.datum048.translatedRoot
  t2 := Elkies28.K28R001.datum049.translatedRoot
  exponent := Elkies28.K28R001.datum047.exponent
  root0 := Elkies28.K28R001.datum047.root
  root1 := Elkies28.K28R001.datum048.root
  root2 := Elkies28.K28R001.datum049.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133689)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨262, by decide⟩ ⟨263, by decide⟩ ⟨264, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133689) = [(262, 2), (263, 2), (264, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum047 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum048 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum049 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R001.datum047 (mem001 Elkies28.K28R001.datum047 hm0) ⟨262, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R001.datum048 (mem001 Elkies28.K28R001.datum048 hm1) ⟨263, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R001.datum049 (mem001 Elkies28.K28R001.datum049 hm2) ⟨264, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133689

namespace Row133690
local instance : Fact (Nat.Prime 1579) := ⟨Elkies28.K28R001.datum051.prime⟩
noncomputable def split : SplitData 1579 where
  t0 := Elkies28.K28R001.datum051.translatedRoot
  t1 := Elkies28.K28R001.datum052.translatedRoot
  t2 := Elkies28.K28R001.datum053.translatedRoot
  exponent := Elkies28.K28R001.datum051.exponent
  root0 := Elkies28.K28R001.datum051.root
  root1 := Elkies28.K28R001.datum052.root
  root2 := Elkies28.K28R001.datum053.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133690)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨266, by decide⟩ ⟨267, by decide⟩ ⟨268, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133690) = [(266, 2), (267, 2), (268, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum051 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum052 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum053 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R001.datum051 (mem001 Elkies28.K28R001.datum051 hm0) ⟨266, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R001.datum052 (mem001 Elkies28.K28R001.datum052 hm1) ⟨267, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R001.datum053 (mem001 Elkies28.K28R001.datum053 hm2) ⟨268, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133690

namespace Row133691
local instance : Fact (Nat.Prime 1597) := ⟨Elkies28.K28R001.datum054.prime⟩
noncomputable def split : SplitData 1597 where
  t0 := Elkies28.K28R001.datum054.translatedRoot
  t1 := Elkies28.K28R001.datum055.translatedRoot
  t2 := Elkies28.K28R001.datum056.translatedRoot
  exponent := Elkies28.K28R001.datum054.exponent
  root0 := Elkies28.K28R001.datum054.root
  root1 := Elkies28.K28R001.datum055.root
  root2 := Elkies28.K28R001.datum056.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133691)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨269, by decide⟩ ⟨270, by decide⟩ ⟨271, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133691) = [(269, 2), (270, 2), (271, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum054 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum055 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum056 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R001.datum054 (mem001 Elkies28.K28R001.datum054 hm0) ⟨269, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R001.datum055 (mem001 Elkies28.K28R001.datum055 hm1) ⟨270, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R001.datum056 (mem001 Elkies28.K28R001.datum056 hm2) ⟨271, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133691

namespace Row133692
local instance : Fact (Nat.Prime 1621) := ⟨Elkies28.K28R001.datum059.prime⟩
noncomputable def split : SplitData 1621 where
  t0 := Elkies28.K28R001.datum059.translatedRoot
  t1 := Elkies28.K28R001.datum060.translatedRoot
  t2 := Elkies28.K28R001.datum061.translatedRoot
  exponent := Elkies28.K28R001.datum059.exponent
  root0 := Elkies28.K28R001.datum059.root
  root1 := Elkies28.K28R001.datum060.root
  root2 := Elkies28.K28R001.datum061.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133692)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨274, by decide⟩ ⟨275, by decide⟩ ⟨276, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133692) = [(274, 2), (275, 2), (276, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum059 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum060 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum061 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R001.datum059 (mem001 Elkies28.K28R001.datum059 hm0) ⟨274, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R001.datum060 (mem001 Elkies28.K28R001.datum060 hm1) ⟨275, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R001.datum061 (mem001 Elkies28.K28R001.datum061 hm2) ⟨276, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133692

namespace Row133693
local instance : Fact (Nat.Prime 1709) := ⟨Elkies28.K28R001.datum068.prime⟩
noncomputable def split : SplitData 1709 where
  t0 := Elkies28.K28R001.datum068.translatedRoot
  t1 := Elkies28.K28R001.datum069.translatedRoot
  t2 := Elkies28.K28R001.datum070.translatedRoot
  exponent := Elkies28.K28R001.datum068.exponent
  root0 := Elkies28.K28R001.datum068.root
  root1 := Elkies28.K28R001.datum069.root
  root2 := Elkies28.K28R001.datum070.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133693)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨283, by decide⟩ ⟨284, by decide⟩ ⟨285, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133693) = [(283, 2), (284, 2), (285, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum068 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum069 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum070 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R001.datum068 (mem001 Elkies28.K28R001.datum068 hm0) ⟨283, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R001.datum069 (mem001 Elkies28.K28R001.datum069 hm1) ⟨284, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R001.datum070 (mem001 Elkies28.K28R001.datum070 hm2) ⟨285, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133693

namespace Row133694
local instance : Fact (Nat.Prime 1747) := ⟨Elkies28.K28R001.datum071.prime⟩
noncomputable def split : SplitData 1747 where
  t0 := Elkies28.K28R001.datum071.translatedRoot
  t1 := Elkies28.K28R001.datum072.translatedRoot
  t2 := Elkies28.K28R001.datum073.translatedRoot
  exponent := Elkies28.K28R001.datum071.exponent
  root0 := Elkies28.K28R001.datum071.root
  root1 := Elkies28.K28R001.datum072.root
  root2 := Elkies28.K28R001.datum073.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133694)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨286, by decide⟩ ⟨287, by decide⟩ ⟨288, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133694) = [(286, 2), (287, 2), (288, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum071 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum072 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum073 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R001.datum071 (mem001 Elkies28.K28R001.datum071 hm0) ⟨286, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R001.datum072 (mem001 Elkies28.K28R001.datum072 hm1) ⟨287, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R001.datum073 (mem001 Elkies28.K28R001.datum073 hm2) ⟨288, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133694

namespace Row133695
local instance : Fact (Nat.Prime 1823) := ⟨Elkies28.K28R001.datum080.prime⟩
noncomputable def split : SplitData 1823 where
  t0 := Elkies28.K28R001.datum080.translatedRoot
  t1 := Elkies28.K28R001.datum081.translatedRoot
  t2 := Elkies28.K28R001.datum082.translatedRoot
  exponent := Elkies28.K28R001.datum080.exponent
  root0 := Elkies28.K28R001.datum080.root
  root1 := Elkies28.K28R001.datum081.root
  root2 := Elkies28.K28R001.datum082.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133695)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨295, by decide⟩ ⟨296, by decide⟩ ⟨297, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133695) = [(295, 2), (296, 2), (297, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum080 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum081 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum082 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R001.datum080 (mem001 Elkies28.K28R001.datum080 hm0) ⟨295, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R001.datum081 (mem001 Elkies28.K28R001.datum081 hm1) ⟨296, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R001.datum082 (mem001 Elkies28.K28R001.datum082 hm2) ⟨297, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133695

namespace Row133696
local instance : Fact (Nat.Prime 1901) := ⟨Elkies28.K28R001.datum086.prime⟩
noncomputable def split : SplitData 1901 where
  t0 := Elkies28.K28R001.datum086.translatedRoot
  t1 := Elkies28.K28R001.datum087.translatedRoot
  t2 := Elkies28.K28R001.datum088.translatedRoot
  exponent := Elkies28.K28R001.datum086.exponent
  root0 := Elkies28.K28R001.datum086.root
  root1 := Elkies28.K28R001.datum087.root
  root2 := Elkies28.K28R001.datum088.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133696)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨301, by decide⟩ ⟨302, by decide⟩ ⟨303, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133696) = [(301, 2), (302, 2), (303, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum086 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum087 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum088 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R001.datum086 (mem001 Elkies28.K28R001.datum086 hm0) ⟨301, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R001.datum087 (mem001 Elkies28.K28R001.datum087 hm1) ⟨302, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R001.datum088 (mem001 Elkies28.K28R001.datum088 hm2) ⟨303, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133696

namespace Row133697
local instance : Fact (Nat.Prime 1979) := ⟨Elkies28.K28R001.datum092.prime⟩
noncomputable def split : SplitData 1979 where
  t0 := Elkies28.K28R001.datum092.translatedRoot
  t1 := Elkies28.K28R001.datum093.translatedRoot
  t2 := Elkies28.K28R001.datum094.translatedRoot
  exponent := Elkies28.K28R001.datum092.exponent
  root0 := Elkies28.K28R001.datum092.root
  root1 := Elkies28.K28R001.datum093.root
  root2 := Elkies28.K28R001.datum094.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133697)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨307, by decide⟩ ⟨308, by decide⟩ ⟨309, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133697) = [(307, 2), (308, 2), (309, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum092 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum093 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum094 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R001.datum092 (mem001 Elkies28.K28R001.datum092 hm0) ⟨307, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R001.datum093 (mem001 Elkies28.K28R001.datum093 hm1) ⟨308, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R001.datum094 (mem001 Elkies28.K28R001.datum094 hm2) ⟨309, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133697

namespace Row133698
local instance : Fact (Nat.Prime 2087) := ⟨Elkies28.K28R001.datum103.prime⟩
noncomputable def split : SplitData 2087 where
  t0 := Elkies28.K28R001.datum103.translatedRoot
  t1 := Elkies28.K28R001.datum104.translatedRoot
  t2 := Elkies28.K28R001.datum105.translatedRoot
  exponent := Elkies28.K28R001.datum103.exponent
  root0 := Elkies28.K28R001.datum103.root
  root1 := Elkies28.K28R001.datum104.root
  root2 := Elkies28.K28R001.datum105.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133698)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨318, by decide⟩ ⟨319, by decide⟩ ⟨320, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133698) = [(318, 2), (319, 2), (320, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum103 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum104 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum105 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R001.datum103 (mem001 Elkies28.K28R001.datum103 hm0) ⟨318, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R001.datum104 (mem001 Elkies28.K28R001.datum104 hm1) ⟨319, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R001.datum105 (mem001 Elkies28.K28R001.datum105 hm2) ⟨320, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133698

namespace Row133699
local instance : Fact (Nat.Prime 2113) := ⟨Elkies28.K28R001.datum109.prime⟩
noncomputable def split : SplitData 2113 where
  t0 := Elkies28.K28R001.datum109.translatedRoot
  t1 := Elkies28.K28R001.datum110.translatedRoot
  t2 := Elkies28.K28R001.datum111.translatedRoot
  exponent := Elkies28.K28R001.datum109.exponent
  root0 := Elkies28.K28R001.datum109.root
  root1 := Elkies28.K28R001.datum110.root
  root2 := Elkies28.K28R001.datum111.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133699)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨324, by decide⟩ ⟨325, by decide⟩ ⟨326, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133699) = [(324, 2), (325, 2), (326, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum109 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum110 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum111 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R001.datum109 (mem001 Elkies28.K28R001.datum109 hm0) ⟨324, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R001.datum110 (mem001 Elkies28.K28R001.datum110 hm1) ⟨325, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R001.datum111 (mem001 Elkies28.K28R001.datum111 hm2) ⟨326, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133699

namespace Row133700
local instance : Fact (Nat.Prime 2287) := ⟨Elkies28.K28R001.datum125.prime⟩
noncomputable def split : SplitData 2287 where
  t0 := Elkies28.K28R001.datum125.translatedRoot
  t1 := Elkies28.K28R001.datum126.translatedRoot
  t2 := Elkies28.K28R001.datum127.translatedRoot
  exponent := Elkies28.K28R001.datum125.exponent
  root0 := Elkies28.K28R001.datum125.root
  root1 := Elkies28.K28R001.datum126.root
  root2 := Elkies28.K28R001.datum127.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133700)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨340, by decide⟩ ⟨341, by decide⟩ ⟨342, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133700) = [(340, 2), (341, 2), (342, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum125 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum126 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum127 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R001.datum125 (mem001 Elkies28.K28R001.datum125 hm0) ⟨340, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R001.datum126 (mem001 Elkies28.K28R001.datum126 hm1) ⟨341, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R001.datum127 (mem001 Elkies28.K28R001.datum127 hm2) ⟨342, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133700

namespace Row133701
local instance : Fact (Nat.Prime 2293) := ⟨Elkies28.K28R001.datum128.prime⟩
noncomputable def split : SplitData 2293 where
  t0 := Elkies28.K28R001.datum128.translatedRoot
  t1 := Elkies28.K28R001.datum129.translatedRoot
  t2 := Elkies28.K28R001.datum130.translatedRoot
  exponent := Elkies28.K28R001.datum128.exponent
  root0 := Elkies28.K28R001.datum128.root
  root1 := Elkies28.K28R001.datum129.root
  root2 := Elkies28.K28R001.datum130.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133701)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨343, by decide⟩ ⟨344, by decide⟩ ⟨345, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133701) = [(343, 2), (344, 2), (345, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum128 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum129 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum130 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R001.datum128 (mem001 Elkies28.K28R001.datum128 hm0) ⟨343, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R001.datum129 (mem001 Elkies28.K28R001.datum129 hm1) ⟨344, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R001.datum130 (mem001 Elkies28.K28R001.datum130 hm2) ⟨345, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133701

namespace Row133702
local instance : Fact (Nat.Prime 2347) := ⟨Elkies28.K28R001.datum135.prime⟩
noncomputable def split : SplitData 2347 where
  t0 := Elkies28.K28R001.datum135.translatedRoot
  t1 := Elkies28.K28R001.datum136.translatedRoot
  t2 := Elkies28.K28R001.datum137.translatedRoot
  exponent := Elkies28.K28R001.datum135.exponent
  root0 := Elkies28.K28R001.datum135.root
  root1 := Elkies28.K28R001.datum136.root
  root2 := Elkies28.K28R001.datum137.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133702)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨350, by decide⟩ ⟨351, by decide⟩ ⟨352, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133702) = [(350, 2), (351, 2), (352, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum135 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum136 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum137 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R001.datum135 (mem001 Elkies28.K28R001.datum135 hm0) ⟨350, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R001.datum136 (mem001 Elkies28.K28R001.datum136 hm1) ⟨351, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R001.datum137 (mem001 Elkies28.K28R001.datum137 hm2) ⟨352, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133702

namespace Row133703
local instance : Fact (Nat.Prime 2357) := ⟨Elkies28.K28R001.datum138.prime⟩
noncomputable def split : SplitData 2357 where
  t0 := Elkies28.K28R001.datum138.translatedRoot
  t1 := Elkies28.K28R001.datum139.translatedRoot
  t2 := Elkies28.K28R001.datum140.translatedRoot
  exponent := Elkies28.K28R001.datum138.exponent
  root0 := Elkies28.K28R001.datum138.root
  root1 := Elkies28.K28R001.datum139.root
  root2 := Elkies28.K28R001.datum140.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133703)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨353, by decide⟩ ⟨354, by decide⟩ ⟨355, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133703) = [(353, 2), (354, 2), (355, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum138 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum139 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum140 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R001.datum138 (mem001 Elkies28.K28R001.datum138 hm0) ⟨353, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R001.datum139 (mem001 Elkies28.K28R001.datum139 hm1) ⟨354, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R001.datum140 (mem001 Elkies28.K28R001.datum140 hm2) ⟨355, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133703

namespace Row133704
local instance : Fact (Nat.Prime 2381) := ⟨Elkies28.K28R001.datum141.prime⟩
noncomputable def split : SplitData 2381 where
  t0 := Elkies28.K28R001.datum141.translatedRoot
  t1 := Elkies28.K28R001.datum142.translatedRoot
  t2 := Elkies28.K28R001.datum143.translatedRoot
  exponent := Elkies28.K28R001.datum141.exponent
  root0 := Elkies28.K28R001.datum141.root
  root1 := Elkies28.K28R001.datum142.root
  root2 := Elkies28.K28R001.datum143.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133704)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨356, by decide⟩ ⟨357, by decide⟩ ⟨358, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133704) = [(356, 2), (357, 2), (358, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum141 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum142 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum143 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R001.datum141 (mem001 Elkies28.K28R001.datum141 hm0) ⟨356, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R001.datum142 (mem001 Elkies28.K28R001.datum142 hm1) ⟨357, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R001.datum143 (mem001 Elkies28.K28R001.datum143 hm2) ⟨358, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133704

namespace Row133705
local instance : Fact (Nat.Prime 2551) := ⟨Elkies28.K28R001.datum155.prime⟩
noncomputable def split : SplitData 2551 where
  t0 := Elkies28.K28R001.datum155.translatedRoot
  t1 := Elkies28.K28R001.datum156.translatedRoot
  t2 := Elkies28.K28R001.datum157.translatedRoot
  exponent := Elkies28.K28R001.datum155.exponent
  root0 := Elkies28.K28R001.datum155.root
  root1 := Elkies28.K28R001.datum156.root
  root2 := Elkies28.K28R001.datum157.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133705)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨370, by decide⟩ ⟨371, by decide⟩ ⟨372, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133705) = [(370, 2), (371, 2), (372, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum155 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum156 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum157 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R001.datum155 (mem001 Elkies28.K28R001.datum155 hm0) ⟨370, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R001.datum156 (mem001 Elkies28.K28R001.datum156 hm1) ⟨371, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R001.datum157 (mem001 Elkies28.K28R001.datum157 hm2) ⟨372, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133705

namespace Row133706
local instance : Fact (Nat.Prime 2579) := ⟨Elkies28.K28R001.datum159.prime⟩
noncomputable def split : SplitData 2579 where
  t0 := Elkies28.K28R001.datum159.translatedRoot
  t1 := Elkies28.K28R001.datum160.translatedRoot
  t2 := Elkies28.K28R001.datum161.translatedRoot
  exponent := Elkies28.K28R001.datum159.exponent
  root0 := Elkies28.K28R001.datum159.root
  root1 := Elkies28.K28R001.datum160.root
  root2 := Elkies28.K28R001.datum161.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133706)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨374, by decide⟩ ⟨375, by decide⟩ ⟨376, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133706) = [(374, 2), (375, 2), (376, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum159 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum160 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum161 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R001.datum159 (mem001 Elkies28.K28R001.datum159 hm0) ⟨374, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R001.datum160 (mem001 Elkies28.K28R001.datum160 hm1) ⟨375, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R001.datum161 (mem001 Elkies28.K28R001.datum161 hm2) ⟨376, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133706

namespace Row133707
local instance : Fact (Nat.Prime 2633) := ⟨Elkies28.K28R001.datum164.prime⟩
noncomputable def split : SplitData 2633 where
  t0 := Elkies28.K28R001.datum164.translatedRoot
  t1 := Elkies28.K28R001.datum165.translatedRoot
  t2 := Elkies28.K28R001.datum166.translatedRoot
  exponent := Elkies28.K28R001.datum164.exponent
  root0 := Elkies28.K28R001.datum164.root
  root1 := Elkies28.K28R001.datum165.root
  root2 := Elkies28.K28R001.datum166.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133707)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨379, by decide⟩ ⟨380, by decide⟩ ⟨381, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133707) = [(379, 2), (380, 2), (381, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum164 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum165 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum166 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R001.datum164 (mem001 Elkies28.K28R001.datum164 hm0) ⟨379, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R001.datum165 (mem001 Elkies28.K28R001.datum165 hm1) ⟨380, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R001.datum166 (mem001 Elkies28.K28R001.datum166 hm2) ⟨381, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133707

namespace Row133708
local instance : Fact (Nat.Prime 2659) := ⟨Elkies28.K28R001.datum169.prime⟩
noncomputable def split : SplitData 2659 where
  t0 := Elkies28.K28R001.datum169.translatedRoot
  t1 := Elkies28.K28R001.datum170.translatedRoot
  t2 := Elkies28.K28R001.datum171.translatedRoot
  exponent := Elkies28.K28R001.datum169.exponent
  root0 := Elkies28.K28R001.datum169.root
  root1 := Elkies28.K28R001.datum170.root
  root2 := Elkies28.K28R001.datum171.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133708)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨384, by decide⟩ ⟨385, by decide⟩ ⟨386, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133708) = [(384, 2), (385, 2), (386, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum169 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum170 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum171 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R001.datum169 (mem001 Elkies28.K28R001.datum169 hm0) ⟨384, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R001.datum170 (mem001 Elkies28.K28R001.datum170 hm1) ⟨385, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R001.datum171 (mem001 Elkies28.K28R001.datum171 hm2) ⟨386, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133708

namespace Row133709
local instance : Fact (Nat.Prime 2693) := ⟨Elkies28.K28R001.datum174.prime⟩
noncomputable def split : SplitData 2693 where
  t0 := Elkies28.K28R001.datum174.translatedRoot
  t1 := Elkies28.K28R001.datum175.translatedRoot
  t2 := Elkies28.K28R001.datum176.translatedRoot
  exponent := Elkies28.K28R001.datum174.exponent
  root0 := Elkies28.K28R001.datum174.root
  root1 := Elkies28.K28R001.datum175.root
  root2 := Elkies28.K28R001.datum176.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133709)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨389, by decide⟩ ⟨390, by decide⟩ ⟨391, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133709) = [(389, 2), (390, 2), (391, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum174 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum175 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum176 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R001.datum174 (mem001 Elkies28.K28R001.datum174 hm0) ⟨389, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R001.datum175 (mem001 Elkies28.K28R001.datum175 hm1) ⟨390, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R001.datum176 (mem001 Elkies28.K28R001.datum176 hm2) ⟨391, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133709

namespace Row133710
local instance : Fact (Nat.Prime 2707) := ⟨Elkies28.K28R001.datum177.prime⟩
noncomputable def split : SplitData 2707 where
  t0 := Elkies28.K28R001.datum177.translatedRoot
  t1 := Elkies28.K28R001.datum178.translatedRoot
  t2 := Elkies28.K28R001.datum179.translatedRoot
  exponent := Elkies28.K28R001.datum177.exponent
  root0 := Elkies28.K28R001.datum177.root
  root1 := Elkies28.K28R001.datum178.root
  root2 := Elkies28.K28R001.datum179.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133710)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨392, by decide⟩ ⟨393, by decide⟩ ⟨394, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133710) = [(392, 2), (393, 2), (394, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum177 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum178 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum179 ∈ Elkies28.K28C001.rawData := by simp [Elkies28.K28C001.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R001.datum177 (mem001 Elkies28.K28R001.datum177 hm0) ⟨392, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R001.datum178 (mem001 Elkies28.K28R001.datum178 hm1) ⟨393, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R001.datum179 (mem001 Elkies28.K28R001.datum179 hm2) ⟨394, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133710

namespace Row133711
local instance : Fact (Nat.Prime 2767) := ⟨Elkies28.K28R001.datum185.prime⟩
noncomputable def split : SplitData 2767 where
  t0 := Elkies28.K28R001.datum185.translatedRoot
  t1 := Elkies28.K28R001.datum186.translatedRoot
  t2 := Elkies28.K28R001.datum187.translatedRoot
  exponent := Elkies28.K28R001.datum185.exponent
  root0 := Elkies28.K28R001.datum185.root
  root1 := Elkies28.K28R001.datum186.root
  root2 := Elkies28.K28R001.datum187.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133711)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨400, by decide⟩ ⟨401, by decide⟩ ⟨402, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133711) = [(400, 2), (401, 2), (402, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum185 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum186 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum187 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R001.datum185 (mem002 Elkies28.K28R001.datum185 hm0) ⟨400, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R001.datum186 (mem002 Elkies28.K28R001.datum186 hm1) ⟨401, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R001.datum187 (mem002 Elkies28.K28R001.datum187 hm2) ⟨402, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133711

namespace Row133712
local instance : Fact (Nat.Prime 2801) := ⟨Elkies28.K28R001.datum190.prime⟩
noncomputable def split : SplitData 2801 where
  t0 := Elkies28.K28R001.datum190.translatedRoot
  t1 := Elkies28.K28R001.datum191.translatedRoot
  t2 := Elkies28.K28R001.datum192.translatedRoot
  exponent := Elkies28.K28R001.datum190.exponent
  root0 := Elkies28.K28R001.datum190.root
  root1 := Elkies28.K28R001.datum191.root
  root2 := Elkies28.K28R001.datum192.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133712)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨405, by decide⟩ ⟨406, by decide⟩ ⟨407, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133712) = [(405, 2), (406, 2), (407, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum190 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum191 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum192 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R001.datum190 (mem002 Elkies28.K28R001.datum190 hm0) ⟨405, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R001.datum191 (mem002 Elkies28.K28R001.datum191 hm1) ⟨406, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R001.datum192 (mem002 Elkies28.K28R001.datum192 hm2) ⟨407, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133712

namespace Row133713
local instance : Fact (Nat.Prime 2819) := ⟨Elkies28.K28R001.datum193.prime⟩
noncomputable def split : SplitData 2819 where
  t0 := Elkies28.K28R001.datum193.translatedRoot
  t1 := Elkies28.K28R001.datum194.translatedRoot
  t2 := Elkies28.K28R001.datum195.translatedRoot
  exponent := Elkies28.K28R001.datum193.exponent
  root0 := Elkies28.K28R001.datum193.root
  root1 := Elkies28.K28R001.datum194.root
  root2 := Elkies28.K28R001.datum195.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133713)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨408, by decide⟩ ⟨409, by decide⟩ ⟨410, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133713) = [(408, 2), (409, 2), (410, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum193 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum194 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum195 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R001.datum193 (mem002 Elkies28.K28R001.datum193 hm0) ⟨408, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R001.datum194 (mem002 Elkies28.K28R001.datum194 hm1) ⟨409, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R001.datum195 (mem002 Elkies28.K28R001.datum195 hm2) ⟨410, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133713

namespace Row133714
local instance : Fact (Nat.Prime 2857) := ⟨Elkies28.K28R001.datum199.prime⟩
noncomputable def split : SplitData 2857 where
  t0 := Elkies28.K28R001.datum199.translatedRoot
  t1 := Elkies28.K28R002.datum000.translatedRoot
  t2 := Elkies28.K28R002.datum001.translatedRoot
  exponent := Elkies28.K28R001.datum199.exponent
  root0 := Elkies28.K28R001.datum199.root
  root1 := Elkies28.K28R002.datum000.root
  root2 := Elkies28.K28R002.datum001.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133714)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨414, by decide⟩ ⟨415, by decide⟩ ⟨416, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133714) = [(414, 2), (415, 2), (416, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum199 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum000 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum001 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R001.datum199 (mem002 Elkies28.K28R001.datum199 hm0) ⟨414, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R002.datum000 (mem002 Elkies28.K28R002.datum000 hm1) ⟨415, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R002.datum001 (mem002 Elkies28.K28R002.datum001 hm2) ⟨416, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133714

namespace Row133715
local instance : Fact (Nat.Prime 2917) := ⟨Elkies28.K28R002.datum003.prime⟩
noncomputable def split : SplitData 2917 where
  t0 := Elkies28.K28R002.datum003.translatedRoot
  t1 := Elkies28.K28R002.datum004.translatedRoot
  t2 := Elkies28.K28R002.datum005.translatedRoot
  exponent := Elkies28.K28R002.datum003.exponent
  root0 := Elkies28.K28R002.datum003.root
  root1 := Elkies28.K28R002.datum004.root
  root2 := Elkies28.K28R002.datum005.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133715)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨418, by decide⟩ ⟨419, by decide⟩ ⟨420, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133715) = [(418, 2), (419, 2), (420, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum003 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum004 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum005 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R002.datum003 (mem002 Elkies28.K28R002.datum003 hm0) ⟨418, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R002.datum004 (mem002 Elkies28.K28R002.datum004 hm1) ⟨419, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R002.datum005 (mem002 Elkies28.K28R002.datum005 hm2) ⟨420, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133715

namespace Row133716
local instance : Fact (Nat.Prime 2971) := ⟨Elkies28.K28R002.datum010.prime⟩
noncomputable def split : SplitData 2971 where
  t0 := Elkies28.K28R002.datum010.translatedRoot
  t1 := Elkies28.K28R002.datum011.translatedRoot
  t2 := Elkies28.K28R002.datum012.translatedRoot
  exponent := Elkies28.K28R002.datum010.exponent
  root0 := Elkies28.K28R002.datum010.root
  root1 := Elkies28.K28R002.datum011.root
  root2 := Elkies28.K28R002.datum012.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133716)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨425, by decide⟩ ⟨426, by decide⟩ ⟨427, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133716) = [(425, 2), (426, 2), (427, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum010 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum011 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum012 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R002.datum010 (mem002 Elkies28.K28R002.datum010 hm0) ⟨425, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R002.datum011 (mem002 Elkies28.K28R002.datum011 hm1) ⟨426, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R002.datum012 (mem002 Elkies28.K28R002.datum012 hm2) ⟨427, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133716

namespace Row133717
local instance : Fact (Nat.Prime 3023) := ⟨Elkies28.K28R002.datum016.prime⟩
noncomputable def split : SplitData 3023 where
  t0 := Elkies28.K28R002.datum016.translatedRoot
  t1 := Elkies28.K28R002.datum017.translatedRoot
  t2 := Elkies28.K28R002.datum018.translatedRoot
  exponent := Elkies28.K28R002.datum016.exponent
  root0 := Elkies28.K28R002.datum016.root
  root1 := Elkies28.K28R002.datum017.root
  root2 := Elkies28.K28R002.datum018.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133717)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨431, by decide⟩ ⟨432, by decide⟩ ⟨433, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133717) = [(431, 2), (432, 2), (433, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum016 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum017 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum018 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R002.datum016 (mem002 Elkies28.K28R002.datum016 hm0) ⟨431, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R002.datum017 (mem002 Elkies28.K28R002.datum017 hm1) ⟨432, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R002.datum018 (mem002 Elkies28.K28R002.datum018 hm2) ⟨433, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133717

namespace Row133718
local instance : Fact (Nat.Prime 3137) := ⟨Elkies28.K28R002.datum025.prime⟩
noncomputable def split : SplitData 3137 where
  t0 := Elkies28.K28R002.datum025.translatedRoot
  t1 := Elkies28.K28R002.datum026.translatedRoot
  t2 := Elkies28.K28R002.datum027.translatedRoot
  exponent := Elkies28.K28R002.datum025.exponent
  root0 := Elkies28.K28R002.datum025.root
  root1 := Elkies28.K28R002.datum026.root
  root2 := Elkies28.K28R002.datum027.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133718)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨440, by decide⟩ ⟨441, by decide⟩ ⟨442, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133718) = [(440, 2), (441, 2), (442, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum025 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum026 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum027 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R002.datum025 (mem002 Elkies28.K28R002.datum025 hm0) ⟨440, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R002.datum026 (mem002 Elkies28.K28R002.datum026 hm1) ⟨441, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R002.datum027 (mem002 Elkies28.K28R002.datum027 hm2) ⟨442, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133718

namespace Row133719
local instance : Fact (Nat.Prime 3169) := ⟨Elkies28.K28R002.datum030.prime⟩
noncomputable def split : SplitData 3169 where
  t0 := Elkies28.K28R002.datum030.translatedRoot
  t1 := Elkies28.K28R002.datum031.translatedRoot
  t2 := Elkies28.K28R002.datum032.translatedRoot
  exponent := Elkies28.K28R002.datum030.exponent
  root0 := Elkies28.K28R002.datum030.root
  root1 := Elkies28.K28R002.datum031.root
  root2 := Elkies28.K28R002.datum032.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133719)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨445, by decide⟩ ⟨446, by decide⟩ ⟨447, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133719) = [(445, 2), (446, 2), (447, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum030 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum031 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum032 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R002.datum030 (mem002 Elkies28.K28R002.datum030 hm0) ⟨445, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R002.datum031 (mem002 Elkies28.K28R002.datum031 hm1) ⟨446, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R002.datum032 (mem002 Elkies28.K28R002.datum032 hm2) ⟨447, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133719

namespace Row133720
local instance : Fact (Nat.Prime 3191) := ⟨Elkies28.K28R002.datum033.prime⟩
noncomputable def split : SplitData 3191 where
  t0 := Elkies28.K28R002.datum033.translatedRoot
  t1 := Elkies28.K28R002.datum034.translatedRoot
  t2 := Elkies28.K28R002.datum035.translatedRoot
  exponent := Elkies28.K28R002.datum033.exponent
  root0 := Elkies28.K28R002.datum033.root
  root1 := Elkies28.K28R002.datum034.root
  root2 := Elkies28.K28R002.datum035.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133720)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨448, by decide⟩ ⟨449, by decide⟩ ⟨450, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133720) = [(448, 2), (449, 2), (450, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum033 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum034 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum035 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R002.datum033 (mem002 Elkies28.K28R002.datum033 hm0) ⟨448, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R002.datum034 (mem002 Elkies28.K28R002.datum034 hm1) ⟨449, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R002.datum035 (mem002 Elkies28.K28R002.datum035 hm2) ⟨450, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133720

namespace Row133721
local instance : Fact (Nat.Prime 3257) := ⟨Elkies28.K28R002.datum041.prime⟩
noncomputable def split : SplitData 3257 where
  t0 := Elkies28.K28R002.datum041.translatedRoot
  t1 := Elkies28.K28R002.datum042.translatedRoot
  t2 := Elkies28.K28R002.datum043.translatedRoot
  exponent := Elkies28.K28R002.datum041.exponent
  root0 := Elkies28.K28R002.datum041.root
  root1 := Elkies28.K28R002.datum042.root
  root2 := Elkies28.K28R002.datum043.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133721)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨456, by decide⟩ ⟨457, by decide⟩ ⟨458, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133721) = [(456, 2), (457, 2), (458, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum041 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum042 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum043 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R002.datum041 (mem002 Elkies28.K28R002.datum041 hm0) ⟨456, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R002.datum042 (mem002 Elkies28.K28R002.datum042 hm1) ⟨457, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R002.datum043 (mem002 Elkies28.K28R002.datum043 hm2) ⟨458, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133721

namespace Row133722
local instance : Fact (Nat.Prime 3331) := ⟨Elkies28.K28R002.datum047.prime⟩
noncomputable def split : SplitData 3331 where
  t0 := Elkies28.K28R002.datum047.translatedRoot
  t1 := Elkies28.K28R002.datum048.translatedRoot
  t2 := Elkies28.K28R002.datum049.translatedRoot
  exponent := Elkies28.K28R002.datum047.exponent
  root0 := Elkies28.K28R002.datum047.root
  root1 := Elkies28.K28R002.datum048.root
  root2 := Elkies28.K28R002.datum049.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133722)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨462, by decide⟩ ⟨463, by decide⟩ ⟨464, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133722) = [(462, 2), (463, 2), (464, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum047 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum048 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum049 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R002.datum047 (mem002 Elkies28.K28R002.datum047 hm0) ⟨462, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R002.datum048 (mem002 Elkies28.K28R002.datum048 hm1) ⟨463, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R002.datum049 (mem002 Elkies28.K28R002.datum049 hm2) ⟨464, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133722

namespace Row133723
local instance : Fact (Nat.Prime 3407) := ⟨Elkies28.K28R002.datum057.prime⟩
noncomputable def split : SplitData 3407 where
  t0 := Elkies28.K28R002.datum057.translatedRoot
  t1 := Elkies28.K28R002.datum058.translatedRoot
  t2 := Elkies28.K28R002.datum059.translatedRoot
  exponent := Elkies28.K28R002.datum057.exponent
  root0 := Elkies28.K28R002.datum057.root
  root1 := Elkies28.K28R002.datum058.root
  root2 := Elkies28.K28R002.datum059.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133723)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨472, by decide⟩ ⟨473, by decide⟩ ⟨474, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133723) = [(472, 2), (473, 2), (474, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum057 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum058 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum059 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R002.datum057 (mem002 Elkies28.K28R002.datum057 hm0) ⟨472, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R002.datum058 (mem002 Elkies28.K28R002.datum058 hm1) ⟨473, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R002.datum059 (mem002 Elkies28.K28R002.datum059 hm2) ⟨474, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133723

namespace Row133724
local instance : Fact (Nat.Prime 3607) := ⟨Elkies28.K28R002.datum073.prime⟩
noncomputable def split : SplitData 3607 where
  t0 := Elkies28.K28R002.datum073.translatedRoot
  t1 := Elkies28.K28R002.datum074.translatedRoot
  t2 := Elkies28.K28R002.datum075.translatedRoot
  exponent := Elkies28.K28R002.datum073.exponent
  root0 := Elkies28.K28R002.datum073.root
  root1 := Elkies28.K28R002.datum074.root
  root2 := Elkies28.K28R002.datum075.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133724)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨488, by decide⟩ ⟨489, by decide⟩ ⟨490, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133724) = [(488, 2), (489, 2), (490, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum073 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum074 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum075 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R002.datum073 (mem002 Elkies28.K28R002.datum073 hm0) ⟨488, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R002.datum074 (mem002 Elkies28.K28R002.datum074 hm1) ⟨489, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R002.datum075 (mem002 Elkies28.K28R002.datum075 hm2) ⟨490, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133724

namespace Row133725
local instance : Fact (Nat.Prime 3623) := ⟨Elkies28.K28R002.datum077.prime⟩
noncomputable def split : SplitData 3623 where
  t0 := Elkies28.K28R002.datum077.translatedRoot
  t1 := Elkies28.K28R002.datum078.translatedRoot
  t2 := Elkies28.K28R002.datum079.translatedRoot
  exponent := Elkies28.K28R002.datum077.exponent
  root0 := Elkies28.K28R002.datum077.root
  root1 := Elkies28.K28R002.datum078.root
  root2 := Elkies28.K28R002.datum079.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133725)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨492, by decide⟩ ⟨493, by decide⟩ ⟨494, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133725) = [(492, 2), (493, 2), (494, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum077 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum078 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum079 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R002.datum077 (mem002 Elkies28.K28R002.datum077 hm0) ⟨492, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R002.datum078 (mem002 Elkies28.K28R002.datum078 hm1) ⟨493, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R002.datum079 (mem002 Elkies28.K28R002.datum079 hm2) ⟨494, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133725

namespace Row133726
local instance : Fact (Nat.Prime 3643) := ⟨Elkies28.K28R002.datum081.prime⟩
noncomputable def split : SplitData 3643 where
  t0 := Elkies28.K28R002.datum081.translatedRoot
  t1 := Elkies28.K28R002.datum082.translatedRoot
  t2 := Elkies28.K28R002.datum083.translatedRoot
  exponent := Elkies28.K28R002.datum081.exponent
  root0 := Elkies28.K28R002.datum081.root
  root1 := Elkies28.K28R002.datum082.root
  root2 := Elkies28.K28R002.datum083.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133726)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨496, by decide⟩ ⟨497, by decide⟩ ⟨498, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133726) = [(496, 2), (497, 2), (498, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum081 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum082 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum083 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R002.datum081 (mem002 Elkies28.K28R002.datum081 hm0) ⟨496, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R002.datum082 (mem002 Elkies28.K28R002.datum082 hm1) ⟨497, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R002.datum083 (mem002 Elkies28.K28R002.datum083 hm2) ⟨498, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133726

namespace Row133727
local instance : Fact (Nat.Prime 3659) := ⟨Elkies28.K28R002.datum084.prime⟩
noncomputable def split : SplitData 3659 where
  t0 := Elkies28.K28R002.datum084.translatedRoot
  t1 := Elkies28.K28R002.datum085.translatedRoot
  t2 := Elkies28.K28R002.datum086.translatedRoot
  exponent := Elkies28.K28R002.datum084.exponent
  root0 := Elkies28.K28R002.datum084.root
  root1 := Elkies28.K28R002.datum085.root
  root2 := Elkies28.K28R002.datum086.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133727)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨499, by decide⟩ ⟨500, by decide⟩ ⟨501, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133727) = [(499, 2), (500, 2), (501, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum084 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum085 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum086 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R002.datum084 (mem002 Elkies28.K28R002.datum084 hm0) ⟨499, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R002.datum085 (mem002 Elkies28.K28R002.datum085 hm1) ⟨500, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R002.datum086 (mem002 Elkies28.K28R002.datum086 hm2) ⟨501, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133727

namespace Row133728
local instance : Fact (Nat.Prime 3677) := ⟨Elkies28.K28R002.datum089.prime⟩
noncomputable def split : SplitData 3677 where
  t0 := Elkies28.K28R002.datum089.translatedRoot
  t1 := Elkies28.K28R002.datum090.translatedRoot
  t2 := Elkies28.K28R002.datum091.translatedRoot
  exponent := Elkies28.K28R002.datum089.exponent
  root0 := Elkies28.K28R002.datum089.root
  root1 := Elkies28.K28R002.datum090.root
  root2 := Elkies28.K28R002.datum091.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133728)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨504, by decide⟩ ⟨505, by decide⟩ ⟨506, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133728) = [(504, 2), (505, 2), (506, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum089 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum090 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum091 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R002.datum089 (mem002 Elkies28.K28R002.datum089 hm0) ⟨504, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R002.datum090 (mem002 Elkies28.K28R002.datum090 hm1) ⟨505, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R002.datum091 (mem002 Elkies28.K28R002.datum091 hm2) ⟨506, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133728

namespace Row133729
local instance : Fact (Nat.Prime 3739) := ⟨Elkies28.K28R002.datum098.prime⟩
noncomputable def split : SplitData 3739 where
  t0 := Elkies28.K28R002.datum098.translatedRoot
  t1 := Elkies28.K28R002.datum099.translatedRoot
  t2 := Elkies28.K28R002.datum100.translatedRoot
  exponent := Elkies28.K28R002.datum098.exponent
  root0 := Elkies28.K28R002.datum098.root
  root1 := Elkies28.K28R002.datum099.root
  root2 := Elkies28.K28R002.datum100.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133729)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨513, by decide⟩ ⟨514, by decide⟩ ⟨515, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133729) = [(513, 2), (514, 2), (515, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum098 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum099 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum100 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R002.datum098 (mem002 Elkies28.K28R002.datum098 hm0) ⟨513, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R002.datum099 (mem002 Elkies28.K28R002.datum099 hm1) ⟨514, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R002.datum100 (mem002 Elkies28.K28R002.datum100 hm2) ⟨515, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133729

namespace Row133730
local instance : Fact (Nat.Prime 3761) := ⟨Elkies28.K28R002.datum101.prime⟩
noncomputable def split : SplitData 3761 where
  t0 := Elkies28.K28R002.datum101.translatedRoot
  t1 := Elkies28.K28R002.datum102.translatedRoot
  t2 := Elkies28.K28R002.datum103.translatedRoot
  exponent := Elkies28.K28R002.datum101.exponent
  root0 := Elkies28.K28R002.datum101.root
  root1 := Elkies28.K28R002.datum102.root
  root2 := Elkies28.K28R002.datum103.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133730)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨516, by decide⟩ ⟨517, by decide⟩ ⟨518, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133730) = [(516, 2), (517, 2), (518, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum101 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum102 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum103 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R002.datum101 (mem002 Elkies28.K28R002.datum101 hm0) ⟨516, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R002.datum102 (mem002 Elkies28.K28R002.datum102 hm1) ⟨517, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R002.datum103 (mem002 Elkies28.K28R002.datum103 hm2) ⟨518, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133730

namespace Row133731
local instance : Fact (Nat.Prime 3797) := ⟨Elkies28.K28R002.datum104.prime⟩
noncomputable def split : SplitData 3797 where
  t0 := Elkies28.K28R002.datum104.translatedRoot
  t1 := Elkies28.K28R002.datum105.translatedRoot
  t2 := Elkies28.K28R002.datum106.translatedRoot
  exponent := Elkies28.K28R002.datum104.exponent
  root0 := Elkies28.K28R002.datum104.root
  root1 := Elkies28.K28R002.datum105.root
  root2 := Elkies28.K28R002.datum106.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133731)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨519, by decide⟩ ⟨520, by decide⟩ ⟨521, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133731) = [(519, 2), (520, 2), (521, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum104 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum105 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum106 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R002.datum104 (mem002 Elkies28.K28R002.datum104 hm0) ⟨519, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R002.datum105 (mem002 Elkies28.K28R002.datum105 hm1) ⟨520, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R002.datum106 (mem002 Elkies28.K28R002.datum106 hm2) ⟨521, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133731

namespace Row133732
local instance : Fact (Nat.Prime 3889) := ⟨Elkies28.K28R002.datum113.prime⟩
noncomputable def split : SplitData 3889 where
  t0 := Elkies28.K28R002.datum113.translatedRoot
  t1 := Elkies28.K28R002.datum114.translatedRoot
  t2 := Elkies28.K28R002.datum115.translatedRoot
  exponent := Elkies28.K28R002.datum113.exponent
  root0 := Elkies28.K28R002.datum113.root
  root1 := Elkies28.K28R002.datum114.root
  root2 := Elkies28.K28R002.datum115.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133732)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨528, by decide⟩ ⟨529, by decide⟩ ⟨530, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133732) = [(528, 2), (529, 2), (530, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum113 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum114 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum115 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R002.datum113 (mem002 Elkies28.K28R002.datum113 hm0) ⟨528, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R002.datum114 (mem002 Elkies28.K28R002.datum114 hm1) ⟨529, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R002.datum115 (mem002 Elkies28.K28R002.datum115 hm2) ⟨530, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133732

namespace Row133733
local instance : Fact (Nat.Prime 3931) := ⟨Elkies28.K28R002.datum118.prime⟩
noncomputable def split : SplitData 3931 where
  t0 := Elkies28.K28R002.datum118.translatedRoot
  t1 := Elkies28.K28R002.datum119.translatedRoot
  t2 := Elkies28.K28R002.datum120.translatedRoot
  exponent := Elkies28.K28R002.datum118.exponent
  root0 := Elkies28.K28R002.datum118.root
  root1 := Elkies28.K28R002.datum119.root
  root2 := Elkies28.K28R002.datum120.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133733)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨533, by decide⟩ ⟨534, by decide⟩ ⟨535, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133733) = [(533, 2), (534, 2), (535, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum118 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum119 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum120 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R002.datum118 (mem002 Elkies28.K28R002.datum118 hm0) ⟨533, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R002.datum119 (mem002 Elkies28.K28R002.datum119 hm1) ⟨534, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R002.datum120 (mem002 Elkies28.K28R002.datum120 hm2) ⟨535, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133733

namespace Row133734
local instance : Fact (Nat.Prime 3989) := ⟨Elkies28.K28R002.datum122.prime⟩
noncomputable def split : SplitData 3989 where
  t0 := Elkies28.K28R002.datum122.translatedRoot
  t1 := Elkies28.K28R002.datum123.translatedRoot
  t2 := Elkies28.K28R002.datum124.translatedRoot
  exponent := Elkies28.K28R002.datum122.exponent
  root0 := Elkies28.K28R002.datum122.root
  root1 := Elkies28.K28R002.datum123.root
  root2 := Elkies28.K28R002.datum124.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133734)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨537, by decide⟩ ⟨538, by decide⟩ ⟨539, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133734) = [(537, 2), (538, 2), (539, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum122 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum123 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum124 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R002.datum122 (mem002 Elkies28.K28R002.datum122 hm0) ⟨537, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R002.datum123 (mem002 Elkies28.K28R002.datum123 hm1) ⟨538, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R002.datum124 (mem002 Elkies28.K28R002.datum124 hm2) ⟨539, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133734

namespace Row133735
local instance : Fact (Nat.Prime 4027) := ⟨Elkies28.K28R002.datum130.prime⟩
noncomputable def split : SplitData 4027 where
  t0 := Elkies28.K28R002.datum130.translatedRoot
  t1 := Elkies28.K28R002.datum131.translatedRoot
  t2 := Elkies28.K28R002.datum132.translatedRoot
  exponent := Elkies28.K28R002.datum130.exponent
  root0 := Elkies28.K28R002.datum130.root
  root1 := Elkies28.K28R002.datum131.root
  root2 := Elkies28.K28R002.datum132.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133735)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨545, by decide⟩ ⟨546, by decide⟩ ⟨547, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133735) = [(545, 2), (546, 2), (547, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum130 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum131 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum132 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R002.datum130 (mem002 Elkies28.K28R002.datum130 hm0) ⟨545, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R002.datum131 (mem002 Elkies28.K28R002.datum131 hm1) ⟨546, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R002.datum132 (mem002 Elkies28.K28R002.datum132 hm2) ⟨547, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133735

namespace Row133736
local instance : Fact (Nat.Prime 4129) := ⟨Elkies28.K28R002.datum141.prime⟩
noncomputable def split : SplitData 4129 where
  t0 := Elkies28.K28R002.datum141.translatedRoot
  t1 := Elkies28.K28R002.datum142.translatedRoot
  t2 := Elkies28.K28R002.datum143.translatedRoot
  exponent := Elkies28.K28R002.datum141.exponent
  root0 := Elkies28.K28R002.datum141.root
  root1 := Elkies28.K28R002.datum142.root
  root2 := Elkies28.K28R002.datum143.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133736)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨556, by decide⟩ ⟨557, by decide⟩ ⟨558, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133736) = [(556, 2), (557, 2), (558, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum141 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum142 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum143 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R002.datum141 (mem002 Elkies28.K28R002.datum141 hm0) ⟨556, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R002.datum142 (mem002 Elkies28.K28R002.datum142 hm1) ⟨557, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R002.datum143 (mem002 Elkies28.K28R002.datum143 hm2) ⟨558, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133736

namespace Row133737
local instance : Fact (Nat.Prime 4159) := ⟨Elkies28.K28R002.datum148.prime⟩
noncomputable def split : SplitData 4159 where
  t0 := Elkies28.K28R002.datum148.translatedRoot
  t1 := Elkies28.K28R002.datum149.translatedRoot
  t2 := Elkies28.K28R002.datum150.translatedRoot
  exponent := Elkies28.K28R002.datum148.exponent
  root0 := Elkies28.K28R002.datum148.root
  root1 := Elkies28.K28R002.datum149.root
  root2 := Elkies28.K28R002.datum150.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133737)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨563, by decide⟩ ⟨564, by decide⟩ ⟨565, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133737) = [(563, 2), (564, 2), (565, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum148 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum149 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum150 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R002.datum148 (mem002 Elkies28.K28R002.datum148 hm0) ⟨563, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R002.datum149 (mem002 Elkies28.K28R002.datum149 hm1) ⟨564, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R002.datum150 (mem002 Elkies28.K28R002.datum150 hm2) ⟨565, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133737

namespace Row133738
local instance : Fact (Nat.Prime 4217) := ⟨Elkies28.K28R002.datum153.prime⟩
noncomputable def split : SplitData 4217 where
  t0 := Elkies28.K28R002.datum153.translatedRoot
  t1 := Elkies28.K28R002.datum154.translatedRoot
  t2 := Elkies28.K28R002.datum155.translatedRoot
  exponent := Elkies28.K28R002.datum153.exponent
  root0 := Elkies28.K28R002.datum153.root
  root1 := Elkies28.K28R002.datum154.root
  root2 := Elkies28.K28R002.datum155.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133738)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨568, by decide⟩ ⟨569, by decide⟩ ⟨570, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133738) = [(568, 2), (569, 2), (570, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum153 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum154 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum155 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R002.datum153 (mem002 Elkies28.K28R002.datum153 hm0) ⟨568, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R002.datum154 (mem002 Elkies28.K28R002.datum154 hm1) ⟨569, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R002.datum155 (mem002 Elkies28.K28R002.datum155 hm2) ⟨570, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133738

namespace Row133739
local instance : Fact (Nat.Prime 4337) := ⟨Elkies28.K28R002.datum163.prime⟩
noncomputable def split : SplitData 4337 where
  t0 := Elkies28.K28R002.datum163.translatedRoot
  t1 := Elkies28.K28R002.datum164.translatedRoot
  t2 := Elkies28.K28R002.datum165.translatedRoot
  exponent := Elkies28.K28R002.datum163.exponent
  root0 := Elkies28.K28R002.datum163.root
  root1 := Elkies28.K28R002.datum164.root
  root2 := Elkies28.K28R002.datum165.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133739)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨578, by decide⟩ ⟨579, by decide⟩ ⟨580, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133739) = [(578, 2), (579, 2), (580, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum163 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum164 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum165 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R002.datum163 (mem002 Elkies28.K28R002.datum163 hm0) ⟨578, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R002.datum164 (mem002 Elkies28.K28R002.datum164 hm1) ⟨579, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R002.datum165 (mem002 Elkies28.K28R002.datum165 hm2) ⟨580, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133739

namespace Row133740
local instance : Fact (Nat.Prime 4409) := ⟨Elkies28.K28R002.datum173.prime⟩
noncomputable def split : SplitData 4409 where
  t0 := Elkies28.K28R002.datum173.translatedRoot
  t1 := Elkies28.K28R002.datum174.translatedRoot
  t2 := Elkies28.K28R002.datum175.translatedRoot
  exponent := Elkies28.K28R002.datum173.exponent
  root0 := Elkies28.K28R002.datum173.root
  root1 := Elkies28.K28R002.datum174.root
  root2 := Elkies28.K28R002.datum175.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133740)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨588, by decide⟩ ⟨589, by decide⟩ ⟨590, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133740) = [(588, 2), (589, 2), (590, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum173 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum174 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum175 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R002.datum173 (mem002 Elkies28.K28R002.datum173 hm0) ⟨588, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R002.datum174 (mem002 Elkies28.K28R002.datum174 hm1) ⟨589, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R002.datum175 (mem002 Elkies28.K28R002.datum175 hm2) ⟨590, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133740

namespace Row133741
local instance : Fact (Nat.Prime 4451) := ⟨Elkies28.K28R002.datum178.prime⟩
noncomputable def split : SplitData 4451 where
  t0 := Elkies28.K28R002.datum178.translatedRoot
  t1 := Elkies28.K28R002.datum179.translatedRoot
  t2 := Elkies28.K28R002.datum180.translatedRoot
  exponent := Elkies28.K28R002.datum178.exponent
  root0 := Elkies28.K28R002.datum178.root
  root1 := Elkies28.K28R002.datum179.root
  root2 := Elkies28.K28R002.datum180.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133741)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨593, by decide⟩ ⟨594, by decide⟩ ⟨595, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133741) = [(593, 2), (594, 2), (595, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum178 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum179 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum180 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R002.datum178 (mem002 Elkies28.K28R002.datum178 hm0) ⟨593, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R002.datum179 (mem002 Elkies28.K28R002.datum179 hm1) ⟨594, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R002.datum180 (mem002 Elkies28.K28R002.datum180 hm2) ⟨595, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133741

namespace Row133742
local instance : Fact (Nat.Prime 4493) := ⟨Elkies28.K28R002.datum183.prime⟩
noncomputable def split : SplitData 4493 where
  t0 := Elkies28.K28R002.datum183.translatedRoot
  t1 := Elkies28.K28R002.datum184.translatedRoot
  t2 := Elkies28.K28R002.datum185.translatedRoot
  exponent := Elkies28.K28R002.datum183.exponent
  root0 := Elkies28.K28R002.datum183.root
  root1 := Elkies28.K28R002.datum184.root
  root2 := Elkies28.K28R002.datum185.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133742)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨598, by decide⟩ ⟨599, by decide⟩ ⟨600, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133742) = [(598, 2), (599, 2), (600, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum183 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum184 ∈ Elkies28.K28C002.rawData := by simp [Elkies28.K28C002.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum185 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R002.datum183 (mem002 Elkies28.K28R002.datum183 hm0) ⟨598, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R002.datum184 (mem002 Elkies28.K28R002.datum184 hm1) ⟨599, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R002.datum185 (mem003 Elkies28.K28R002.datum185 hm2) ⟨600, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133742

namespace Row133743
local instance : Fact (Nat.Prime 4513) := ⟨Elkies28.K28R002.datum187.prime⟩
noncomputable def split : SplitData 4513 where
  t0 := Elkies28.K28R002.datum187.translatedRoot
  t1 := Elkies28.K28R002.datum188.translatedRoot
  t2 := Elkies28.K28R002.datum189.translatedRoot
  exponent := Elkies28.K28R002.datum187.exponent
  root0 := Elkies28.K28R002.datum187.root
  root1 := Elkies28.K28R002.datum188.root
  root2 := Elkies28.K28R002.datum189.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133743)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨602, by decide⟩ ⟨603, by decide⟩ ⟨604, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133743) = [(602, 2), (603, 2), (604, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum187 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum188 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum189 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R002.datum187 (mem003 Elkies28.K28R002.datum187 hm0) ⟨602, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R002.datum188 (mem003 Elkies28.K28R002.datum188 hm1) ⟨603, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R002.datum189 (mem003 Elkies28.K28R002.datum189 hm2) ⟨604, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133743

namespace Row133744
local instance : Fact (Nat.Prime 4517) := ⟨Elkies28.K28R002.datum190.prime⟩
noncomputable def split : SplitData 4517 where
  t0 := Elkies28.K28R002.datum190.translatedRoot
  t1 := Elkies28.K28R002.datum191.translatedRoot
  t2 := Elkies28.K28R002.datum192.translatedRoot
  exponent := Elkies28.K28R002.datum190.exponent
  root0 := Elkies28.K28R002.datum190.root
  root1 := Elkies28.K28R002.datum191.root
  root2 := Elkies28.K28R002.datum192.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133744)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨605, by decide⟩ ⟨606, by decide⟩ ⟨607, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133744) = [(605, 2), (606, 2), (607, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum190 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum191 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum192 ∈ Elkies28.K28C003.rawData := by simp [Elkies28.K28C003.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R002.datum190 (mem003 Elkies28.K28R002.datum190 hm0) ⟨605, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R002.datum191 (mem003 Elkies28.K28R002.datum191 hm1) ⟨606, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R002.datum192 (mem003 Elkies28.K28R002.datum192 hm2) ⟨607, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133744

def part000 : List (Fin 149155) := [rowFin 133645, rowFin 133646, rowFin 133647, rowFin 133648, rowFin 133649, rowFin 133650, rowFin 133651, rowFin 133652, rowFin 133653, rowFin 133654]

def part001 : List (Fin 149155) := [rowFin 133655, rowFin 133656, rowFin 133657, rowFin 133658, rowFin 133659, rowFin 133660, rowFin 133661, rowFin 133662, rowFin 133663, rowFin 133664]

def part002 : List (Fin 149155) := [rowFin 133665, rowFin 133666, rowFin 133667, rowFin 133668, rowFin 133669, rowFin 133670, rowFin 133671, rowFin 133672, rowFin 133673, rowFin 133674]

def part003 : List (Fin 149155) := [rowFin 133675, rowFin 133676, rowFin 133677, rowFin 133678, rowFin 133679, rowFin 133680, rowFin 133681, rowFin 133682, rowFin 133683, rowFin 133684]

def part004 : List (Fin 149155) := [rowFin 133685, rowFin 133686, rowFin 133687, rowFin 133688, rowFin 133689, rowFin 133690, rowFin 133691, rowFin 133692, rowFin 133693, rowFin 133694]

def part005 : List (Fin 149155) := [rowFin 133695, rowFin 133696, rowFin 133697, rowFin 133698, rowFin 133699, rowFin 133700, rowFin 133701, rowFin 133702, rowFin 133703, rowFin 133704]

def part006 : List (Fin 149155) := [rowFin 133705, rowFin 133706, rowFin 133707, rowFin 133708, rowFin 133709, rowFin 133710, rowFin 133711, rowFin 133712, rowFin 133713, rowFin 133714]

def part007 : List (Fin 149155) := [rowFin 133715, rowFin 133716, rowFin 133717, rowFin 133718, rowFin 133719, rowFin 133720, rowFin 133721, rowFin 133722, rowFin 133723, rowFin 133724]

def part008 : List (Fin 149155) := [rowFin 133725, rowFin 133726, rowFin 133727, rowFin 133728, rowFin 133729, rowFin 133730, rowFin 133731, rowFin 133732, rowFin 133733, rowFin 133734]

def part009 : List (Fin 149155) := [rowFin 133735, rowFin 133736, rowFin 133737, rowFin 133738, rowFin 133739, rowFin 133740, rowFin 133741, rowFin 133742, rowFin 133743, rowFin 133744]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row133645.done (And.intro Row133646.done (And.intro Row133647.done (And.intro Row133648.done (And.intro Row133649.done (And.intro Row133650.done (And.intro Row133651.done (And.intro Row133652.done (And.intro Row133653.done (Row133654.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row133655.done (And.intro Row133656.done (And.intro Row133657.done (And.intro Row133658.done (And.intro Row133659.done (And.intro Row133660.done (And.intro Row133661.done (And.intro Row133662.done (And.intro Row133663.done (Row133664.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row133665.done (And.intro Row133666.done (And.intro Row133667.done (And.intro Row133668.done (And.intro Row133669.done (And.intro Row133670.done (And.intro Row133671.done (And.intro Row133672.done (And.intro Row133673.done (Row133674.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row133675.done (And.intro Row133676.done (And.intro Row133677.done (And.intro Row133678.done (And.intro Row133679.done (And.intro Row133680.done (And.intro Row133681.done (And.intro Row133682.done (And.intro Row133683.done (Row133684.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row133685.done (And.intro Row133686.done (And.intro Row133687.done (And.intro Row133688.done (And.intro Row133689.done (And.intro Row133690.done (And.intro Row133691.done (And.intro Row133692.done (And.intro Row133693.done (Row133694.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row133695.done (And.intro Row133696.done (And.intro Row133697.done (And.intro Row133698.done (And.intro Row133699.done (And.intro Row133700.done (And.intro Row133701.done (And.intro Row133702.done (And.intro Row133703.done (Row133704.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row133705.done (And.intro Row133706.done (And.intro Row133707.done (And.intro Row133708.done (And.intro Row133709.done (And.intro Row133710.done (And.intro Row133711.done (And.intro Row133712.done (And.intro Row133713.done (Row133714.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row133715.done (And.intro Row133716.done (And.intro Row133717.done (And.intro Row133718.done (And.intro Row133719.done (And.intro Row133720.done (And.intro Row133721.done (And.intro Row133722.done (And.intro Row133723.done (Row133724.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row133725.done (And.intro Row133726.done (And.intro Row133727.done (And.intro Row133728.done (And.intro Row133729.done (And.intro Row133730.done (And.intro Row133731.done (And.intro Row133732.done (And.intro Row133733.done (Row133734.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row133735.done (And.intro Row133736.done (And.intro Row133737.done (And.intro Row133738.done (And.intro Row133739.done (And.intro Row133740.done (And.intro Row133741.done (And.intro Row133742.done (And.intro Row133743.done (Row133744.done)))))))))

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
end Elkies28.ScalarShards.G000
