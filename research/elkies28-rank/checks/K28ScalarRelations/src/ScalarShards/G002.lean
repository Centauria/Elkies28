import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28R005
import roots.K28R006
import roots.K28R007
import roots.K28R008

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G002
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem005 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C005.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N000.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))))

private lemma mem006 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C006.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N000.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))

private lemma mem007 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C007.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N000.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))

private lemma mem008 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C008.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N001.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))))))))))))))))))))

namespace Row133845
local instance : Fact (Nat.Prime 9677) := ⟨Elkies28.K28R005.datum173.prime⟩
noncomputable def split : SplitData 9677 where
  t0 := Elkies28.K28R005.datum173.translatedRoot
  t1 := Elkies28.K28R005.datum174.translatedRoot
  t2 := Elkies28.K28R005.datum175.translatedRoot
  exponent := Elkies28.K28R005.datum173.exponent
  root0 := Elkies28.K28R005.datum173.root
  root1 := Elkies28.K28R005.datum174.root
  root2 := Elkies28.K28R005.datum175.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133845)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1188, by decide⟩ ⟨1189, by decide⟩ ⟨1190, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133845) = [(1188, 2), (1189, 2), (1190, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum173 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum174 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum175 ∈ Elkies28.K28C005.rawData := by simp [Elkies28.K28C005.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R005.datum173 (mem005 Elkies28.K28R005.datum173 hm0) ⟨1188, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R005.datum174 (mem005 Elkies28.K28R005.datum174 hm1) ⟨1189, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R005.datum175 (mem005 Elkies28.K28R005.datum175 hm2) ⟨1190, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133845

namespace Row133846
local instance : Fact (Nat.Prime 9859) := ⟨Elkies28.K28R005.datum190.prime⟩
noncomputable def split : SplitData 9859 where
  t0 := Elkies28.K28R005.datum190.translatedRoot
  t1 := Elkies28.K28R005.datum191.translatedRoot
  t2 := Elkies28.K28R005.datum192.translatedRoot
  exponent := Elkies28.K28R005.datum190.exponent
  root0 := Elkies28.K28R005.datum190.root
  root1 := Elkies28.K28R005.datum191.root
  root2 := Elkies28.K28R005.datum192.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133846)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1205, by decide⟩ ⟨1206, by decide⟩ ⟨1207, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133846) = [(1205, 2), (1206, 2), (1207, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum190 ∈ Elkies28.K28C006.rawData := by simp [Elkies28.K28C006.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum191 ∈ Elkies28.K28C006.rawData := by simp [Elkies28.K28C006.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum192 ∈ Elkies28.K28C006.rawData := by simp [Elkies28.K28C006.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R005.datum190 (mem006 Elkies28.K28R005.datum190 hm0) ⟨1205, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R005.datum191 (mem006 Elkies28.K28R005.datum191 hm1) ⟨1206, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R005.datum192 (mem006 Elkies28.K28R005.datum192 hm2) ⟨1207, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133846

namespace Row133847
local instance : Fact (Nat.Prime 9967) := ⟨Elkies28.K28R006.datum002.prime⟩
noncomputable def split : SplitData 9967 where
  t0 := Elkies28.K28R006.datum002.translatedRoot
  t1 := Elkies28.K28R006.datum003.translatedRoot
  t2 := Elkies28.K28R006.datum004.translatedRoot
  exponent := Elkies28.K28R006.datum002.exponent
  root0 := Elkies28.K28R006.datum002.root
  root1 := Elkies28.K28R006.datum003.root
  root2 := Elkies28.K28R006.datum004.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133847)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1217, by decide⟩ ⟨1218, by decide⟩ ⟨1219, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133847) = [(1217, 2), (1218, 2), (1219, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum002 ∈ Elkies28.K28C006.rawData := by simp [Elkies28.K28C006.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum003 ∈ Elkies28.K28C006.rawData := by simp [Elkies28.K28C006.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum004 ∈ Elkies28.K28C006.rawData := by simp [Elkies28.K28C006.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R006.datum002 (mem006 Elkies28.K28R006.datum002 hm0) ⟨1217, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R006.datum003 (mem006 Elkies28.K28R006.datum003 hm1) ⟨1218, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R006.datum004 (mem006 Elkies28.K28R006.datum004 hm2) ⟨1219, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133847

namespace Row133848
local instance : Fact (Nat.Prime 10009) := ⟨Elkies28.K28R006.datum007.prime⟩
noncomputable def split : SplitData 10009 where
  t0 := Elkies28.K28R006.datum007.translatedRoot
  t1 := Elkies28.K28R006.datum008.translatedRoot
  t2 := Elkies28.K28R006.datum009.translatedRoot
  exponent := Elkies28.K28R006.datum007.exponent
  root0 := Elkies28.K28R006.datum007.root
  root1 := Elkies28.K28R006.datum008.root
  root2 := Elkies28.K28R006.datum009.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133848)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1222, by decide⟩ ⟨1223, by decide⟩ ⟨1224, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133848) = [(1222, 2), (1223, 2), (1224, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum007 ∈ Elkies28.K28C006.rawData := by simp [Elkies28.K28C006.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum008 ∈ Elkies28.K28C006.rawData := by simp [Elkies28.K28C006.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum009 ∈ Elkies28.K28C006.rawData := by simp [Elkies28.K28C006.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R006.datum007 (mem006 Elkies28.K28R006.datum007 hm0) ⟨1222, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R006.datum008 (mem006 Elkies28.K28R006.datum008 hm1) ⟨1223, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R006.datum009 (mem006 Elkies28.K28R006.datum009 hm2) ⟨1224, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133848

namespace Row133849
local instance : Fact (Nat.Prime 10139) := ⟨Elkies28.K28R006.datum016.prime⟩
noncomputable def split : SplitData 10139 where
  t0 := Elkies28.K28R006.datum016.translatedRoot
  t1 := Elkies28.K28R006.datum017.translatedRoot
  t2 := Elkies28.K28R006.datum018.translatedRoot
  exponent := Elkies28.K28R006.datum016.exponent
  root0 := Elkies28.K28R006.datum016.root
  root1 := Elkies28.K28R006.datum017.root
  root2 := Elkies28.K28R006.datum018.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133849)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1231, by decide⟩ ⟨1232, by decide⟩ ⟨1233, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133849) = [(1231, 2), (1232, 2), (1233, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum016 ∈ Elkies28.K28C006.rawData := by simp [Elkies28.K28C006.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum017 ∈ Elkies28.K28C006.rawData := by simp [Elkies28.K28C006.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum018 ∈ Elkies28.K28C006.rawData := by simp [Elkies28.K28C006.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R006.datum016 (mem006 Elkies28.K28R006.datum016 hm0) ⟨1231, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R006.datum017 (mem006 Elkies28.K28R006.datum017 hm1) ⟨1232, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R006.datum018 (mem006 Elkies28.K28R006.datum018 hm2) ⟨1233, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133849

namespace Row133850
local instance : Fact (Nat.Prime 10273) := ⟨Elkies28.K28R006.datum029.prime⟩
noncomputable def split : SplitData 10273 where
  t0 := Elkies28.K28R006.datum029.translatedRoot
  t1 := Elkies28.K28R006.datum030.translatedRoot
  t2 := Elkies28.K28R006.datum031.translatedRoot
  exponent := Elkies28.K28R006.datum029.exponent
  root0 := Elkies28.K28R006.datum029.root
  root1 := Elkies28.K28R006.datum030.root
  root2 := Elkies28.K28R006.datum031.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133850)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1244, by decide⟩ ⟨1245, by decide⟩ ⟨1246, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133850) = [(1244, 2), (1245, 2), (1246, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum029 ∈ Elkies28.K28C006.rawData := by simp [Elkies28.K28C006.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum030 ∈ Elkies28.K28C006.rawData := by simp [Elkies28.K28C006.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum031 ∈ Elkies28.K28C006.rawData := by simp [Elkies28.K28C006.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R006.datum029 (mem006 Elkies28.K28R006.datum029 hm0) ⟨1244, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R006.datum030 (mem006 Elkies28.K28R006.datum030 hm1) ⟨1245, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R006.datum031 (mem006 Elkies28.K28R006.datum031 hm2) ⟨1246, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133850

namespace Row133851
local instance : Fact (Nat.Prime 10301) := ⟨Elkies28.K28R006.datum033.prime⟩
noncomputable def split : SplitData 10301 where
  t0 := Elkies28.K28R006.datum033.translatedRoot
  t1 := Elkies28.K28R006.datum034.translatedRoot
  t2 := Elkies28.K28R006.datum035.translatedRoot
  exponent := Elkies28.K28R006.datum033.exponent
  root0 := Elkies28.K28R006.datum033.root
  root1 := Elkies28.K28R006.datum034.root
  root2 := Elkies28.K28R006.datum035.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133851)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1248, by decide⟩ ⟨1249, by decide⟩ ⟨1250, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133851) = [(1248, 2), (1249, 2), (1250, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum033 ∈ Elkies28.K28C006.rawData := by simp [Elkies28.K28C006.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum034 ∈ Elkies28.K28C006.rawData := by simp [Elkies28.K28C006.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum035 ∈ Elkies28.K28C006.rawData := by simp [Elkies28.K28C006.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R006.datum033 (mem006 Elkies28.K28R006.datum033 hm0) ⟨1248, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R006.datum034 (mem006 Elkies28.K28R006.datum034 hm1) ⟨1249, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R006.datum035 (mem006 Elkies28.K28R006.datum035 hm2) ⟨1250, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133851

namespace Row133852
local instance : Fact (Nat.Prime 10313) := ⟨Elkies28.K28R006.datum036.prime⟩
noncomputable def split : SplitData 10313 where
  t0 := Elkies28.K28R006.datum036.translatedRoot
  t1 := Elkies28.K28R006.datum037.translatedRoot
  t2 := Elkies28.K28R006.datum038.translatedRoot
  exponent := Elkies28.K28R006.datum036.exponent
  root0 := Elkies28.K28R006.datum036.root
  root1 := Elkies28.K28R006.datum037.root
  root2 := Elkies28.K28R006.datum038.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133852)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1251, by decide⟩ ⟨1252, by decide⟩ ⟨1253, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133852) = [(1251, 2), (1252, 2), (1253, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum036 ∈ Elkies28.K28C006.rawData := by simp [Elkies28.K28C006.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum037 ∈ Elkies28.K28C006.rawData := by simp [Elkies28.K28C006.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum038 ∈ Elkies28.K28C006.rawData := by simp [Elkies28.K28C006.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R006.datum036 (mem006 Elkies28.K28R006.datum036 hm0) ⟨1251, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R006.datum037 (mem006 Elkies28.K28R006.datum037 hm1) ⟨1252, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R006.datum038 (mem006 Elkies28.K28R006.datum038 hm2) ⟨1253, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133852

namespace Row133853
local instance : Fact (Nat.Prime 10433) := ⟨Elkies28.K28R006.datum047.prime⟩
noncomputable def split : SplitData 10433 where
  t0 := Elkies28.K28R006.datum047.translatedRoot
  t1 := Elkies28.K28R006.datum048.translatedRoot
  t2 := Elkies28.K28R006.datum049.translatedRoot
  exponent := Elkies28.K28R006.datum047.exponent
  root0 := Elkies28.K28R006.datum047.root
  root1 := Elkies28.K28R006.datum048.root
  root2 := Elkies28.K28R006.datum049.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133853)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1262, by decide⟩ ⟨1263, by decide⟩ ⟨1264, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133853) = [(1262, 2), (1263, 2), (1264, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum047 ∈ Elkies28.K28C006.rawData := by simp [Elkies28.K28C006.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum048 ∈ Elkies28.K28C006.rawData := by simp [Elkies28.K28C006.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum049 ∈ Elkies28.K28C006.rawData := by simp [Elkies28.K28C006.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R006.datum047 (mem006 Elkies28.K28R006.datum047 hm0) ⟨1262, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R006.datum048 (mem006 Elkies28.K28R006.datum048 hm1) ⟨1263, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R006.datum049 (mem006 Elkies28.K28R006.datum049 hm2) ⟨1264, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133853

namespace Row133854
local instance : Fact (Nat.Prime 10487) := ⟨Elkies28.K28R006.datum053.prime⟩
noncomputable def split : SplitData 10487 where
  t0 := Elkies28.K28R006.datum053.translatedRoot
  t1 := Elkies28.K28R006.datum054.translatedRoot
  t2 := Elkies28.K28R006.datum055.translatedRoot
  exponent := Elkies28.K28R006.datum053.exponent
  root0 := Elkies28.K28R006.datum053.root
  root1 := Elkies28.K28R006.datum054.root
  root2 := Elkies28.K28R006.datum055.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133854)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1268, by decide⟩ ⟨1269, by decide⟩ ⟨1270, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133854) = [(1268, 2), (1269, 2), (1270, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum053 ∈ Elkies28.K28C006.rawData := by simp [Elkies28.K28C006.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum054 ∈ Elkies28.K28C006.rawData := by simp [Elkies28.K28C006.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum055 ∈ Elkies28.K28C006.rawData := by simp [Elkies28.K28C006.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R006.datum053 (mem006 Elkies28.K28R006.datum053 hm0) ⟨1268, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R006.datum054 (mem006 Elkies28.K28R006.datum054 hm1) ⟨1269, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R006.datum055 (mem006 Elkies28.K28R006.datum055 hm2) ⟨1270, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133854

namespace Row133855
local instance : Fact (Nat.Prime 10501) := ⟨Elkies28.K28R006.datum057.prime⟩
noncomputable def split : SplitData 10501 where
  t0 := Elkies28.K28R006.datum057.translatedRoot
  t1 := Elkies28.K28R006.datum058.translatedRoot
  t2 := Elkies28.K28R006.datum059.translatedRoot
  exponent := Elkies28.K28R006.datum057.exponent
  root0 := Elkies28.K28R006.datum057.root
  root1 := Elkies28.K28R006.datum058.root
  root2 := Elkies28.K28R006.datum059.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133855)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1272, by decide⟩ ⟨1273, by decide⟩ ⟨1274, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133855) = [(1272, 2), (1273, 2), (1274, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum057 ∈ Elkies28.K28C006.rawData := by simp [Elkies28.K28C006.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum058 ∈ Elkies28.K28C006.rawData := by simp [Elkies28.K28C006.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum059 ∈ Elkies28.K28C006.rawData := by simp [Elkies28.K28C006.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R006.datum057 (mem006 Elkies28.K28R006.datum057 hm0) ⟨1272, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R006.datum058 (mem006 Elkies28.K28R006.datum058 hm1) ⟨1273, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R006.datum059 (mem006 Elkies28.K28R006.datum059 hm2) ⟨1274, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133855

namespace Row133856
local instance : Fact (Nat.Prime 10607) := ⟨Elkies28.K28R006.datum063.prime⟩
noncomputable def split : SplitData 10607 where
  t0 := Elkies28.K28R006.datum063.translatedRoot
  t1 := Elkies28.K28R006.datum064.translatedRoot
  t2 := Elkies28.K28R006.datum065.translatedRoot
  exponent := Elkies28.K28R006.datum063.exponent
  root0 := Elkies28.K28R006.datum063.root
  root1 := Elkies28.K28R006.datum064.root
  root2 := Elkies28.K28R006.datum065.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133856)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1278, by decide⟩ ⟨1279, by decide⟩ ⟨1280, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133856) = [(1278, 2), (1279, 2), (1280, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum063 ∈ Elkies28.K28C006.rawData := by simp [Elkies28.K28C006.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum064 ∈ Elkies28.K28C006.rawData := by simp [Elkies28.K28C006.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum065 ∈ Elkies28.K28C006.rawData := by simp [Elkies28.K28C006.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R006.datum063 (mem006 Elkies28.K28R006.datum063 hm0) ⟨1278, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R006.datum064 (mem006 Elkies28.K28R006.datum064 hm1) ⟨1279, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R006.datum065 (mem006 Elkies28.K28R006.datum065 hm2) ⟨1280, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133856

namespace Row133857
local instance : Fact (Nat.Prime 10657) := ⟨Elkies28.K28R006.datum069.prime⟩
noncomputable def split : SplitData 10657 where
  t0 := Elkies28.K28R006.datum069.translatedRoot
  t1 := Elkies28.K28R006.datum070.translatedRoot
  t2 := Elkies28.K28R006.datum071.translatedRoot
  exponent := Elkies28.K28R006.datum069.exponent
  root0 := Elkies28.K28R006.datum069.root
  root1 := Elkies28.K28R006.datum070.root
  root2 := Elkies28.K28R006.datum071.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133857)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1284, by decide⟩ ⟨1285, by decide⟩ ⟨1286, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133857) = [(1284, 2), (1285, 2), (1286, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum069 ∈ Elkies28.K28C006.rawData := by simp [Elkies28.K28C006.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum070 ∈ Elkies28.K28C006.rawData := by simp [Elkies28.K28C006.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum071 ∈ Elkies28.K28C006.rawData := by simp [Elkies28.K28C006.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R006.datum069 (mem006 Elkies28.K28R006.datum069 hm0) ⟨1284, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R006.datum070 (mem006 Elkies28.K28R006.datum070 hm1) ⟨1285, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R006.datum071 (mem006 Elkies28.K28R006.datum071 hm2) ⟨1286, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133857

namespace Row133858
local instance : Fact (Nat.Prime 10663) := ⟨Elkies28.K28R006.datum072.prime⟩
noncomputable def split : SplitData 10663 where
  t0 := Elkies28.K28R006.datum072.translatedRoot
  t1 := Elkies28.K28R006.datum073.translatedRoot
  t2 := Elkies28.K28R006.datum074.translatedRoot
  exponent := Elkies28.K28R006.datum072.exponent
  root0 := Elkies28.K28R006.datum072.root
  root1 := Elkies28.K28R006.datum073.root
  root2 := Elkies28.K28R006.datum074.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133858)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1287, by decide⟩ ⟨1288, by decide⟩ ⟨1289, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133858) = [(1287, 2), (1288, 2), (1289, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum072 ∈ Elkies28.K28C006.rawData := by simp [Elkies28.K28C006.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum073 ∈ Elkies28.K28C006.rawData := by simp [Elkies28.K28C006.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum074 ∈ Elkies28.K28C006.rawData := by simp [Elkies28.K28C006.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R006.datum072 (mem006 Elkies28.K28R006.datum072 hm0) ⟨1287, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R006.datum073 (mem006 Elkies28.K28R006.datum073 hm1) ⟨1288, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R006.datum074 (mem006 Elkies28.K28R006.datum074 hm2) ⟨1289, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133858

namespace Row133859
local instance : Fact (Nat.Prime 10729) := ⟨Elkies28.K28R006.datum081.prime⟩
noncomputable def split : SplitData 10729 where
  t0 := Elkies28.K28R006.datum081.translatedRoot
  t1 := Elkies28.K28R006.datum082.translatedRoot
  t2 := Elkies28.K28R006.datum083.translatedRoot
  exponent := Elkies28.K28R006.datum081.exponent
  root0 := Elkies28.K28R006.datum081.root
  root1 := Elkies28.K28R006.datum082.root
  root2 := Elkies28.K28R006.datum083.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133859)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1296, by decide⟩ ⟨1297, by decide⟩ ⟨1298, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133859) = [(1296, 2), (1297, 2), (1298, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum081 ∈ Elkies28.K28C006.rawData := by simp [Elkies28.K28C006.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum082 ∈ Elkies28.K28C006.rawData := by simp [Elkies28.K28C006.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum083 ∈ Elkies28.K28C006.rawData := by simp [Elkies28.K28C006.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R006.datum081 (mem006 Elkies28.K28R006.datum081 hm0) ⟨1296, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R006.datum082 (mem006 Elkies28.K28R006.datum082 hm1) ⟨1297, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R006.datum083 (mem006 Elkies28.K28R006.datum083 hm2) ⟨1298, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133859

namespace Row133860
local instance : Fact (Nat.Prime 11059) := ⟨Elkies28.K28R006.datum103.prime⟩
noncomputable def split : SplitData 11059 where
  t0 := Elkies28.K28R006.datum103.translatedRoot
  t1 := Elkies28.K28R006.datum104.translatedRoot
  t2 := Elkies28.K28R006.datum105.translatedRoot
  exponent := Elkies28.K28R006.datum103.exponent
  root0 := Elkies28.K28R006.datum103.root
  root1 := Elkies28.K28R006.datum104.root
  root2 := Elkies28.K28R006.datum105.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133860)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1318, by decide⟩ ⟨1319, by decide⟩ ⟨1320, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133860) = [(1318, 2), (1319, 2), (1320, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum103 ∈ Elkies28.K28C006.rawData := by simp [Elkies28.K28C006.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum104 ∈ Elkies28.K28C006.rawData := by simp [Elkies28.K28C006.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum105 ∈ Elkies28.K28C006.rawData := by simp [Elkies28.K28C006.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R006.datum103 (mem006 Elkies28.K28R006.datum103 hm0) ⟨1318, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R006.datum104 (mem006 Elkies28.K28R006.datum104 hm1) ⟨1319, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R006.datum105 (mem006 Elkies28.K28R006.datum105 hm2) ⟨1320, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133860

namespace Row133861
local instance : Fact (Nat.Prime 11171) := ⟨Elkies28.K28R006.datum113.prime⟩
noncomputable def split : SplitData 11171 where
  t0 := Elkies28.K28R006.datum113.translatedRoot
  t1 := Elkies28.K28R006.datum114.translatedRoot
  t2 := Elkies28.K28R006.datum115.translatedRoot
  exponent := Elkies28.K28R006.datum113.exponent
  root0 := Elkies28.K28R006.datum113.root
  root1 := Elkies28.K28R006.datum114.root
  root2 := Elkies28.K28R006.datum115.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133861)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1328, by decide⟩ ⟨1329, by decide⟩ ⟨1330, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133861) = [(1328, 2), (1329, 2), (1330, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum113 ∈ Elkies28.K28C006.rawData := by simp [Elkies28.K28C006.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum114 ∈ Elkies28.K28C006.rawData := by simp [Elkies28.K28C006.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum115 ∈ Elkies28.K28C006.rawData := by simp [Elkies28.K28C006.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R006.datum113 (mem006 Elkies28.K28R006.datum113 hm0) ⟨1328, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R006.datum114 (mem006 Elkies28.K28R006.datum114 hm1) ⟨1329, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R006.datum115 (mem006 Elkies28.K28R006.datum115 hm2) ⟨1330, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133861

namespace Row133862
local instance : Fact (Nat.Prime 11287) := ⟨Elkies28.K28R006.datum122.prime⟩
noncomputable def split : SplitData 11287 where
  t0 := Elkies28.K28R006.datum122.translatedRoot
  t1 := Elkies28.K28R006.datum123.translatedRoot
  t2 := Elkies28.K28R006.datum124.translatedRoot
  exponent := Elkies28.K28R006.datum122.exponent
  root0 := Elkies28.K28R006.datum122.root
  root1 := Elkies28.K28R006.datum123.root
  root2 := Elkies28.K28R006.datum124.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133862)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1337, by decide⟩ ⟨1338, by decide⟩ ⟨1339, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133862) = [(1337, 2), (1338, 2), (1339, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum122 ∈ Elkies28.K28C006.rawData := by simp [Elkies28.K28C006.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum123 ∈ Elkies28.K28C006.rawData := by simp [Elkies28.K28C006.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum124 ∈ Elkies28.K28C006.rawData := by simp [Elkies28.K28C006.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R006.datum122 (mem006 Elkies28.K28R006.datum122 hm0) ⟨1337, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R006.datum123 (mem006 Elkies28.K28R006.datum123 hm1) ⟨1338, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R006.datum124 (mem006 Elkies28.K28R006.datum124 hm2) ⟨1339, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133862

namespace Row133863
local instance : Fact (Nat.Prime 11467) := ⟨Elkies28.K28R006.datum135.prime⟩
noncomputable def split : SplitData 11467 where
  t0 := Elkies28.K28R006.datum135.translatedRoot
  t1 := Elkies28.K28R006.datum136.translatedRoot
  t2 := Elkies28.K28R006.datum137.translatedRoot
  exponent := Elkies28.K28R006.datum135.exponent
  root0 := Elkies28.K28R006.datum135.root
  root1 := Elkies28.K28R006.datum136.root
  root2 := Elkies28.K28R006.datum137.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133863)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1350, by decide⟩ ⟨1351, by decide⟩ ⟨1352, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133863) = [(1350, 2), (1351, 2), (1352, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum135 ∈ Elkies28.K28C006.rawData := by simp [Elkies28.K28C006.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum136 ∈ Elkies28.K28C006.rawData := by simp [Elkies28.K28C006.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum137 ∈ Elkies28.K28C006.rawData := by simp [Elkies28.K28C006.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R006.datum135 (mem006 Elkies28.K28R006.datum135 hm0) ⟨1350, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R006.datum136 (mem006 Elkies28.K28R006.datum136 hm1) ⟨1351, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R006.datum137 (mem006 Elkies28.K28R006.datum137 hm2) ⟨1352, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133863

namespace Row133864
local instance : Fact (Nat.Prime 11519) := ⟨Elkies28.K28R006.datum142.prime⟩
noncomputable def split : SplitData 11519 where
  t0 := Elkies28.K28R006.datum142.translatedRoot
  t1 := Elkies28.K28R006.datum143.translatedRoot
  t2 := Elkies28.K28R006.datum144.translatedRoot
  exponent := Elkies28.K28R006.datum142.exponent
  root0 := Elkies28.K28R006.datum142.root
  root1 := Elkies28.K28R006.datum143.root
  root2 := Elkies28.K28R006.datum144.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133864)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1357, by decide⟩ ⟨1358, by decide⟩ ⟨1359, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133864) = [(1357, 2), (1358, 2), (1359, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum142 ∈ Elkies28.K28C006.rawData := by simp [Elkies28.K28C006.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum143 ∈ Elkies28.K28C006.rawData := by simp [Elkies28.K28C006.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum144 ∈ Elkies28.K28C006.rawData := by simp [Elkies28.K28C006.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R006.datum142 (mem006 Elkies28.K28R006.datum142 hm0) ⟨1357, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R006.datum143 (mem006 Elkies28.K28R006.datum143 hm1) ⟨1358, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R006.datum144 (mem006 Elkies28.K28R006.datum144 hm2) ⟨1359, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133864

namespace Row133865
local instance : Fact (Nat.Prime 11551) := ⟨Elkies28.K28R006.datum146.prime⟩
noncomputable def split : SplitData 11551 where
  t0 := Elkies28.K28R006.datum146.translatedRoot
  t1 := Elkies28.K28R006.datum147.translatedRoot
  t2 := Elkies28.K28R006.datum148.translatedRoot
  exponent := Elkies28.K28R006.datum146.exponent
  root0 := Elkies28.K28R006.datum146.root
  root1 := Elkies28.K28R006.datum147.root
  root2 := Elkies28.K28R006.datum148.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133865)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1361, by decide⟩ ⟨1362, by decide⟩ ⟨1363, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133865) = [(1361, 2), (1362, 2), (1363, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum146 ∈ Elkies28.K28C006.rawData := by simp [Elkies28.K28C006.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum147 ∈ Elkies28.K28C006.rawData := by simp [Elkies28.K28C006.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum148 ∈ Elkies28.K28C006.rawData := by simp [Elkies28.K28C006.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R006.datum146 (mem006 Elkies28.K28R006.datum146 hm0) ⟨1361, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R006.datum147 (mem006 Elkies28.K28R006.datum147 hm1) ⟨1362, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R006.datum148 (mem006 Elkies28.K28R006.datum148 hm2) ⟨1363, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133865

namespace Row133866
local instance : Fact (Nat.Prime 11579) := ⟨Elkies28.K28R006.datum149.prime⟩
noncomputable def split : SplitData 11579 where
  t0 := Elkies28.K28R006.datum149.translatedRoot
  t1 := Elkies28.K28R006.datum150.translatedRoot
  t2 := Elkies28.K28R006.datum151.translatedRoot
  exponent := Elkies28.K28R006.datum149.exponent
  root0 := Elkies28.K28R006.datum149.root
  root1 := Elkies28.K28R006.datum150.root
  root2 := Elkies28.K28R006.datum151.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133866)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1364, by decide⟩ ⟨1365, by decide⟩ ⟨1366, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133866) = [(1364, 2), (1365, 2), (1366, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum149 ∈ Elkies28.K28C006.rawData := by simp [Elkies28.K28C006.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum150 ∈ Elkies28.K28C006.rawData := by simp [Elkies28.K28C006.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum151 ∈ Elkies28.K28C006.rawData := by simp [Elkies28.K28C006.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R006.datum149 (mem006 Elkies28.K28R006.datum149 hm0) ⟨1364, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R006.datum150 (mem006 Elkies28.K28R006.datum150 hm1) ⟨1365, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R006.datum151 (mem006 Elkies28.K28R006.datum151 hm2) ⟨1366, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133866

namespace Row133867
local instance : Fact (Nat.Prime 11587) := ⟨Elkies28.K28R006.datum152.prime⟩
noncomputable def split : SplitData 11587 where
  t0 := Elkies28.K28R006.datum152.translatedRoot
  t1 := Elkies28.K28R006.datum153.translatedRoot
  t2 := Elkies28.K28R006.datum154.translatedRoot
  exponent := Elkies28.K28R006.datum152.exponent
  root0 := Elkies28.K28R006.datum152.root
  root1 := Elkies28.K28R006.datum153.root
  root2 := Elkies28.K28R006.datum154.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133867)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1367, by decide⟩ ⟨1368, by decide⟩ ⟨1369, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133867) = [(1367, 2), (1368, 2), (1369, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum152 ∈ Elkies28.K28C006.rawData := by simp [Elkies28.K28C006.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum153 ∈ Elkies28.K28C006.rawData := by simp [Elkies28.K28C006.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum154 ∈ Elkies28.K28C006.rawData := by simp [Elkies28.K28C006.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R006.datum152 (mem006 Elkies28.K28R006.datum152 hm0) ⟨1367, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R006.datum153 (mem006 Elkies28.K28R006.datum153 hm1) ⟨1368, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R006.datum154 (mem006 Elkies28.K28R006.datum154 hm2) ⟨1369, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133867

namespace Row133868
local instance : Fact (Nat.Prime 11621) := ⟨Elkies28.K28R006.datum158.prime⟩
noncomputable def split : SplitData 11621 where
  t0 := Elkies28.K28R006.datum158.translatedRoot
  t1 := Elkies28.K28R006.datum159.translatedRoot
  t2 := Elkies28.K28R006.datum160.translatedRoot
  exponent := Elkies28.K28R006.datum158.exponent
  root0 := Elkies28.K28R006.datum158.root
  root1 := Elkies28.K28R006.datum159.root
  root2 := Elkies28.K28R006.datum160.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133868)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1373, by decide⟩ ⟨1374, by decide⟩ ⟨1375, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133868) = [(1373, 2), (1374, 2), (1375, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum158 ∈ Elkies28.K28C006.rawData := by simp [Elkies28.K28C006.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum159 ∈ Elkies28.K28C006.rawData := by simp [Elkies28.K28C006.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum160 ∈ Elkies28.K28C006.rawData := by simp [Elkies28.K28C006.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R006.datum158 (mem006 Elkies28.K28R006.datum158 hm0) ⟨1373, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R006.datum159 (mem006 Elkies28.K28R006.datum159 hm1) ⟨1374, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R006.datum160 (mem006 Elkies28.K28R006.datum160 hm2) ⟨1375, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133868

namespace Row133869
local instance : Fact (Nat.Prime 11633) := ⟨Elkies28.K28R006.datum161.prime⟩
noncomputable def split : SplitData 11633 where
  t0 := Elkies28.K28R006.datum161.translatedRoot
  t1 := Elkies28.K28R006.datum162.translatedRoot
  t2 := Elkies28.K28R006.datum163.translatedRoot
  exponent := Elkies28.K28R006.datum161.exponent
  root0 := Elkies28.K28R006.datum161.root
  root1 := Elkies28.K28R006.datum162.root
  root2 := Elkies28.K28R006.datum163.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133869)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1376, by decide⟩ ⟨1377, by decide⟩ ⟨1378, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133869) = [(1376, 2), (1377, 2), (1378, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum161 ∈ Elkies28.K28C006.rawData := by simp [Elkies28.K28C006.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum162 ∈ Elkies28.K28C006.rawData := by simp [Elkies28.K28C006.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum163 ∈ Elkies28.K28C006.rawData := by simp [Elkies28.K28C006.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R006.datum161 (mem006 Elkies28.K28R006.datum161 hm0) ⟨1376, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R006.datum162 (mem006 Elkies28.K28R006.datum162 hm1) ⟨1377, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R006.datum163 (mem006 Elkies28.K28R006.datum163 hm2) ⟨1378, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133869

namespace Row133870
local instance : Fact (Nat.Prime 11657) := ⟨Elkies28.K28R006.datum164.prime⟩
noncomputable def split : SplitData 11657 where
  t0 := Elkies28.K28R006.datum164.translatedRoot
  t1 := Elkies28.K28R006.datum165.translatedRoot
  t2 := Elkies28.K28R006.datum166.translatedRoot
  exponent := Elkies28.K28R006.datum164.exponent
  root0 := Elkies28.K28R006.datum164.root
  root1 := Elkies28.K28R006.datum165.root
  root2 := Elkies28.K28R006.datum166.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133870)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1379, by decide⟩ ⟨1380, by decide⟩ ⟨1381, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133870) = [(1379, 2), (1380, 2), (1381, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum164 ∈ Elkies28.K28C006.rawData := by simp [Elkies28.K28C006.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum165 ∈ Elkies28.K28C006.rawData := by simp [Elkies28.K28C006.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum166 ∈ Elkies28.K28C006.rawData := by simp [Elkies28.K28C006.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R006.datum164 (mem006 Elkies28.K28R006.datum164 hm0) ⟨1379, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R006.datum165 (mem006 Elkies28.K28R006.datum165 hm1) ⟨1380, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R006.datum166 (mem006 Elkies28.K28R006.datum166 hm2) ⟨1381, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133870

namespace Row133871
local instance : Fact (Nat.Prime 11689) := ⟨Elkies28.K28R006.datum168.prime⟩
noncomputable def split : SplitData 11689 where
  t0 := Elkies28.K28R006.datum168.translatedRoot
  t1 := Elkies28.K28R006.datum169.translatedRoot
  t2 := Elkies28.K28R006.datum170.translatedRoot
  exponent := Elkies28.K28R006.datum168.exponent
  root0 := Elkies28.K28R006.datum168.root
  root1 := Elkies28.K28R006.datum169.root
  root2 := Elkies28.K28R006.datum170.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133871)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1383, by decide⟩ ⟨1384, by decide⟩ ⟨1385, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133871) = [(1383, 2), (1384, 2), (1385, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum168 ∈ Elkies28.K28C006.rawData := by simp [Elkies28.K28C006.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum169 ∈ Elkies28.K28C006.rawData := by simp [Elkies28.K28C006.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum170 ∈ Elkies28.K28C006.rawData := by simp [Elkies28.K28C006.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R006.datum168 (mem006 Elkies28.K28R006.datum168 hm0) ⟨1383, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R006.datum169 (mem006 Elkies28.K28R006.datum169 hm1) ⟨1384, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R006.datum170 (mem006 Elkies28.K28R006.datum170 hm2) ⟨1385, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133871

namespace Row133872
local instance : Fact (Nat.Prime 11743) := ⟨Elkies28.K28R006.datum173.prime⟩
noncomputable def split : SplitData 11743 where
  t0 := Elkies28.K28R006.datum173.translatedRoot
  t1 := Elkies28.K28R006.datum174.translatedRoot
  t2 := Elkies28.K28R006.datum175.translatedRoot
  exponent := Elkies28.K28R006.datum173.exponent
  root0 := Elkies28.K28R006.datum173.root
  root1 := Elkies28.K28R006.datum174.root
  root2 := Elkies28.K28R006.datum175.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133872)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1388, by decide⟩ ⟨1389, by decide⟩ ⟨1390, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133872) = [(1388, 2), (1389, 2), (1390, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum173 ∈ Elkies28.K28C006.rawData := by simp [Elkies28.K28C006.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum174 ∈ Elkies28.K28C006.rawData := by simp [Elkies28.K28C006.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum175 ∈ Elkies28.K28C006.rawData := by simp [Elkies28.K28C006.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R006.datum173 (mem006 Elkies28.K28R006.datum173 hm0) ⟨1388, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R006.datum174 (mem006 Elkies28.K28R006.datum174 hm1) ⟨1389, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R006.datum175 (mem006 Elkies28.K28R006.datum175 hm2) ⟨1390, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133872

namespace Row133873
local instance : Fact (Nat.Prime 11777) := ⟨Elkies28.K28R006.datum176.prime⟩
noncomputable def split : SplitData 11777 where
  t0 := Elkies28.K28R006.datum176.translatedRoot
  t1 := Elkies28.K28R006.datum177.translatedRoot
  t2 := Elkies28.K28R006.datum178.translatedRoot
  exponent := Elkies28.K28R006.datum176.exponent
  root0 := Elkies28.K28R006.datum176.root
  root1 := Elkies28.K28R006.datum177.root
  root2 := Elkies28.K28R006.datum178.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133873)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1391, by decide⟩ ⟨1392, by decide⟩ ⟨1393, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133873) = [(1391, 2), (1392, 2), (1393, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum176 ∈ Elkies28.K28C006.rawData := by simp [Elkies28.K28C006.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum177 ∈ Elkies28.K28C006.rawData := by simp [Elkies28.K28C006.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum178 ∈ Elkies28.K28C006.rawData := by simp [Elkies28.K28C006.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R006.datum176 (mem006 Elkies28.K28R006.datum176 hm0) ⟨1391, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R006.datum177 (mem006 Elkies28.K28R006.datum177 hm1) ⟨1392, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R006.datum178 (mem006 Elkies28.K28R006.datum178 hm2) ⟨1393, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133873

namespace Row133874
local instance : Fact (Nat.Prime 11863) := ⟨Elkies28.K28R006.datum187.prime⟩
noncomputable def split : SplitData 11863 where
  t0 := Elkies28.K28R006.datum187.translatedRoot
  t1 := Elkies28.K28R006.datum188.translatedRoot
  t2 := Elkies28.K28R006.datum189.translatedRoot
  exponent := Elkies28.K28R006.datum187.exponent
  root0 := Elkies28.K28R006.datum187.root
  root1 := Elkies28.K28R006.datum188.root
  root2 := Elkies28.K28R006.datum189.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133874)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1402, by decide⟩ ⟨1403, by decide⟩ ⟨1404, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133874) = [(1402, 2), (1403, 2), (1404, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum187 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum188 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum189 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R006.datum187 (mem007 Elkies28.K28R006.datum187 hm0) ⟨1402, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R006.datum188 (mem007 Elkies28.K28R006.datum188 hm1) ⟨1403, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R006.datum189 (mem007 Elkies28.K28R006.datum189 hm2) ⟨1404, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133874

namespace Row133875
local instance : Fact (Nat.Prime 11887) := ⟨Elkies28.K28R006.datum191.prime⟩
noncomputable def split : SplitData 11887 where
  t0 := Elkies28.K28R006.datum191.translatedRoot
  t1 := Elkies28.K28R006.datum192.translatedRoot
  t2 := Elkies28.K28R006.datum193.translatedRoot
  exponent := Elkies28.K28R006.datum191.exponent
  root0 := Elkies28.K28R006.datum191.root
  root1 := Elkies28.K28R006.datum192.root
  root2 := Elkies28.K28R006.datum193.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133875)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1406, by decide⟩ ⟨1407, by decide⟩ ⟨1408, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133875) = [(1406, 2), (1407, 2), (1408, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum191 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum192 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum193 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R006.datum191 (mem007 Elkies28.K28R006.datum191 hm0) ⟨1406, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R006.datum192 (mem007 Elkies28.K28R006.datum192 hm1) ⟨1407, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R006.datum193 (mem007 Elkies28.K28R006.datum193 hm2) ⟨1408, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133875

namespace Row133876
local instance : Fact (Nat.Prime 11939) := ⟨Elkies28.K28R006.datum198.prime⟩
noncomputable def split : SplitData 11939 where
  t0 := Elkies28.K28R006.datum198.translatedRoot
  t1 := Elkies28.K28R006.datum199.translatedRoot
  t2 := Elkies28.K28R007.datum000.translatedRoot
  exponent := Elkies28.K28R006.datum198.exponent
  root0 := Elkies28.K28R006.datum198.root
  root1 := Elkies28.K28R006.datum199.root
  root2 := Elkies28.K28R007.datum000.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133876)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1413, by decide⟩ ⟨1414, by decide⟩ ⟨1415, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133876) = [(1413, 2), (1414, 2), (1415, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum198 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum199 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum000 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R006.datum198 (mem007 Elkies28.K28R006.datum198 hm0) ⟨1413, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R006.datum199 (mem007 Elkies28.K28R006.datum199 hm1) ⟨1414, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R007.datum000 (mem007 Elkies28.K28R007.datum000 hm2) ⟨1415, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133876

namespace Row133877
local instance : Fact (Nat.Prime 11987) := ⟨Elkies28.K28R007.datum004.prime⟩
noncomputable def split : SplitData 11987 where
  t0 := Elkies28.K28R007.datum004.translatedRoot
  t1 := Elkies28.K28R007.datum005.translatedRoot
  t2 := Elkies28.K28R007.datum006.translatedRoot
  exponent := Elkies28.K28R007.datum004.exponent
  root0 := Elkies28.K28R007.datum004.root
  root1 := Elkies28.K28R007.datum005.root
  root2 := Elkies28.K28R007.datum006.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133877)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1419, by decide⟩ ⟨1420, by decide⟩ ⟨1421, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133877) = [(1419, 2), (1420, 2), (1421, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum004 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum005 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum006 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R007.datum004 (mem007 Elkies28.K28R007.datum004 hm0) ⟨1419, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R007.datum005 (mem007 Elkies28.K28R007.datum005 hm1) ⟨1420, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R007.datum006 (mem007 Elkies28.K28R007.datum006 hm2) ⟨1421, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133877

namespace Row133878
local instance : Fact (Nat.Prime 12007) := ⟨Elkies28.K28R007.datum007.prime⟩
noncomputable def split : SplitData 12007 where
  t0 := Elkies28.K28R007.datum007.translatedRoot
  t1 := Elkies28.K28R007.datum008.translatedRoot
  t2 := Elkies28.K28R007.datum009.translatedRoot
  exponent := Elkies28.K28R007.datum007.exponent
  root0 := Elkies28.K28R007.datum007.root
  root1 := Elkies28.K28R007.datum008.root
  root2 := Elkies28.K28R007.datum009.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133878)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1422, by decide⟩ ⟨1423, by decide⟩ ⟨1424, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133878) = [(1422, 2), (1423, 2), (1424, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum007 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum008 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum009 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R007.datum007 (mem007 Elkies28.K28R007.datum007 hm0) ⟨1422, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R007.datum008 (mem007 Elkies28.K28R007.datum008 hm1) ⟨1423, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R007.datum009 (mem007 Elkies28.K28R007.datum009 hm2) ⟨1424, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133878

namespace Row133879
local instance : Fact (Nat.Prime 12043) := ⟨Elkies28.K28R007.datum010.prime⟩
noncomputable def split : SplitData 12043 where
  t0 := Elkies28.K28R007.datum010.translatedRoot
  t1 := Elkies28.K28R007.datum011.translatedRoot
  t2 := Elkies28.K28R007.datum012.translatedRoot
  exponent := Elkies28.K28R007.datum010.exponent
  root0 := Elkies28.K28R007.datum010.root
  root1 := Elkies28.K28R007.datum011.root
  root2 := Elkies28.K28R007.datum012.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133879)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1425, by decide⟩ ⟨1426, by decide⟩ ⟨1427, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133879) = [(1425, 2), (1426, 2), (1427, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum010 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum011 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum012 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R007.datum010 (mem007 Elkies28.K28R007.datum010 hm0) ⟨1425, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R007.datum011 (mem007 Elkies28.K28R007.datum011 hm1) ⟨1426, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R007.datum012 (mem007 Elkies28.K28R007.datum012 hm2) ⟨1427, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133879

namespace Row133880
local instance : Fact (Nat.Prime 12101) := ⟨Elkies28.K28R007.datum015.prime⟩
noncomputable def split : SplitData 12101 where
  t0 := Elkies28.K28R007.datum015.translatedRoot
  t1 := Elkies28.K28R007.datum016.translatedRoot
  t2 := Elkies28.K28R007.datum017.translatedRoot
  exponent := Elkies28.K28R007.datum015.exponent
  root0 := Elkies28.K28R007.datum015.root
  root1 := Elkies28.K28R007.datum016.root
  root2 := Elkies28.K28R007.datum017.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133880)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1430, by decide⟩ ⟨1431, by decide⟩ ⟨1432, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133880) = [(1430, 2), (1431, 2), (1432, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum015 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum016 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum017 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R007.datum015 (mem007 Elkies28.K28R007.datum015 hm0) ⟨1430, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R007.datum016 (mem007 Elkies28.K28R007.datum016 hm1) ⟨1431, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R007.datum017 (mem007 Elkies28.K28R007.datum017 hm2) ⟨1432, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133880

namespace Row133881
local instance : Fact (Nat.Prime 12157) := ⟨Elkies28.K28R007.datum023.prime⟩
noncomputable def split : SplitData 12157 where
  t0 := Elkies28.K28R007.datum023.translatedRoot
  t1 := Elkies28.K28R007.datum024.translatedRoot
  t2 := Elkies28.K28R007.datum025.translatedRoot
  exponent := Elkies28.K28R007.datum023.exponent
  root0 := Elkies28.K28R007.datum023.root
  root1 := Elkies28.K28R007.datum024.root
  root2 := Elkies28.K28R007.datum025.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133881)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1438, by decide⟩ ⟨1439, by decide⟩ ⟨1440, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133881) = [(1438, 2), (1439, 2), (1440, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum023 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum024 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum025 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R007.datum023 (mem007 Elkies28.K28R007.datum023 hm0) ⟨1438, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R007.datum024 (mem007 Elkies28.K28R007.datum024 hm1) ⟨1439, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R007.datum025 (mem007 Elkies28.K28R007.datum025 hm2) ⟨1440, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133881

namespace Row133882
local instance : Fact (Nat.Prime 12163) := ⟨Elkies28.K28R007.datum027.prime⟩
noncomputable def split : SplitData 12163 where
  t0 := Elkies28.K28R007.datum027.translatedRoot
  t1 := Elkies28.K28R007.datum028.translatedRoot
  t2 := Elkies28.K28R007.datum029.translatedRoot
  exponent := Elkies28.K28R007.datum027.exponent
  root0 := Elkies28.K28R007.datum027.root
  root1 := Elkies28.K28R007.datum028.root
  root2 := Elkies28.K28R007.datum029.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133882)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1442, by decide⟩ ⟨1443, by decide⟩ ⟨1444, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133882) = [(1442, 2), (1443, 2), (1444, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum027 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum028 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum029 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R007.datum027 (mem007 Elkies28.K28R007.datum027 hm0) ⟨1442, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R007.datum028 (mem007 Elkies28.K28R007.datum028 hm1) ⟨1443, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R007.datum029 (mem007 Elkies28.K28R007.datum029 hm2) ⟨1444, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133882

namespace Row133883
local instance : Fact (Nat.Prime 12263) := ⟨Elkies28.K28R007.datum033.prime⟩
noncomputable def split : SplitData 12263 where
  t0 := Elkies28.K28R007.datum033.translatedRoot
  t1 := Elkies28.K28R007.datum034.translatedRoot
  t2 := Elkies28.K28R007.datum035.translatedRoot
  exponent := Elkies28.K28R007.datum033.exponent
  root0 := Elkies28.K28R007.datum033.root
  root1 := Elkies28.K28R007.datum034.root
  root2 := Elkies28.K28R007.datum035.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133883)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1448, by decide⟩ ⟨1449, by decide⟩ ⟨1450, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133883) = [(1448, 2), (1449, 2), (1450, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum033 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum034 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum035 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R007.datum033 (mem007 Elkies28.K28R007.datum033 hm0) ⟨1448, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R007.datum034 (mem007 Elkies28.K28R007.datum034 hm1) ⟨1449, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R007.datum035 (mem007 Elkies28.K28R007.datum035 hm2) ⟨1450, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133883

namespace Row133884
local instance : Fact (Nat.Prime 12421) := ⟨Elkies28.K28R007.datum042.prime⟩
noncomputable def split : SplitData 12421 where
  t0 := Elkies28.K28R007.datum042.translatedRoot
  t1 := Elkies28.K28R007.datum043.translatedRoot
  t2 := Elkies28.K28R007.datum044.translatedRoot
  exponent := Elkies28.K28R007.datum042.exponent
  root0 := Elkies28.K28R007.datum042.root
  root1 := Elkies28.K28R007.datum043.root
  root2 := Elkies28.K28R007.datum044.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133884)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1457, by decide⟩ ⟨1458, by decide⟩ ⟨1459, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133884) = [(1457, 2), (1458, 2), (1459, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum042 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum043 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum044 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R007.datum042 (mem007 Elkies28.K28R007.datum042 hm0) ⟨1457, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R007.datum043 (mem007 Elkies28.K28R007.datum043 hm1) ⟨1458, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R007.datum044 (mem007 Elkies28.K28R007.datum044 hm2) ⟨1459, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133884

namespace Row133885
local instance : Fact (Nat.Prime 12437) := ⟨Elkies28.K28R007.datum046.prime⟩
noncomputable def split : SplitData 12437 where
  t0 := Elkies28.K28R007.datum046.translatedRoot
  t1 := Elkies28.K28R007.datum047.translatedRoot
  t2 := Elkies28.K28R007.datum048.translatedRoot
  exponent := Elkies28.K28R007.datum046.exponent
  root0 := Elkies28.K28R007.datum046.root
  root1 := Elkies28.K28R007.datum047.root
  root2 := Elkies28.K28R007.datum048.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133885)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1461, by decide⟩ ⟨1462, by decide⟩ ⟨1463, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133885) = [(1461, 2), (1462, 2), (1463, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum046 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum047 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum048 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R007.datum046 (mem007 Elkies28.K28R007.datum046 hm0) ⟨1461, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R007.datum047 (mem007 Elkies28.K28R007.datum047 hm1) ⟨1462, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R007.datum048 (mem007 Elkies28.K28R007.datum048 hm2) ⟨1463, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133885

namespace Row133886
local instance : Fact (Nat.Prime 12497) := ⟨Elkies28.K28R007.datum053.prime⟩
noncomputable def split : SplitData 12497 where
  t0 := Elkies28.K28R007.datum053.translatedRoot
  t1 := Elkies28.K28R007.datum054.translatedRoot
  t2 := Elkies28.K28R007.datum055.translatedRoot
  exponent := Elkies28.K28R007.datum053.exponent
  root0 := Elkies28.K28R007.datum053.root
  root1 := Elkies28.K28R007.datum054.root
  root2 := Elkies28.K28R007.datum055.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133886)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1468, by decide⟩ ⟨1469, by decide⟩ ⟨1470, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133886) = [(1468, 2), (1469, 2), (1470, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum053 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum054 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum055 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R007.datum053 (mem007 Elkies28.K28R007.datum053 hm0) ⟨1468, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R007.datum054 (mem007 Elkies28.K28R007.datum054 hm1) ⟨1469, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R007.datum055 (mem007 Elkies28.K28R007.datum055 hm2) ⟨1470, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133886

namespace Row133887
local instance : Fact (Nat.Prime 12503) := ⟨Elkies28.K28R007.datum056.prime⟩
noncomputable def split : SplitData 12503 where
  t0 := Elkies28.K28R007.datum056.translatedRoot
  t1 := Elkies28.K28R007.datum057.translatedRoot
  t2 := Elkies28.K28R007.datum058.translatedRoot
  exponent := Elkies28.K28R007.datum056.exponent
  root0 := Elkies28.K28R007.datum056.root
  root1 := Elkies28.K28R007.datum057.root
  root2 := Elkies28.K28R007.datum058.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133887)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1471, by decide⟩ ⟨1472, by decide⟩ ⟨1473, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133887) = [(1471, 2), (1472, 2), (1473, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum056 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum057 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum058 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R007.datum056 (mem007 Elkies28.K28R007.datum056 hm0) ⟨1471, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R007.datum057 (mem007 Elkies28.K28R007.datum057 hm1) ⟨1472, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R007.datum058 (mem007 Elkies28.K28R007.datum058 hm2) ⟨1473, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133887

namespace Row133888
local instance : Fact (Nat.Prime 12527) := ⟨Elkies28.K28R007.datum061.prime⟩
noncomputable def split : SplitData 12527 where
  t0 := Elkies28.K28R007.datum061.translatedRoot
  t1 := Elkies28.K28R007.datum062.translatedRoot
  t2 := Elkies28.K28R007.datum063.translatedRoot
  exponent := Elkies28.K28R007.datum061.exponent
  root0 := Elkies28.K28R007.datum061.root
  root1 := Elkies28.K28R007.datum062.root
  root2 := Elkies28.K28R007.datum063.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133888)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1476, by decide⟩ ⟨1477, by decide⟩ ⟨1478, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133888) = [(1476, 2), (1477, 2), (1478, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum061 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum062 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum063 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R007.datum061 (mem007 Elkies28.K28R007.datum061 hm0) ⟨1476, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R007.datum062 (mem007 Elkies28.K28R007.datum062 hm1) ⟨1477, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R007.datum063 (mem007 Elkies28.K28R007.datum063 hm2) ⟨1478, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133888

namespace Row133889
local instance : Fact (Nat.Prime 12577) := ⟨Elkies28.K28R007.datum067.prime⟩
noncomputable def split : SplitData 12577 where
  t0 := Elkies28.K28R007.datum067.translatedRoot
  t1 := Elkies28.K28R007.datum068.translatedRoot
  t2 := Elkies28.K28R007.datum069.translatedRoot
  exponent := Elkies28.K28R007.datum067.exponent
  root0 := Elkies28.K28R007.datum067.root
  root1 := Elkies28.K28R007.datum068.root
  root2 := Elkies28.K28R007.datum069.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133889)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1482, by decide⟩ ⟨1483, by decide⟩ ⟨1484, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133889) = [(1482, 2), (1483, 2), (1484, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum067 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum068 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum069 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R007.datum067 (mem007 Elkies28.K28R007.datum067 hm0) ⟨1482, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R007.datum068 (mem007 Elkies28.K28R007.datum068 hm1) ⟨1483, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R007.datum069 (mem007 Elkies28.K28R007.datum069 hm2) ⟨1484, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133889

namespace Row133890
local instance : Fact (Nat.Prime 12619) := ⟨Elkies28.K28R007.datum071.prime⟩
noncomputable def split : SplitData 12619 where
  t0 := Elkies28.K28R007.datum071.translatedRoot
  t1 := Elkies28.K28R007.datum072.translatedRoot
  t2 := Elkies28.K28R007.datum073.translatedRoot
  exponent := Elkies28.K28R007.datum071.exponent
  root0 := Elkies28.K28R007.datum071.root
  root1 := Elkies28.K28R007.datum072.root
  root2 := Elkies28.K28R007.datum073.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133890)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1486, by decide⟩ ⟨1487, by decide⟩ ⟨1488, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133890) = [(1486, 2), (1487, 2), (1488, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum071 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum072 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum073 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R007.datum071 (mem007 Elkies28.K28R007.datum071 hm0) ⟨1486, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R007.datum072 (mem007 Elkies28.K28R007.datum072 hm1) ⟨1487, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R007.datum073 (mem007 Elkies28.K28R007.datum073 hm2) ⟨1488, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133890

namespace Row133891
local instance : Fact (Nat.Prime 12647) := ⟨Elkies28.K28R007.datum076.prime⟩
noncomputable def split : SplitData 12647 where
  t0 := Elkies28.K28R007.datum076.translatedRoot
  t1 := Elkies28.K28R007.datum077.translatedRoot
  t2 := Elkies28.K28R007.datum078.translatedRoot
  exponent := Elkies28.K28R007.datum076.exponent
  root0 := Elkies28.K28R007.datum076.root
  root1 := Elkies28.K28R007.datum077.root
  root2 := Elkies28.K28R007.datum078.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133891)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1491, by decide⟩ ⟨1492, by decide⟩ ⟨1493, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133891) = [(1491, 2), (1492, 2), (1493, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum076 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum077 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum078 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R007.datum076 (mem007 Elkies28.K28R007.datum076 hm0) ⟨1491, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R007.datum077 (mem007 Elkies28.K28R007.datum077 hm1) ⟨1492, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R007.datum078 (mem007 Elkies28.K28R007.datum078 hm2) ⟨1493, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133891

namespace Row133892
local instance : Fact (Nat.Prime 12659) := ⟨Elkies28.K28R007.datum080.prime⟩
noncomputable def split : SplitData 12659 where
  t0 := Elkies28.K28R007.datum080.translatedRoot
  t1 := Elkies28.K28R007.datum081.translatedRoot
  t2 := Elkies28.K28R007.datum082.translatedRoot
  exponent := Elkies28.K28R007.datum080.exponent
  root0 := Elkies28.K28R007.datum080.root
  root1 := Elkies28.K28R007.datum081.root
  root2 := Elkies28.K28R007.datum082.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133892)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1495, by decide⟩ ⟨1496, by decide⟩ ⟨1497, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133892) = [(1495, 2), (1496, 2), (1497, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum080 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum081 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum082 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R007.datum080 (mem007 Elkies28.K28R007.datum080 hm0) ⟨1495, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R007.datum081 (mem007 Elkies28.K28R007.datum081 hm1) ⟨1496, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R007.datum082 (mem007 Elkies28.K28R007.datum082 hm2) ⟨1497, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133892

namespace Row133893
local instance : Fact (Nat.Prime 12689) := ⟨Elkies28.K28R007.datum084.prime⟩
noncomputable def split : SplitData 12689 where
  t0 := Elkies28.K28R007.datum084.translatedRoot
  t1 := Elkies28.K28R007.datum085.translatedRoot
  t2 := Elkies28.K28R007.datum086.translatedRoot
  exponent := Elkies28.K28R007.datum084.exponent
  root0 := Elkies28.K28R007.datum084.root
  root1 := Elkies28.K28R007.datum085.root
  root2 := Elkies28.K28R007.datum086.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133893)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1499, by decide⟩ ⟨1500, by decide⟩ ⟨1501, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133893) = [(1499, 2), (1500, 2), (1501, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum084 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum085 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum086 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R007.datum084 (mem007 Elkies28.K28R007.datum084 hm0) ⟨1499, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R007.datum085 (mem007 Elkies28.K28R007.datum085 hm1) ⟨1500, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R007.datum086 (mem007 Elkies28.K28R007.datum086 hm2) ⟨1501, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133893

namespace Row133894
local instance : Fact (Nat.Prime 12809) := ⟨Elkies28.K28R007.datum095.prime⟩
noncomputable def split : SplitData 12809 where
  t0 := Elkies28.K28R007.datum095.translatedRoot
  t1 := Elkies28.K28R007.datum096.translatedRoot
  t2 := Elkies28.K28R007.datum097.translatedRoot
  exponent := Elkies28.K28R007.datum095.exponent
  root0 := Elkies28.K28R007.datum095.root
  root1 := Elkies28.K28R007.datum096.root
  root2 := Elkies28.K28R007.datum097.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133894)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1510, by decide⟩ ⟨1511, by decide⟩ ⟨1512, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133894) = [(1510, 2), (1511, 2), (1512, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum095 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum096 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum097 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R007.datum095 (mem007 Elkies28.K28R007.datum095 hm0) ⟨1510, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R007.datum096 (mem007 Elkies28.K28R007.datum096 hm1) ⟨1511, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R007.datum097 (mem007 Elkies28.K28R007.datum097 hm2) ⟨1512, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133894

namespace Row133895
local instance : Fact (Nat.Prime 12829) := ⟨Elkies28.K28R007.datum099.prime⟩
noncomputable def split : SplitData 12829 where
  t0 := Elkies28.K28R007.datum099.translatedRoot
  t1 := Elkies28.K28R007.datum100.translatedRoot
  t2 := Elkies28.K28R007.datum101.translatedRoot
  exponent := Elkies28.K28R007.datum099.exponent
  root0 := Elkies28.K28R007.datum099.root
  root1 := Elkies28.K28R007.datum100.root
  root2 := Elkies28.K28R007.datum101.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133895)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1514, by decide⟩ ⟨1515, by decide⟩ ⟨1516, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133895) = [(1514, 2), (1515, 2), (1516, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum099 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum100 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum101 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R007.datum099 (mem007 Elkies28.K28R007.datum099 hm0) ⟨1514, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R007.datum100 (mem007 Elkies28.K28R007.datum100 hm1) ⟨1515, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R007.datum101 (mem007 Elkies28.K28R007.datum101 hm2) ⟨1516, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133895

namespace Row133896
local instance : Fact (Nat.Prime 12889) := ⟨Elkies28.K28R007.datum102.prime⟩
noncomputable def split : SplitData 12889 where
  t0 := Elkies28.K28R007.datum102.translatedRoot
  t1 := Elkies28.K28R007.datum103.translatedRoot
  t2 := Elkies28.K28R007.datum104.translatedRoot
  exponent := Elkies28.K28R007.datum102.exponent
  root0 := Elkies28.K28R007.datum102.root
  root1 := Elkies28.K28R007.datum103.root
  root2 := Elkies28.K28R007.datum104.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133896)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1517, by decide⟩ ⟨1518, by decide⟩ ⟨1519, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133896) = [(1517, 2), (1518, 2), (1519, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum102 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum103 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum104 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R007.datum102 (mem007 Elkies28.K28R007.datum102 hm0) ⟨1517, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R007.datum103 (mem007 Elkies28.K28R007.datum103 hm1) ⟨1518, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R007.datum104 (mem007 Elkies28.K28R007.datum104 hm2) ⟨1519, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133896

namespace Row133897
local instance : Fact (Nat.Prime 12941) := ⟨Elkies28.K28R007.datum111.prime⟩
noncomputable def split : SplitData 12941 where
  t0 := Elkies28.K28R007.datum111.translatedRoot
  t1 := Elkies28.K28R007.datum112.translatedRoot
  t2 := Elkies28.K28R007.datum113.translatedRoot
  exponent := Elkies28.K28R007.datum111.exponent
  root0 := Elkies28.K28R007.datum111.root
  root1 := Elkies28.K28R007.datum112.root
  root2 := Elkies28.K28R007.datum113.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133897)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1526, by decide⟩ ⟨1527, by decide⟩ ⟨1528, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133897) = [(1526, 2), (1527, 2), (1528, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum111 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum112 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum113 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R007.datum111 (mem007 Elkies28.K28R007.datum111 hm0) ⟨1526, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R007.datum112 (mem007 Elkies28.K28R007.datum112 hm1) ⟨1527, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R007.datum113 (mem007 Elkies28.K28R007.datum113 hm2) ⟨1528, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133897

namespace Row133898
local instance : Fact (Nat.Prime 12959) := ⟨Elkies28.K28R007.datum115.prime⟩
noncomputable def split : SplitData 12959 where
  t0 := Elkies28.K28R007.datum115.translatedRoot
  t1 := Elkies28.K28R007.datum116.translatedRoot
  t2 := Elkies28.K28R007.datum117.translatedRoot
  exponent := Elkies28.K28R007.datum115.exponent
  root0 := Elkies28.K28R007.datum115.root
  root1 := Elkies28.K28R007.datum116.root
  root2 := Elkies28.K28R007.datum117.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133898)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1530, by decide⟩ ⟨1531, by decide⟩ ⟨1532, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133898) = [(1530, 2), (1531, 2), (1532, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum115 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum116 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum117 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R007.datum115 (mem007 Elkies28.K28R007.datum115 hm0) ⟨1530, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R007.datum116 (mem007 Elkies28.K28R007.datum116 hm1) ⟨1531, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R007.datum117 (mem007 Elkies28.K28R007.datum117 hm2) ⟨1532, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133898

namespace Row133899
local instance : Fact (Nat.Prime 12979) := ⟨Elkies28.K28R007.datum120.prime⟩
noncomputable def split : SplitData 12979 where
  t0 := Elkies28.K28R007.datum120.translatedRoot
  t1 := Elkies28.K28R007.datum121.translatedRoot
  t2 := Elkies28.K28R007.datum122.translatedRoot
  exponent := Elkies28.K28R007.datum120.exponent
  root0 := Elkies28.K28R007.datum120.root
  root1 := Elkies28.K28R007.datum121.root
  root2 := Elkies28.K28R007.datum122.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133899)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1535, by decide⟩ ⟨1536, by decide⟩ ⟨1537, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133899) = [(1535, 2), (1536, 2), (1537, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum120 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum121 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum122 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R007.datum120 (mem007 Elkies28.K28R007.datum120 hm0) ⟨1535, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R007.datum121 (mem007 Elkies28.K28R007.datum121 hm1) ⟨1536, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R007.datum122 (mem007 Elkies28.K28R007.datum122 hm2) ⟨1537, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133899

namespace Row133900
local instance : Fact (Nat.Prime 13093) := ⟨Elkies28.K28R007.datum128.prime⟩
noncomputable def split : SplitData 13093 where
  t0 := Elkies28.K28R007.datum128.translatedRoot
  t1 := Elkies28.K28R007.datum129.translatedRoot
  t2 := Elkies28.K28R007.datum130.translatedRoot
  exponent := Elkies28.K28R007.datum128.exponent
  root0 := Elkies28.K28R007.datum128.root
  root1 := Elkies28.K28R007.datum129.root
  root2 := Elkies28.K28R007.datum130.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133900)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1543, by decide⟩ ⟨1544, by decide⟩ ⟨1545, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133900) = [(1543, 2), (1544, 2), (1545, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum128 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum129 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum130 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R007.datum128 (mem007 Elkies28.K28R007.datum128 hm0) ⟨1543, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R007.datum129 (mem007 Elkies28.K28R007.datum129 hm1) ⟨1544, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R007.datum130 (mem007 Elkies28.K28R007.datum130 hm2) ⟨1545, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133900

namespace Row133901
local instance : Fact (Nat.Prime 13147) := ⟨Elkies28.K28R007.datum133.prime⟩
noncomputable def split : SplitData 13147 where
  t0 := Elkies28.K28R007.datum133.translatedRoot
  t1 := Elkies28.K28R007.datum134.translatedRoot
  t2 := Elkies28.K28R007.datum135.translatedRoot
  exponent := Elkies28.K28R007.datum133.exponent
  root0 := Elkies28.K28R007.datum133.root
  root1 := Elkies28.K28R007.datum134.root
  root2 := Elkies28.K28R007.datum135.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133901)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1548, by decide⟩ ⟨1549, by decide⟩ ⟨1550, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133901) = [(1548, 2), (1549, 2), (1550, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum133 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum134 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum135 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R007.datum133 (mem007 Elkies28.K28R007.datum133 hm0) ⟨1548, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R007.datum134 (mem007 Elkies28.K28R007.datum134 hm1) ⟨1549, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R007.datum135 (mem007 Elkies28.K28R007.datum135 hm2) ⟨1550, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133901

namespace Row133902
local instance : Fact (Nat.Prime 13171) := ⟨Elkies28.K28R007.datum139.prime⟩
noncomputable def split : SplitData 13171 where
  t0 := Elkies28.K28R007.datum139.translatedRoot
  t1 := Elkies28.K28R007.datum140.translatedRoot
  t2 := Elkies28.K28R007.datum141.translatedRoot
  exponent := Elkies28.K28R007.datum139.exponent
  root0 := Elkies28.K28R007.datum139.root
  root1 := Elkies28.K28R007.datum140.root
  root2 := Elkies28.K28R007.datum141.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133902)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1554, by decide⟩ ⟨1555, by decide⟩ ⟨1556, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133902) = [(1554, 2), (1555, 2), (1556, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum139 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum140 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum141 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R007.datum139 (mem007 Elkies28.K28R007.datum139 hm0) ⟨1554, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R007.datum140 (mem007 Elkies28.K28R007.datum140 hm1) ⟨1555, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R007.datum141 (mem007 Elkies28.K28R007.datum141 hm2) ⟨1556, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133902

namespace Row133903
local instance : Fact (Nat.Prime 13267) := ⟨Elkies28.K28R007.datum147.prime⟩
noncomputable def split : SplitData 13267 where
  t0 := Elkies28.K28R007.datum147.translatedRoot
  t1 := Elkies28.K28R007.datum148.translatedRoot
  t2 := Elkies28.K28R007.datum149.translatedRoot
  exponent := Elkies28.K28R007.datum147.exponent
  root0 := Elkies28.K28R007.datum147.root
  root1 := Elkies28.K28R007.datum148.root
  root2 := Elkies28.K28R007.datum149.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133903)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1562, by decide⟩ ⟨1563, by decide⟩ ⟨1564, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133903) = [(1562, 2), (1563, 2), (1564, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum147 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum148 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum149 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R007.datum147 (mem007 Elkies28.K28R007.datum147 hm0) ⟨1562, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R007.datum148 (mem007 Elkies28.K28R007.datum148 hm1) ⟨1563, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R007.datum149 (mem007 Elkies28.K28R007.datum149 hm2) ⟨1564, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133903

namespace Row133904
local instance : Fact (Nat.Prime 13291) := ⟨Elkies28.K28R007.datum150.prime⟩
noncomputable def split : SplitData 13291 where
  t0 := Elkies28.K28R007.datum150.translatedRoot
  t1 := Elkies28.K28R007.datum151.translatedRoot
  t2 := Elkies28.K28R007.datum152.translatedRoot
  exponent := Elkies28.K28R007.datum150.exponent
  root0 := Elkies28.K28R007.datum150.root
  root1 := Elkies28.K28R007.datum151.root
  root2 := Elkies28.K28R007.datum152.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133904)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1565, by decide⟩ ⟨1566, by decide⟩ ⟨1567, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133904) = [(1565, 2), (1566, 2), (1567, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum150 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum151 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum152 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R007.datum150 (mem007 Elkies28.K28R007.datum150 hm0) ⟨1565, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R007.datum151 (mem007 Elkies28.K28R007.datum151 hm1) ⟨1566, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R007.datum152 (mem007 Elkies28.K28R007.datum152 hm2) ⟨1567, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133904

namespace Row133905
local instance : Fact (Nat.Prime 13331) := ⟨Elkies28.K28R007.datum156.prime⟩
noncomputable def split : SplitData 13331 where
  t0 := Elkies28.K28R007.datum156.translatedRoot
  t1 := Elkies28.K28R007.datum157.translatedRoot
  t2 := Elkies28.K28R007.datum158.translatedRoot
  exponent := Elkies28.K28R007.datum156.exponent
  root0 := Elkies28.K28R007.datum156.root
  root1 := Elkies28.K28R007.datum157.root
  root2 := Elkies28.K28R007.datum158.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133905)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1571, by decide⟩ ⟨1572, by decide⟩ ⟨1573, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133905) = [(1571, 2), (1572, 2), (1573, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum156 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum157 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum158 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R007.datum156 (mem007 Elkies28.K28R007.datum156 hm0) ⟨1571, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R007.datum157 (mem007 Elkies28.K28R007.datum157 hm1) ⟨1572, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R007.datum158 (mem007 Elkies28.K28R007.datum158 hm2) ⟨1573, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133905

namespace Row133906
local instance : Fact (Nat.Prime 13339) := ⟨Elkies28.K28R007.datum160.prime⟩
noncomputable def split : SplitData 13339 where
  t0 := Elkies28.K28R007.datum160.translatedRoot
  t1 := Elkies28.K28R007.datum161.translatedRoot
  t2 := Elkies28.K28R007.datum162.translatedRoot
  exponent := Elkies28.K28R007.datum160.exponent
  root0 := Elkies28.K28R007.datum160.root
  root1 := Elkies28.K28R007.datum161.root
  root2 := Elkies28.K28R007.datum162.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133906)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1575, by decide⟩ ⟨1576, by decide⟩ ⟨1577, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133906) = [(1575, 2), (1576, 2), (1577, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum160 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum161 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum162 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R007.datum160 (mem007 Elkies28.K28R007.datum160 hm0) ⟨1575, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R007.datum161 (mem007 Elkies28.K28R007.datum161 hm1) ⟨1576, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R007.datum162 (mem007 Elkies28.K28R007.datum162 hm2) ⟨1577, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133906

namespace Row133907
local instance : Fact (Nat.Prime 13399) := ⟨Elkies28.K28R007.datum166.prime⟩
noncomputable def split : SplitData 13399 where
  t0 := Elkies28.K28R007.datum166.translatedRoot
  t1 := Elkies28.K28R007.datum167.translatedRoot
  t2 := Elkies28.K28R007.datum168.translatedRoot
  exponent := Elkies28.K28R007.datum166.exponent
  root0 := Elkies28.K28R007.datum166.root
  root1 := Elkies28.K28R007.datum167.root
  root2 := Elkies28.K28R007.datum168.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133907)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1581, by decide⟩ ⟨1582, by decide⟩ ⟨1583, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133907) = [(1581, 2), (1582, 2), (1583, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum166 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum167 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum168 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R007.datum166 (mem007 Elkies28.K28R007.datum166 hm0) ⟨1581, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R007.datum167 (mem007 Elkies28.K28R007.datum167 hm1) ⟨1582, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R007.datum168 (mem007 Elkies28.K28R007.datum168 hm2) ⟨1583, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133907

namespace Row133908
local instance : Fact (Nat.Prime 13457) := ⟨Elkies28.K28R007.datum172.prime⟩
noncomputable def split : SplitData 13457 where
  t0 := Elkies28.K28R007.datum172.translatedRoot
  t1 := Elkies28.K28R007.datum173.translatedRoot
  t2 := Elkies28.K28R007.datum174.translatedRoot
  exponent := Elkies28.K28R007.datum172.exponent
  root0 := Elkies28.K28R007.datum172.root
  root1 := Elkies28.K28R007.datum173.root
  root2 := Elkies28.K28R007.datum174.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133908)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1587, by decide⟩ ⟨1588, by decide⟩ ⟨1589, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133908) = [(1587, 2), (1588, 2), (1589, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum172 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum173 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum174 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R007.datum172 (mem007 Elkies28.K28R007.datum172 hm0) ⟨1587, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R007.datum173 (mem007 Elkies28.K28R007.datum173 hm1) ⟨1588, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R007.datum174 (mem007 Elkies28.K28R007.datum174 hm2) ⟨1589, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133908

namespace Row133909
local instance : Fact (Nat.Prime 13537) := ⟨Elkies28.K28R007.datum180.prime⟩
noncomputable def split : SplitData 13537 where
  t0 := Elkies28.K28R007.datum180.translatedRoot
  t1 := Elkies28.K28R007.datum181.translatedRoot
  t2 := Elkies28.K28R007.datum182.translatedRoot
  exponent := Elkies28.K28R007.datum180.exponent
  root0 := Elkies28.K28R007.datum180.root
  root1 := Elkies28.K28R007.datum181.root
  root2 := Elkies28.K28R007.datum182.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133909)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1595, by decide⟩ ⟨1596, by decide⟩ ⟨1597, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133909) = [(1595, 2), (1596, 2), (1597, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum180 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum181 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum182 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R007.datum180 (mem007 Elkies28.K28R007.datum180 hm0) ⟨1595, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R007.datum181 (mem007 Elkies28.K28R007.datum181 hm1) ⟨1596, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R007.datum182 (mem007 Elkies28.K28R007.datum182 hm2) ⟨1597, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133909

namespace Row133910
local instance : Fact (Nat.Prime 13567) := ⟨Elkies28.K28R007.datum184.prime⟩
noncomputable def split : SplitData 13567 where
  t0 := Elkies28.K28R007.datum184.translatedRoot
  t1 := Elkies28.K28R007.datum185.translatedRoot
  t2 := Elkies28.K28R007.datum186.translatedRoot
  exponent := Elkies28.K28R007.datum184.exponent
  root0 := Elkies28.K28R007.datum184.root
  root1 := Elkies28.K28R007.datum185.root
  root2 := Elkies28.K28R007.datum186.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133910)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1599, by decide⟩ ⟨1600, by decide⟩ ⟨1601, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133910) = [(1599, 2), (1600, 2), (1601, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum184 ∈ Elkies28.K28C007.rawData := by simp [Elkies28.K28C007.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum185 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum186 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R007.datum184 (mem007 Elkies28.K28R007.datum184 hm0) ⟨1599, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R007.datum185 (mem008 Elkies28.K28R007.datum185 hm1) ⟨1600, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R007.datum186 (mem008 Elkies28.K28R007.datum186 hm2) ⟨1601, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133910

namespace Row133911
local instance : Fact (Nat.Prime 13597) := ⟨Elkies28.K28R007.datum189.prime⟩
noncomputable def split : SplitData 13597 where
  t0 := Elkies28.K28R007.datum189.translatedRoot
  t1 := Elkies28.K28R007.datum190.translatedRoot
  t2 := Elkies28.K28R007.datum191.translatedRoot
  exponent := Elkies28.K28R007.datum189.exponent
  root0 := Elkies28.K28R007.datum189.root
  root1 := Elkies28.K28R007.datum190.root
  root2 := Elkies28.K28R007.datum191.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133911)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1604, by decide⟩ ⟨1605, by decide⟩ ⟨1606, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133911) = [(1604, 2), (1605, 2), (1606, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum189 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum190 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum191 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R007.datum189 (mem008 Elkies28.K28R007.datum189 hm0) ⟨1604, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R007.datum190 (mem008 Elkies28.K28R007.datum190 hm1) ⟨1605, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R007.datum191 (mem008 Elkies28.K28R007.datum191 hm2) ⟨1606, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133911

namespace Row133912
local instance : Fact (Nat.Prime 13697) := ⟨Elkies28.K28R007.datum197.prime⟩
noncomputable def split : SplitData 13697 where
  t0 := Elkies28.K28R007.datum197.translatedRoot
  t1 := Elkies28.K28R007.datum198.translatedRoot
  t2 := Elkies28.K28R007.datum199.translatedRoot
  exponent := Elkies28.K28R007.datum197.exponent
  root0 := Elkies28.K28R007.datum197.root
  root1 := Elkies28.K28R007.datum198.root
  root2 := Elkies28.K28R007.datum199.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133912)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1612, by decide⟩ ⟨1613, by decide⟩ ⟨1614, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133912) = [(1612, 2), (1613, 2), (1614, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum197 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum198 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum199 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R007.datum197 (mem008 Elkies28.K28R007.datum197 hm0) ⟨1612, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R007.datum198 (mem008 Elkies28.K28R007.datum198 hm1) ⟨1613, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R007.datum199 (mem008 Elkies28.K28R007.datum199 hm2) ⟨1614, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133912

namespace Row133913
local instance : Fact (Nat.Prime 13729) := ⟨Elkies28.K28R008.datum003.prime⟩
noncomputable def split : SplitData 13729 where
  t0 := Elkies28.K28R008.datum003.translatedRoot
  t1 := Elkies28.K28R008.datum004.translatedRoot
  t2 := Elkies28.K28R008.datum005.translatedRoot
  exponent := Elkies28.K28R008.datum003.exponent
  root0 := Elkies28.K28R008.datum003.root
  root1 := Elkies28.K28R008.datum004.root
  root2 := Elkies28.K28R008.datum005.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133913)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1618, by decide⟩ ⟨1619, by decide⟩ ⟨1620, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133913) = [(1618, 2), (1619, 2), (1620, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum003 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum004 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum005 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R008.datum003 (mem008 Elkies28.K28R008.datum003 hm0) ⟨1618, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R008.datum004 (mem008 Elkies28.K28R008.datum004 hm1) ⟨1619, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R008.datum005 (mem008 Elkies28.K28R008.datum005 hm2) ⟨1620, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133913

namespace Row133914
local instance : Fact (Nat.Prime 13751) := ⟨Elkies28.K28R008.datum006.prime⟩
noncomputable def split : SplitData 13751 where
  t0 := Elkies28.K28R008.datum006.translatedRoot
  t1 := Elkies28.K28R008.datum007.translatedRoot
  t2 := Elkies28.K28R008.datum008.translatedRoot
  exponent := Elkies28.K28R008.datum006.exponent
  root0 := Elkies28.K28R008.datum006.root
  root1 := Elkies28.K28R008.datum007.root
  root2 := Elkies28.K28R008.datum008.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133914)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1621, by decide⟩ ⟨1622, by decide⟩ ⟨1623, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133914) = [(1621, 2), (1622, 2), (1623, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum006 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum007 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum008 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R008.datum006 (mem008 Elkies28.K28R008.datum006 hm0) ⟨1621, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R008.datum007 (mem008 Elkies28.K28R008.datum007 hm1) ⟨1622, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R008.datum008 (mem008 Elkies28.K28R008.datum008 hm2) ⟨1623, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133914

namespace Row133915
local instance : Fact (Nat.Prime 13841) := ⟨Elkies28.K28R008.datum014.prime⟩
noncomputable def split : SplitData 13841 where
  t0 := Elkies28.K28R008.datum014.translatedRoot
  t1 := Elkies28.K28R008.datum015.translatedRoot
  t2 := Elkies28.K28R008.datum016.translatedRoot
  exponent := Elkies28.K28R008.datum014.exponent
  root0 := Elkies28.K28R008.datum014.root
  root1 := Elkies28.K28R008.datum015.root
  root2 := Elkies28.K28R008.datum016.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133915)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1629, by decide⟩ ⟨1630, by decide⟩ ⟨1631, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133915) = [(1629, 2), (1630, 2), (1631, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum014 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum015 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum016 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R008.datum014 (mem008 Elkies28.K28R008.datum014 hm0) ⟨1629, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R008.datum015 (mem008 Elkies28.K28R008.datum015 hm1) ⟨1630, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R008.datum016 (mem008 Elkies28.K28R008.datum016 hm2) ⟨1631, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133915

namespace Row133916
local instance : Fact (Nat.Prime 13859) := ⟨Elkies28.K28R008.datum017.prime⟩
noncomputable def split : SplitData 13859 where
  t0 := Elkies28.K28R008.datum017.translatedRoot
  t1 := Elkies28.K28R008.datum018.translatedRoot
  t2 := Elkies28.K28R008.datum019.translatedRoot
  exponent := Elkies28.K28R008.datum017.exponent
  root0 := Elkies28.K28R008.datum017.root
  root1 := Elkies28.K28R008.datum018.root
  root2 := Elkies28.K28R008.datum019.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133916)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1632, by decide⟩ ⟨1633, by decide⟩ ⟨1634, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133916) = [(1632, 2), (1633, 2), (1634, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum017 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum018 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum019 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R008.datum017 (mem008 Elkies28.K28R008.datum017 hm0) ⟨1632, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R008.datum018 (mem008 Elkies28.K28R008.datum018 hm1) ⟨1633, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R008.datum019 (mem008 Elkies28.K28R008.datum019 hm2) ⟨1634, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133916

namespace Row133917
local instance : Fact (Nat.Prime 13883) := ⟨Elkies28.K28R008.datum021.prime⟩
noncomputable def split : SplitData 13883 where
  t0 := Elkies28.K28R008.datum021.translatedRoot
  t1 := Elkies28.K28R008.datum022.translatedRoot
  t2 := Elkies28.K28R008.datum023.translatedRoot
  exponent := Elkies28.K28R008.datum021.exponent
  root0 := Elkies28.K28R008.datum021.root
  root1 := Elkies28.K28R008.datum022.root
  root2 := Elkies28.K28R008.datum023.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133917)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1636, by decide⟩ ⟨1637, by decide⟩ ⟨1638, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133917) = [(1636, 2), (1637, 2), (1638, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum021 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum022 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum023 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R008.datum021 (mem008 Elkies28.K28R008.datum021 hm0) ⟨1636, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R008.datum022 (mem008 Elkies28.K28R008.datum022 hm1) ⟨1637, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R008.datum023 (mem008 Elkies28.K28R008.datum023 hm2) ⟨1638, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133917

namespace Row133918
local instance : Fact (Nat.Prime 14081) := ⟨Elkies28.K28R008.datum035.prime⟩
noncomputable def split : SplitData 14081 where
  t0 := Elkies28.K28R008.datum035.translatedRoot
  t1 := Elkies28.K28R008.datum036.translatedRoot
  t2 := Elkies28.K28R008.datum037.translatedRoot
  exponent := Elkies28.K28R008.datum035.exponent
  root0 := Elkies28.K28R008.datum035.root
  root1 := Elkies28.K28R008.datum036.root
  root2 := Elkies28.K28R008.datum037.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133918)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1650, by decide⟩ ⟨1651, by decide⟩ ⟨1652, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133918) = [(1650, 2), (1651, 2), (1652, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum035 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum036 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum037 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R008.datum035 (mem008 Elkies28.K28R008.datum035 hm0) ⟨1650, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R008.datum036 (mem008 Elkies28.K28R008.datum036 hm1) ⟨1651, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R008.datum037 (mem008 Elkies28.K28R008.datum037 hm2) ⟨1652, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133918

namespace Row133919
local instance : Fact (Nat.Prime 14107) := ⟨Elkies28.K28R008.datum039.prime⟩
noncomputable def split : SplitData 14107 where
  t0 := Elkies28.K28R008.datum039.translatedRoot
  t1 := Elkies28.K28R008.datum040.translatedRoot
  t2 := Elkies28.K28R008.datum041.translatedRoot
  exponent := Elkies28.K28R008.datum039.exponent
  root0 := Elkies28.K28R008.datum039.root
  root1 := Elkies28.K28R008.datum040.root
  root2 := Elkies28.K28R008.datum041.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133919)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1654, by decide⟩ ⟨1655, by decide⟩ ⟨1656, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133919) = [(1654, 2), (1655, 2), (1656, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum039 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum040 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum041 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R008.datum039 (mem008 Elkies28.K28R008.datum039 hm0) ⟨1654, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R008.datum040 (mem008 Elkies28.K28R008.datum040 hm1) ⟨1655, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R008.datum041 (mem008 Elkies28.K28R008.datum041 hm2) ⟨1656, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133919

namespace Row133920
local instance : Fact (Nat.Prime 14143) := ⟨Elkies28.K28R008.datum042.prime⟩
noncomputable def split : SplitData 14143 where
  t0 := Elkies28.K28R008.datum042.translatedRoot
  t1 := Elkies28.K28R008.datum043.translatedRoot
  t2 := Elkies28.K28R008.datum044.translatedRoot
  exponent := Elkies28.K28R008.datum042.exponent
  root0 := Elkies28.K28R008.datum042.root
  root1 := Elkies28.K28R008.datum043.root
  root2 := Elkies28.K28R008.datum044.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133920)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1657, by decide⟩ ⟨1658, by decide⟩ ⟨1659, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133920) = [(1657, 2), (1658, 2), (1659, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum042 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum043 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum044 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R008.datum042 (mem008 Elkies28.K28R008.datum042 hm0) ⟨1657, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R008.datum043 (mem008 Elkies28.K28R008.datum043 hm1) ⟨1658, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R008.datum044 (mem008 Elkies28.K28R008.datum044 hm2) ⟨1659, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133920

namespace Row133921
local instance : Fact (Nat.Prime 14153) := ⟨Elkies28.K28R008.datum046.prime⟩
noncomputable def split : SplitData 14153 where
  t0 := Elkies28.K28R008.datum046.translatedRoot
  t1 := Elkies28.K28R008.datum047.translatedRoot
  t2 := Elkies28.K28R008.datum048.translatedRoot
  exponent := Elkies28.K28R008.datum046.exponent
  root0 := Elkies28.K28R008.datum046.root
  root1 := Elkies28.K28R008.datum047.root
  root2 := Elkies28.K28R008.datum048.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133921)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1661, by decide⟩ ⟨1662, by decide⟩ ⟨1663, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133921) = [(1661, 2), (1662, 2), (1663, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum046 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum047 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum048 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R008.datum046 (mem008 Elkies28.K28R008.datum046 hm0) ⟨1661, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R008.datum047 (mem008 Elkies28.K28R008.datum047 hm1) ⟨1662, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R008.datum048 (mem008 Elkies28.K28R008.datum048 hm2) ⟨1663, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133921

namespace Row133922
local instance : Fact (Nat.Prime 14207) := ⟨Elkies28.K28R008.datum052.prime⟩
noncomputable def split : SplitData 14207 where
  t0 := Elkies28.K28R008.datum052.translatedRoot
  t1 := Elkies28.K28R008.datum053.translatedRoot
  t2 := Elkies28.K28R008.datum054.translatedRoot
  exponent := Elkies28.K28R008.datum052.exponent
  root0 := Elkies28.K28R008.datum052.root
  root1 := Elkies28.K28R008.datum053.root
  root2 := Elkies28.K28R008.datum054.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133922)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1667, by decide⟩ ⟨1668, by decide⟩ ⟨1669, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133922) = [(1667, 2), (1668, 2), (1669, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum052 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum053 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum054 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R008.datum052 (mem008 Elkies28.K28R008.datum052 hm0) ⟨1667, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R008.datum053 (mem008 Elkies28.K28R008.datum053 hm1) ⟨1668, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R008.datum054 (mem008 Elkies28.K28R008.datum054 hm2) ⟨1669, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133922

namespace Row133923
local instance : Fact (Nat.Prime 14431) := ⟨Elkies28.K28R008.datum068.prime⟩
noncomputable def split : SplitData 14431 where
  t0 := Elkies28.K28R008.datum068.translatedRoot
  t1 := Elkies28.K28R008.datum069.translatedRoot
  t2 := Elkies28.K28R008.datum070.translatedRoot
  exponent := Elkies28.K28R008.datum068.exponent
  root0 := Elkies28.K28R008.datum068.root
  root1 := Elkies28.K28R008.datum069.root
  root2 := Elkies28.K28R008.datum070.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133923)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1683, by decide⟩ ⟨1684, by decide⟩ ⟨1685, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133923) = [(1683, 2), (1684, 2), (1685, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum068 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum069 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum070 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R008.datum068 (mem008 Elkies28.K28R008.datum068 hm0) ⟨1683, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R008.datum069 (mem008 Elkies28.K28R008.datum069 hm1) ⟨1684, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R008.datum070 (mem008 Elkies28.K28R008.datum070 hm2) ⟨1685, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133923

namespace Row133924
local instance : Fact (Nat.Prime 14447) := ⟨Elkies28.K28R008.datum071.prime⟩
noncomputable def split : SplitData 14447 where
  t0 := Elkies28.K28R008.datum071.translatedRoot
  t1 := Elkies28.K28R008.datum072.translatedRoot
  t2 := Elkies28.K28R008.datum073.translatedRoot
  exponent := Elkies28.K28R008.datum071.exponent
  root0 := Elkies28.K28R008.datum071.root
  root1 := Elkies28.K28R008.datum072.root
  root2 := Elkies28.K28R008.datum073.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133924)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1686, by decide⟩ ⟨1687, by decide⟩ ⟨1688, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133924) = [(1686, 2), (1687, 2), (1688, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum071 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum072 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum073 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R008.datum071 (mem008 Elkies28.K28R008.datum071 hm0) ⟨1686, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R008.datum072 (mem008 Elkies28.K28R008.datum072 hm1) ⟨1687, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R008.datum073 (mem008 Elkies28.K28R008.datum073 hm2) ⟨1688, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133924

namespace Row133925
local instance : Fact (Nat.Prime 14503) := ⟨Elkies28.K28R008.datum076.prime⟩
noncomputable def split : SplitData 14503 where
  t0 := Elkies28.K28R008.datum076.translatedRoot
  t1 := Elkies28.K28R008.datum077.translatedRoot
  t2 := Elkies28.K28R008.datum078.translatedRoot
  exponent := Elkies28.K28R008.datum076.exponent
  root0 := Elkies28.K28R008.datum076.root
  root1 := Elkies28.K28R008.datum077.root
  root2 := Elkies28.K28R008.datum078.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133925)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1691, by decide⟩ ⟨1692, by decide⟩ ⟨1693, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133925) = [(1691, 2), (1692, 2), (1693, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum076 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum077 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum078 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R008.datum076 (mem008 Elkies28.K28R008.datum076 hm0) ⟨1691, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R008.datum077 (mem008 Elkies28.K28R008.datum077 hm1) ⟨1692, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R008.datum078 (mem008 Elkies28.K28R008.datum078 hm2) ⟨1693, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133925

namespace Row133926
local instance : Fact (Nat.Prime 14537) := ⟨Elkies28.K28R008.datum079.prime⟩
noncomputable def split : SplitData 14537 where
  t0 := Elkies28.K28R008.datum079.translatedRoot
  t1 := Elkies28.K28R008.datum080.translatedRoot
  t2 := Elkies28.K28R008.datum081.translatedRoot
  exponent := Elkies28.K28R008.datum079.exponent
  root0 := Elkies28.K28R008.datum079.root
  root1 := Elkies28.K28R008.datum080.root
  root2 := Elkies28.K28R008.datum081.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133926)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1694, by decide⟩ ⟨1695, by decide⟩ ⟨1696, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133926) = [(1694, 2), (1695, 2), (1696, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum079 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum080 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum081 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R008.datum079 (mem008 Elkies28.K28R008.datum079 hm0) ⟨1694, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R008.datum080 (mem008 Elkies28.K28R008.datum080 hm1) ⟨1695, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R008.datum081 (mem008 Elkies28.K28R008.datum081 hm2) ⟨1696, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133926

namespace Row133927
local instance : Fact (Nat.Prime 14557) := ⟨Elkies28.K28R008.datum083.prime⟩
noncomputable def split : SplitData 14557 where
  t0 := Elkies28.K28R008.datum083.translatedRoot
  t1 := Elkies28.K28R008.datum084.translatedRoot
  t2 := Elkies28.K28R008.datum085.translatedRoot
  exponent := Elkies28.K28R008.datum083.exponent
  root0 := Elkies28.K28R008.datum083.root
  root1 := Elkies28.K28R008.datum084.root
  root2 := Elkies28.K28R008.datum085.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133927)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1698, by decide⟩ ⟨1699, by decide⟩ ⟨1700, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133927) = [(1698, 2), (1699, 2), (1700, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum083 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum084 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum085 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R008.datum083 (mem008 Elkies28.K28R008.datum083 hm0) ⟨1698, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R008.datum084 (mem008 Elkies28.K28R008.datum084 hm1) ⟨1699, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R008.datum085 (mem008 Elkies28.K28R008.datum085 hm2) ⟨1700, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133927

namespace Row133928
local instance : Fact (Nat.Prime 14561) := ⟨Elkies28.K28R008.datum086.prime⟩
noncomputable def split : SplitData 14561 where
  t0 := Elkies28.K28R008.datum086.translatedRoot
  t1 := Elkies28.K28R008.datum087.translatedRoot
  t2 := Elkies28.K28R008.datum088.translatedRoot
  exponent := Elkies28.K28R008.datum086.exponent
  root0 := Elkies28.K28R008.datum086.root
  root1 := Elkies28.K28R008.datum087.root
  root2 := Elkies28.K28R008.datum088.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133928)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1701, by decide⟩ ⟨1702, by decide⟩ ⟨1703, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133928) = [(1701, 2), (1702, 2), (1703, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum086 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum087 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum088 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R008.datum086 (mem008 Elkies28.K28R008.datum086 hm0) ⟨1701, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R008.datum087 (mem008 Elkies28.K28R008.datum087 hm1) ⟨1702, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R008.datum088 (mem008 Elkies28.K28R008.datum088 hm2) ⟨1703, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133928

namespace Row133929
local instance : Fact (Nat.Prime 14629) := ⟨Elkies28.K28R008.datum092.prime⟩
noncomputable def split : SplitData 14629 where
  t0 := Elkies28.K28R008.datum092.translatedRoot
  t1 := Elkies28.K28R008.datum093.translatedRoot
  t2 := Elkies28.K28R008.datum094.translatedRoot
  exponent := Elkies28.K28R008.datum092.exponent
  root0 := Elkies28.K28R008.datum092.root
  root1 := Elkies28.K28R008.datum093.root
  root2 := Elkies28.K28R008.datum094.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133929)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1707, by decide⟩ ⟨1708, by decide⟩ ⟨1709, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133929) = [(1707, 2), (1708, 2), (1709, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum092 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum093 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum094 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R008.datum092 (mem008 Elkies28.K28R008.datum092 hm0) ⟨1707, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R008.datum093 (mem008 Elkies28.K28R008.datum093 hm1) ⟨1708, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R008.datum094 (mem008 Elkies28.K28R008.datum094 hm2) ⟨1709, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133929

namespace Row133930
local instance : Fact (Nat.Prime 14633) := ⟨Elkies28.K28R008.datum095.prime⟩
noncomputable def split : SplitData 14633 where
  t0 := Elkies28.K28R008.datum095.translatedRoot
  t1 := Elkies28.K28R008.datum096.translatedRoot
  t2 := Elkies28.K28R008.datum097.translatedRoot
  exponent := Elkies28.K28R008.datum095.exponent
  root0 := Elkies28.K28R008.datum095.root
  root1 := Elkies28.K28R008.datum096.root
  root2 := Elkies28.K28R008.datum097.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133930)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1710, by decide⟩ ⟨1711, by decide⟩ ⟨1712, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133930) = [(1710, 2), (1711, 2), (1712, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum095 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum096 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum097 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R008.datum095 (mem008 Elkies28.K28R008.datum095 hm0) ⟨1710, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R008.datum096 (mem008 Elkies28.K28R008.datum096 hm1) ⟨1711, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R008.datum097 (mem008 Elkies28.K28R008.datum097 hm2) ⟨1712, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133930

namespace Row133931
local instance : Fact (Nat.Prime 14639) := ⟨Elkies28.K28R008.datum098.prime⟩
noncomputable def split : SplitData 14639 where
  t0 := Elkies28.K28R008.datum098.translatedRoot
  t1 := Elkies28.K28R008.datum099.translatedRoot
  t2 := Elkies28.K28R008.datum100.translatedRoot
  exponent := Elkies28.K28R008.datum098.exponent
  root0 := Elkies28.K28R008.datum098.root
  root1 := Elkies28.K28R008.datum099.root
  root2 := Elkies28.K28R008.datum100.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133931)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1713, by decide⟩ ⟨1714, by decide⟩ ⟨1715, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133931) = [(1713, 2), (1714, 2), (1715, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum098 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum099 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum100 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R008.datum098 (mem008 Elkies28.K28R008.datum098 hm0) ⟨1713, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R008.datum099 (mem008 Elkies28.K28R008.datum099 hm1) ⟨1714, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R008.datum100 (mem008 Elkies28.K28R008.datum100 hm2) ⟨1715, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133931

namespace Row133932
local instance : Fact (Nat.Prime 14669) := ⟨Elkies28.K28R008.datum103.prime⟩
noncomputable def split : SplitData 14669 where
  t0 := Elkies28.K28R008.datum103.translatedRoot
  t1 := Elkies28.K28R008.datum104.translatedRoot
  t2 := Elkies28.K28R008.datum105.translatedRoot
  exponent := Elkies28.K28R008.datum103.exponent
  root0 := Elkies28.K28R008.datum103.root
  root1 := Elkies28.K28R008.datum104.root
  root2 := Elkies28.K28R008.datum105.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133932)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1718, by decide⟩ ⟨1719, by decide⟩ ⟨1720, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133932) = [(1718, 2), (1719, 2), (1720, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum103 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum104 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum105 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R008.datum103 (mem008 Elkies28.K28R008.datum103 hm0) ⟨1718, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R008.datum104 (mem008 Elkies28.K28R008.datum104 hm1) ⟨1719, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R008.datum105 (mem008 Elkies28.K28R008.datum105 hm2) ⟨1720, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133932

namespace Row133933
local instance : Fact (Nat.Prime 14699) := ⟨Elkies28.K28R008.datum107.prime⟩
noncomputable def split : SplitData 14699 where
  t0 := Elkies28.K28R008.datum107.translatedRoot
  t1 := Elkies28.K28R008.datum108.translatedRoot
  t2 := Elkies28.K28R008.datum109.translatedRoot
  exponent := Elkies28.K28R008.datum107.exponent
  root0 := Elkies28.K28R008.datum107.root
  root1 := Elkies28.K28R008.datum108.root
  root2 := Elkies28.K28R008.datum109.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133933)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1722, by decide⟩ ⟨1723, by decide⟩ ⟨1724, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133933) = [(1722, 2), (1723, 2), (1724, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum107 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum108 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum109 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R008.datum107 (mem008 Elkies28.K28R008.datum107 hm0) ⟨1722, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R008.datum108 (mem008 Elkies28.K28R008.datum108 hm1) ⟨1723, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R008.datum109 (mem008 Elkies28.K28R008.datum109 hm2) ⟨1724, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133933

namespace Row133934
local instance : Fact (Nat.Prime 14717) := ⟨Elkies28.K28R008.datum110.prime⟩
noncomputable def split : SplitData 14717 where
  t0 := Elkies28.K28R008.datum110.translatedRoot
  t1 := Elkies28.K28R008.datum111.translatedRoot
  t2 := Elkies28.K28R008.datum112.translatedRoot
  exponent := Elkies28.K28R008.datum110.exponent
  root0 := Elkies28.K28R008.datum110.root
  root1 := Elkies28.K28R008.datum111.root
  root2 := Elkies28.K28R008.datum112.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133934)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1725, by decide⟩ ⟨1726, by decide⟩ ⟨1727, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133934) = [(1725, 2), (1726, 2), (1727, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum110 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum111 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum112 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R008.datum110 (mem008 Elkies28.K28R008.datum110 hm0) ⟨1725, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R008.datum111 (mem008 Elkies28.K28R008.datum111 hm1) ⟨1726, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R008.datum112 (mem008 Elkies28.K28R008.datum112 hm2) ⟨1727, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133934

namespace Row133935
local instance : Fact (Nat.Prime 14813) := ⟨Elkies28.K28R008.datum118.prime⟩
noncomputable def split : SplitData 14813 where
  t0 := Elkies28.K28R008.datum118.translatedRoot
  t1 := Elkies28.K28R008.datum119.translatedRoot
  t2 := Elkies28.K28R008.datum120.translatedRoot
  exponent := Elkies28.K28R008.datum118.exponent
  root0 := Elkies28.K28R008.datum118.root
  root1 := Elkies28.K28R008.datum119.root
  root2 := Elkies28.K28R008.datum120.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133935)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1733, by decide⟩ ⟨1734, by decide⟩ ⟨1735, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133935) = [(1733, 2), (1734, 2), (1735, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum118 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum119 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum120 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R008.datum118 (mem008 Elkies28.K28R008.datum118 hm0) ⟨1733, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R008.datum119 (mem008 Elkies28.K28R008.datum119 hm1) ⟨1734, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R008.datum120 (mem008 Elkies28.K28R008.datum120 hm2) ⟨1735, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133935

namespace Row133936
local instance : Fact (Nat.Prime 14827) := ⟨Elkies28.K28R008.datum122.prime⟩
noncomputable def split : SplitData 14827 where
  t0 := Elkies28.K28R008.datum122.translatedRoot
  t1 := Elkies28.K28R008.datum123.translatedRoot
  t2 := Elkies28.K28R008.datum124.translatedRoot
  exponent := Elkies28.K28R008.datum122.exponent
  root0 := Elkies28.K28R008.datum122.root
  root1 := Elkies28.K28R008.datum123.root
  root2 := Elkies28.K28R008.datum124.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133936)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1737, by decide⟩ ⟨1738, by decide⟩ ⟨1739, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133936) = [(1737, 2), (1738, 2), (1739, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum122 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum123 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum124 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R008.datum122 (mem008 Elkies28.K28R008.datum122 hm0) ⟨1737, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R008.datum123 (mem008 Elkies28.K28R008.datum123 hm1) ⟨1738, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R008.datum124 (mem008 Elkies28.K28R008.datum124 hm2) ⟨1739, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133936

namespace Row133937
local instance : Fact (Nat.Prime 14867) := ⟨Elkies28.K28R008.datum128.prime⟩
noncomputable def split : SplitData 14867 where
  t0 := Elkies28.K28R008.datum128.translatedRoot
  t1 := Elkies28.K28R008.datum129.translatedRoot
  t2 := Elkies28.K28R008.datum130.translatedRoot
  exponent := Elkies28.K28R008.datum128.exponent
  root0 := Elkies28.K28R008.datum128.root
  root1 := Elkies28.K28R008.datum129.root
  root2 := Elkies28.K28R008.datum130.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133937)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1743, by decide⟩ ⟨1744, by decide⟩ ⟨1745, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133937) = [(1743, 2), (1744, 2), (1745, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum128 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum129 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum130 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R008.datum128 (mem008 Elkies28.K28R008.datum128 hm0) ⟨1743, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R008.datum129 (mem008 Elkies28.K28R008.datum129 hm1) ⟨1744, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R008.datum130 (mem008 Elkies28.K28R008.datum130 hm2) ⟨1745, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133937

namespace Row133938
local instance : Fact (Nat.Prime 14923) := ⟨Elkies28.K28R008.datum134.prime⟩
noncomputable def split : SplitData 14923 where
  t0 := Elkies28.K28R008.datum134.translatedRoot
  t1 := Elkies28.K28R008.datum135.translatedRoot
  t2 := Elkies28.K28R008.datum136.translatedRoot
  exponent := Elkies28.K28R008.datum134.exponent
  root0 := Elkies28.K28R008.datum134.root
  root1 := Elkies28.K28R008.datum135.root
  root2 := Elkies28.K28R008.datum136.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133938)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1749, by decide⟩ ⟨1750, by decide⟩ ⟨1751, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133938) = [(1749, 2), (1750, 2), (1751, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum134 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum135 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum136 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R008.datum134 (mem008 Elkies28.K28R008.datum134 hm0) ⟨1749, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R008.datum135 (mem008 Elkies28.K28R008.datum135 hm1) ⟨1750, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R008.datum136 (mem008 Elkies28.K28R008.datum136 hm2) ⟨1751, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133938

namespace Row133939
local instance : Fact (Nat.Prime 14951) := ⟨Elkies28.K28R008.datum138.prime⟩
noncomputable def split : SplitData 14951 where
  t0 := Elkies28.K28R008.datum138.translatedRoot
  t1 := Elkies28.K28R008.datum139.translatedRoot
  t2 := Elkies28.K28R008.datum140.translatedRoot
  exponent := Elkies28.K28R008.datum138.exponent
  root0 := Elkies28.K28R008.datum138.root
  root1 := Elkies28.K28R008.datum139.root
  root2 := Elkies28.K28R008.datum140.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133939)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1753, by decide⟩ ⟨1754, by decide⟩ ⟨1755, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133939) = [(1753, 2), (1754, 2), (1755, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum138 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum139 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum140 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R008.datum138 (mem008 Elkies28.K28R008.datum138 hm0) ⟨1753, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R008.datum139 (mem008 Elkies28.K28R008.datum139 hm1) ⟨1754, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R008.datum140 (mem008 Elkies28.K28R008.datum140 hm2) ⟨1755, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133939

namespace Row133940
local instance : Fact (Nat.Prime 14969) := ⟨Elkies28.K28R008.datum142.prime⟩
noncomputable def split : SplitData 14969 where
  t0 := Elkies28.K28R008.datum142.translatedRoot
  t1 := Elkies28.K28R008.datum143.translatedRoot
  t2 := Elkies28.K28R008.datum144.translatedRoot
  exponent := Elkies28.K28R008.datum142.exponent
  root0 := Elkies28.K28R008.datum142.root
  root1 := Elkies28.K28R008.datum143.root
  root2 := Elkies28.K28R008.datum144.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133940)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1757, by decide⟩ ⟨1758, by decide⟩ ⟨1759, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133940) = [(1757, 2), (1758, 2), (1759, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum142 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum143 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum144 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R008.datum142 (mem008 Elkies28.K28R008.datum142 hm0) ⟨1757, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R008.datum143 (mem008 Elkies28.K28R008.datum143 hm1) ⟨1758, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R008.datum144 (mem008 Elkies28.K28R008.datum144 hm2) ⟨1759, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133940

namespace Row133941
local instance : Fact (Nat.Prime 15233) := ⟨Elkies28.K28R008.datum155.prime⟩
noncomputable def split : SplitData 15233 where
  t0 := Elkies28.K28R008.datum155.translatedRoot
  t1 := Elkies28.K28R008.datum156.translatedRoot
  t2 := Elkies28.K28R008.datum157.translatedRoot
  exponent := Elkies28.K28R008.datum155.exponent
  root0 := Elkies28.K28R008.datum155.root
  root1 := Elkies28.K28R008.datum156.root
  root2 := Elkies28.K28R008.datum157.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133941)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1770, by decide⟩ ⟨1771, by decide⟩ ⟨1772, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133941) = [(1770, 2), (1771, 2), (1772, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum155 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum156 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum157 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R008.datum155 (mem008 Elkies28.K28R008.datum155 hm0) ⟨1770, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R008.datum156 (mem008 Elkies28.K28R008.datum156 hm1) ⟨1771, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R008.datum157 (mem008 Elkies28.K28R008.datum157 hm2) ⟨1772, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133941

namespace Row133942
local instance : Fact (Nat.Prime 15241) := ⟨Elkies28.K28R008.datum158.prime⟩
noncomputable def split : SplitData 15241 where
  t0 := Elkies28.K28R008.datum158.translatedRoot
  t1 := Elkies28.K28R008.datum159.translatedRoot
  t2 := Elkies28.K28R008.datum160.translatedRoot
  exponent := Elkies28.K28R008.datum158.exponent
  root0 := Elkies28.K28R008.datum158.root
  root1 := Elkies28.K28R008.datum159.root
  root2 := Elkies28.K28R008.datum160.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133942)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1773, by decide⟩ ⟨1774, by decide⟩ ⟨1775, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133942) = [(1773, 2), (1774, 2), (1775, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum158 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum159 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum160 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R008.datum158 (mem008 Elkies28.K28R008.datum158 hm0) ⟨1773, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R008.datum159 (mem008 Elkies28.K28R008.datum159 hm1) ⟨1774, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R008.datum160 (mem008 Elkies28.K28R008.datum160 hm2) ⟨1775, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133942

namespace Row133943
local instance : Fact (Nat.Prime 15307) := ⟨Elkies28.K28R008.datum164.prime⟩
noncomputable def split : SplitData 15307 where
  t0 := Elkies28.K28R008.datum164.translatedRoot
  t1 := Elkies28.K28R008.datum165.translatedRoot
  t2 := Elkies28.K28R008.datum166.translatedRoot
  exponent := Elkies28.K28R008.datum164.exponent
  root0 := Elkies28.K28R008.datum164.root
  root1 := Elkies28.K28R008.datum165.root
  root2 := Elkies28.K28R008.datum166.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133943)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1779, by decide⟩ ⟨1780, by decide⟩ ⟨1781, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133943) = [(1779, 2), (1780, 2), (1781, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum164 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum165 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum166 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R008.datum164 (mem008 Elkies28.K28R008.datum164 hm0) ⟨1779, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R008.datum165 (mem008 Elkies28.K28R008.datum165 hm1) ⟨1780, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R008.datum166 (mem008 Elkies28.K28R008.datum166 hm2) ⟨1781, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133943

namespace Row133944
local instance : Fact (Nat.Prime 15319) := ⟨Elkies28.K28R008.datum167.prime⟩
noncomputable def split : SplitData 15319 where
  t0 := Elkies28.K28R008.datum167.translatedRoot
  t1 := Elkies28.K28R008.datum168.translatedRoot
  t2 := Elkies28.K28R008.datum169.translatedRoot
  exponent := Elkies28.K28R008.datum167.exponent
  root0 := Elkies28.K28R008.datum167.root
  root1 := Elkies28.K28R008.datum168.root
  root2 := Elkies28.K28R008.datum169.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133944)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1782, by decide⟩ ⟨1783, by decide⟩ ⟨1784, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133944) = [(1782, 2), (1783, 2), (1784, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum167 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum168 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum169 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R008.datum167 (mem008 Elkies28.K28R008.datum167 hm0) ⟨1782, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R008.datum168 (mem008 Elkies28.K28R008.datum168 hm1) ⟨1783, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R008.datum169 (mem008 Elkies28.K28R008.datum169 hm2) ⟨1784, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133944

def part000 : List (Fin 149155) := [rowFin 133845, rowFin 133846, rowFin 133847, rowFin 133848, rowFin 133849, rowFin 133850, rowFin 133851, rowFin 133852, rowFin 133853, rowFin 133854]

def part001 : List (Fin 149155) := [rowFin 133855, rowFin 133856, rowFin 133857, rowFin 133858, rowFin 133859, rowFin 133860, rowFin 133861, rowFin 133862, rowFin 133863, rowFin 133864]

def part002 : List (Fin 149155) := [rowFin 133865, rowFin 133866, rowFin 133867, rowFin 133868, rowFin 133869, rowFin 133870, rowFin 133871, rowFin 133872, rowFin 133873, rowFin 133874]

def part003 : List (Fin 149155) := [rowFin 133875, rowFin 133876, rowFin 133877, rowFin 133878, rowFin 133879, rowFin 133880, rowFin 133881, rowFin 133882, rowFin 133883, rowFin 133884]

def part004 : List (Fin 149155) := [rowFin 133885, rowFin 133886, rowFin 133887, rowFin 133888, rowFin 133889, rowFin 133890, rowFin 133891, rowFin 133892, rowFin 133893, rowFin 133894]

def part005 : List (Fin 149155) := [rowFin 133895, rowFin 133896, rowFin 133897, rowFin 133898, rowFin 133899, rowFin 133900, rowFin 133901, rowFin 133902, rowFin 133903, rowFin 133904]

def part006 : List (Fin 149155) := [rowFin 133905, rowFin 133906, rowFin 133907, rowFin 133908, rowFin 133909, rowFin 133910, rowFin 133911, rowFin 133912, rowFin 133913, rowFin 133914]

def part007 : List (Fin 149155) := [rowFin 133915, rowFin 133916, rowFin 133917, rowFin 133918, rowFin 133919, rowFin 133920, rowFin 133921, rowFin 133922, rowFin 133923, rowFin 133924]

def part008 : List (Fin 149155) := [rowFin 133925, rowFin 133926, rowFin 133927, rowFin 133928, rowFin 133929, rowFin 133930, rowFin 133931, rowFin 133932, rowFin 133933, rowFin 133934]

def part009 : List (Fin 149155) := [rowFin 133935, rowFin 133936, rowFin 133937, rowFin 133938, rowFin 133939, rowFin 133940, rowFin 133941, rowFin 133942, rowFin 133943, rowFin 133944]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row133845.done (And.intro Row133846.done (And.intro Row133847.done (And.intro Row133848.done (And.intro Row133849.done (And.intro Row133850.done (And.intro Row133851.done (And.intro Row133852.done (And.intro Row133853.done (Row133854.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row133855.done (And.intro Row133856.done (And.intro Row133857.done (And.intro Row133858.done (And.intro Row133859.done (And.intro Row133860.done (And.intro Row133861.done (And.intro Row133862.done (And.intro Row133863.done (Row133864.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row133865.done (And.intro Row133866.done (And.intro Row133867.done (And.intro Row133868.done (And.intro Row133869.done (And.intro Row133870.done (And.intro Row133871.done (And.intro Row133872.done (And.intro Row133873.done (Row133874.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row133875.done (And.intro Row133876.done (And.intro Row133877.done (And.intro Row133878.done (And.intro Row133879.done (And.intro Row133880.done (And.intro Row133881.done (And.intro Row133882.done (And.intro Row133883.done (Row133884.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row133885.done (And.intro Row133886.done (And.intro Row133887.done (And.intro Row133888.done (And.intro Row133889.done (And.intro Row133890.done (And.intro Row133891.done (And.intro Row133892.done (And.intro Row133893.done (Row133894.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row133895.done (And.intro Row133896.done (And.intro Row133897.done (And.intro Row133898.done (And.intro Row133899.done (And.intro Row133900.done (And.intro Row133901.done (And.intro Row133902.done (And.intro Row133903.done (Row133904.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row133905.done (And.intro Row133906.done (And.intro Row133907.done (And.intro Row133908.done (And.intro Row133909.done (And.intro Row133910.done (And.intro Row133911.done (And.intro Row133912.done (And.intro Row133913.done (Row133914.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row133915.done (And.intro Row133916.done (And.intro Row133917.done (And.intro Row133918.done (And.intro Row133919.done (And.intro Row133920.done (And.intro Row133921.done (And.intro Row133922.done (And.intro Row133923.done (Row133924.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row133925.done (And.intro Row133926.done (And.intro Row133927.done (And.intro Row133928.done (And.intro Row133929.done (And.intro Row133930.done (And.intro Row133931.done (And.intro Row133932.done (And.intro Row133933.done (Row133934.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row133935.done (And.intro Row133936.done (And.intro Row133937.done (And.intro Row133938.done (And.intro Row133939.done (And.intro Row133940.done (And.intro Row133941.done (And.intro Row133942.done (And.intro Row133943.done (Row133944.done)))))))))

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
end Elkies28.ScalarShards.G002
