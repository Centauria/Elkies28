import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Z033
import roots.K28Z034

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G137
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem407 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C407.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N006.rawData,
    Elkies28.K28T00N050.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr h))))))))))))

private lemma mem408 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C408.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N006.rawData,
    Elkies28.K28T00N051.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))))))))))))))

private lemma mem409 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C409.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N006.rawData,
    Elkies28.K28T00N051.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))

namespace Row147248
local instance : Fact (Nat.Prime 1041149) := ⟨Elkies28.K28Z033.datum989.prime⟩
noncomputable def split : SplitData 1041149 where
  t0 := Elkies28.K28Z033.datum989.translatedRoot
  t1 := Elkies28.K28Z033.datum990.translatedRoot
  t2 := Elkies28.K28Z033.datum991.translatedRoot
  exponent := Elkies28.K28Z033.datum989.exponent
  root0 := Elkies28.K28Z033.datum989.root
  root1 := Elkies28.K28Z033.datum990.root
  root2 := Elkies28.K28Z033.datum991.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147248)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81406, by decide⟩ ⟨81407, by decide⟩ ⟨81408, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147248) = [(81406, 2), (81407, 2), (81408, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum989 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum990 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum991 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum989 (mem407 Elkies28.K28Z033.datum989 hm0) ⟨81406, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum990 (mem407 Elkies28.K28Z033.datum990 hm1) ⟨81407, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum991 (mem407 Elkies28.K28Z033.datum991 hm2) ⟨81408, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147248

namespace Row147249
local instance : Fact (Nat.Prime 1041167) := ⟨Elkies28.K28Z033.datum993.prime⟩
noncomputable def split : SplitData 1041167 where
  t0 := Elkies28.K28Z033.datum993.translatedRoot
  t1 := Elkies28.K28Z033.datum994.translatedRoot
  t2 := Elkies28.K28Z033.datum995.translatedRoot
  exponent := Elkies28.K28Z033.datum993.exponent
  root0 := Elkies28.K28Z033.datum993.root
  root1 := Elkies28.K28Z033.datum994.root
  root2 := Elkies28.K28Z033.datum995.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147249)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81410, by decide⟩ ⟨81411, by decide⟩ ⟨81412, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147249) = [(81410, 2), (81411, 2), (81412, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum993 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum994 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum995 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum993 (mem407 Elkies28.K28Z033.datum993 hm0) ⟨81410, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum994 (mem407 Elkies28.K28Z033.datum994 hm1) ⟨81411, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum995 (mem407 Elkies28.K28Z033.datum995 hm2) ⟨81412, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147249

namespace Row147250
local instance : Fact (Nat.Prime 1041283) := ⟨Elkies28.K28Z033.datum998.prime⟩
noncomputable def split : SplitData 1041283 where
  t0 := Elkies28.K28Z033.datum998.translatedRoot
  t1 := Elkies28.K28Z033.datum999.translatedRoot
  t2 := Elkies28.K28Z034.datum000.translatedRoot
  exponent := Elkies28.K28Z033.datum998.exponent
  root0 := Elkies28.K28Z033.datum998.root
  root1 := Elkies28.K28Z033.datum999.root
  root2 := Elkies28.K28Z034.datum000.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147250)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81415, by decide⟩ ⟨81416, by decide⟩ ⟨81417, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147250) = [(81415, 2), (81416, 2), (81417, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum998 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum999 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum000 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum998 (mem407 Elkies28.K28Z033.datum998 hm0) ⟨81415, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum999 (mem407 Elkies28.K28Z033.datum999 hm1) ⟨81416, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum000 (mem407 Elkies28.K28Z034.datum000 hm2) ⟨81417, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147250

namespace Row147251
local instance : Fact (Nat.Prime 1041311) := ⟨Elkies28.K28Z034.datum002.prime⟩
noncomputable def split : SplitData 1041311 where
  t0 := Elkies28.K28Z034.datum002.translatedRoot
  t1 := Elkies28.K28Z034.datum003.translatedRoot
  t2 := Elkies28.K28Z034.datum004.translatedRoot
  exponent := Elkies28.K28Z034.datum002.exponent
  root0 := Elkies28.K28Z034.datum002.root
  root1 := Elkies28.K28Z034.datum003.root
  root2 := Elkies28.K28Z034.datum004.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147251)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81419, by decide⟩ ⟨81420, by decide⟩ ⟨81421, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147251) = [(81419, 2), (81420, 2), (81421, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum002 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum003 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum004 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum002 (mem407 Elkies28.K28Z034.datum002 hm0) ⟨81419, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum003 (mem407 Elkies28.K28Z034.datum003 hm1) ⟨81420, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum004 (mem407 Elkies28.K28Z034.datum004 hm2) ⟨81421, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147251

namespace Row147252
local instance : Fact (Nat.Prime 1041317) := ⟨Elkies28.K28Z034.datum005.prime⟩
noncomputable def split : SplitData 1041317 where
  t0 := Elkies28.K28Z034.datum005.translatedRoot
  t1 := Elkies28.K28Z034.datum006.translatedRoot
  t2 := Elkies28.K28Z034.datum007.translatedRoot
  exponent := Elkies28.K28Z034.datum005.exponent
  root0 := Elkies28.K28Z034.datum005.root
  root1 := Elkies28.K28Z034.datum006.root
  root2 := Elkies28.K28Z034.datum007.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147252)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81422, by decide⟩ ⟨81423, by decide⟩ ⟨81424, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147252) = [(81422, 2), (81423, 2), (81424, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum005 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum006 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum007 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum005 (mem407 Elkies28.K28Z034.datum005 hm0) ⟨81422, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum006 (mem407 Elkies28.K28Z034.datum006 hm1) ⟨81423, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum007 (mem407 Elkies28.K28Z034.datum007 hm2) ⟨81424, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147252

namespace Row147253
local instance : Fact (Nat.Prime 1041373) := ⟨Elkies28.K28Z034.datum009.prime⟩
noncomputable def split : SplitData 1041373 where
  t0 := Elkies28.K28Z034.datum009.translatedRoot
  t1 := Elkies28.K28Z034.datum010.translatedRoot
  t2 := Elkies28.K28Z034.datum011.translatedRoot
  exponent := Elkies28.K28Z034.datum009.exponent
  root0 := Elkies28.K28Z034.datum009.root
  root1 := Elkies28.K28Z034.datum010.root
  root2 := Elkies28.K28Z034.datum011.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147253)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81426, by decide⟩ ⟨81427, by decide⟩ ⟨81428, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147253) = [(81426, 2), (81427, 2), (81428, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum009 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum010 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum011 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum009 (mem407 Elkies28.K28Z034.datum009 hm0) ⟨81426, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum010 (mem407 Elkies28.K28Z034.datum010 hm1) ⟨81427, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum011 (mem407 Elkies28.K28Z034.datum011 hm2) ⟨81428, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147253

namespace Row147254
local instance : Fact (Nat.Prime 1041449) := ⟨Elkies28.K28Z034.datum012.prime⟩
noncomputable def split : SplitData 1041449 where
  t0 := Elkies28.K28Z034.datum012.translatedRoot
  t1 := Elkies28.K28Z034.datum013.translatedRoot
  t2 := Elkies28.K28Z034.datum014.translatedRoot
  exponent := Elkies28.K28Z034.datum012.exponent
  root0 := Elkies28.K28Z034.datum012.root
  root1 := Elkies28.K28Z034.datum013.root
  root2 := Elkies28.K28Z034.datum014.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147254)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81429, by decide⟩ ⟨81430, by decide⟩ ⟨81431, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147254) = [(81429, 2), (81430, 2), (81431, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum012 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum013 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum014 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum012 (mem407 Elkies28.K28Z034.datum012 hm0) ⟨81429, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum013 (mem407 Elkies28.K28Z034.datum013 hm1) ⟨81430, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum014 (mem407 Elkies28.K28Z034.datum014 hm2) ⟨81431, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147254

namespace Row147255
local instance : Fact (Nat.Prime 1041461) := ⟨Elkies28.K28Z034.datum015.prime⟩
noncomputable def split : SplitData 1041461 where
  t0 := Elkies28.K28Z034.datum015.translatedRoot
  t1 := Elkies28.K28Z034.datum016.translatedRoot
  t2 := Elkies28.K28Z034.datum017.translatedRoot
  exponent := Elkies28.K28Z034.datum015.exponent
  root0 := Elkies28.K28Z034.datum015.root
  root1 := Elkies28.K28Z034.datum016.root
  root2 := Elkies28.K28Z034.datum017.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147255)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81432, by decide⟩ ⟨81433, by decide⟩ ⟨81434, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147255) = [(81432, 2), (81433, 2), (81434, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum015 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum016 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum017 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum015 (mem407 Elkies28.K28Z034.datum015 hm0) ⟨81432, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum016 (mem407 Elkies28.K28Z034.datum016 hm1) ⟨81433, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum017 (mem407 Elkies28.K28Z034.datum017 hm2) ⟨81434, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147255

namespace Row147256
local instance : Fact (Nat.Prime 1041511) := ⟨Elkies28.K28Z034.datum019.prime⟩
noncomputable def split : SplitData 1041511 where
  t0 := Elkies28.K28Z034.datum019.translatedRoot
  t1 := Elkies28.K28Z034.datum020.translatedRoot
  t2 := Elkies28.K28Z034.datum021.translatedRoot
  exponent := Elkies28.K28Z034.datum019.exponent
  root0 := Elkies28.K28Z034.datum019.root
  root1 := Elkies28.K28Z034.datum020.root
  root2 := Elkies28.K28Z034.datum021.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147256)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81436, by decide⟩ ⟨81437, by decide⟩ ⟨81438, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147256) = [(81436, 2), (81437, 2), (81438, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum019 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum020 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum021 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum019 (mem407 Elkies28.K28Z034.datum019 hm0) ⟨81436, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum020 (mem407 Elkies28.K28Z034.datum020 hm1) ⟨81437, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum021 (mem407 Elkies28.K28Z034.datum021 hm2) ⟨81438, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147256

namespace Row147257
local instance : Fact (Nat.Prime 1041517) := ⟨Elkies28.K28Z034.datum022.prime⟩
noncomputable def split : SplitData 1041517 where
  t0 := Elkies28.K28Z034.datum022.translatedRoot
  t1 := Elkies28.K28Z034.datum023.translatedRoot
  t2 := Elkies28.K28Z034.datum024.translatedRoot
  exponent := Elkies28.K28Z034.datum022.exponent
  root0 := Elkies28.K28Z034.datum022.root
  root1 := Elkies28.K28Z034.datum023.root
  root2 := Elkies28.K28Z034.datum024.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147257)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81439, by decide⟩ ⟨81440, by decide⟩ ⟨81441, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147257) = [(81439, 2), (81440, 2), (81441, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum022 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum023 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum024 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum022 (mem407 Elkies28.K28Z034.datum022 hm0) ⟨81439, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum023 (mem407 Elkies28.K28Z034.datum023 hm1) ⟨81440, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum024 (mem407 Elkies28.K28Z034.datum024 hm2) ⟨81441, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147257

namespace Row147258
local instance : Fact (Nat.Prime 1041571) := ⟨Elkies28.K28Z034.datum027.prime⟩
noncomputable def split : SplitData 1041571 where
  t0 := Elkies28.K28Z034.datum027.translatedRoot
  t1 := Elkies28.K28Z034.datum028.translatedRoot
  t2 := Elkies28.K28Z034.datum029.translatedRoot
  exponent := Elkies28.K28Z034.datum027.exponent
  root0 := Elkies28.K28Z034.datum027.root
  root1 := Elkies28.K28Z034.datum028.root
  root2 := Elkies28.K28Z034.datum029.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147258)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81444, by decide⟩ ⟨81445, by decide⟩ ⟨81446, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147258) = [(81444, 2), (81445, 2), (81446, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum027 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum028 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum029 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum027 (mem407 Elkies28.K28Z034.datum027 hm0) ⟨81444, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum028 (mem407 Elkies28.K28Z034.datum028 hm1) ⟨81445, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum029 (mem407 Elkies28.K28Z034.datum029 hm2) ⟨81446, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147258

namespace Row147259
local instance : Fact (Nat.Prime 1041671) := ⟨Elkies28.K28Z034.datum033.prime⟩
noncomputable def split : SplitData 1041671 where
  t0 := Elkies28.K28Z034.datum033.translatedRoot
  t1 := Elkies28.K28Z034.datum034.translatedRoot
  t2 := Elkies28.K28Z034.datum035.translatedRoot
  exponent := Elkies28.K28Z034.datum033.exponent
  root0 := Elkies28.K28Z034.datum033.root
  root1 := Elkies28.K28Z034.datum034.root
  root2 := Elkies28.K28Z034.datum035.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147259)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81450, by decide⟩ ⟨81451, by decide⟩ ⟨81452, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147259) = [(81450, 2), (81451, 2), (81452, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum033 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum034 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum035 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum033 (mem407 Elkies28.K28Z034.datum033 hm0) ⟨81450, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum034 (mem407 Elkies28.K28Z034.datum034 hm1) ⟨81451, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum035 (mem407 Elkies28.K28Z034.datum035 hm2) ⟨81452, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147259

namespace Row147260
local instance : Fact (Nat.Prime 1041673) := ⟨Elkies28.K28Z034.datum036.prime⟩
noncomputable def split : SplitData 1041673 where
  t0 := Elkies28.K28Z034.datum036.translatedRoot
  t1 := Elkies28.K28Z034.datum037.translatedRoot
  t2 := Elkies28.K28Z034.datum038.translatedRoot
  exponent := Elkies28.K28Z034.datum036.exponent
  root0 := Elkies28.K28Z034.datum036.root
  root1 := Elkies28.K28Z034.datum037.root
  root2 := Elkies28.K28Z034.datum038.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147260)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81453, by decide⟩ ⟨81454, by decide⟩ ⟨81455, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147260) = [(81453, 2), (81454, 2), (81455, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum036 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum037 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum038 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum036 (mem407 Elkies28.K28Z034.datum036 hm0) ⟨81453, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum037 (mem407 Elkies28.K28Z034.datum037 hm1) ⟨81454, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum038 (mem407 Elkies28.K28Z034.datum038 hm2) ⟨81455, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147260

namespace Row147261
local instance : Fact (Nat.Prime 1041701) := ⟨Elkies28.K28Z034.datum039.prime⟩
noncomputable def split : SplitData 1041701 where
  t0 := Elkies28.K28Z034.datum039.translatedRoot
  t1 := Elkies28.K28Z034.datum040.translatedRoot
  t2 := Elkies28.K28Z034.datum041.translatedRoot
  exponent := Elkies28.K28Z034.datum039.exponent
  root0 := Elkies28.K28Z034.datum039.root
  root1 := Elkies28.K28Z034.datum040.root
  root2 := Elkies28.K28Z034.datum041.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147261)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81456, by decide⟩ ⟨81457, by decide⟩ ⟨81458, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147261) = [(81456, 2), (81457, 2), (81458, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum039 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum040 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum041 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum039 (mem407 Elkies28.K28Z034.datum039 hm0) ⟨81456, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum040 (mem407 Elkies28.K28Z034.datum040 hm1) ⟨81457, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum041 (mem407 Elkies28.K28Z034.datum041 hm2) ⟨81458, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147261

namespace Row147262
local instance : Fact (Nat.Prime 1041857) := ⟨Elkies28.K28Z034.datum048.prime⟩
noncomputable def split : SplitData 1041857 where
  t0 := Elkies28.K28Z034.datum048.translatedRoot
  t1 := Elkies28.K28Z034.datum049.translatedRoot
  t2 := Elkies28.K28Z034.datum050.translatedRoot
  exponent := Elkies28.K28Z034.datum048.exponent
  root0 := Elkies28.K28Z034.datum048.root
  root1 := Elkies28.K28Z034.datum049.root
  root2 := Elkies28.K28Z034.datum050.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147262)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81465, by decide⟩ ⟨81466, by decide⟩ ⟨81467, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147262) = [(81465, 2), (81466, 2), (81467, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum048 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum049 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum050 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum048 (mem407 Elkies28.K28Z034.datum048 hm0) ⟨81465, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum049 (mem407 Elkies28.K28Z034.datum049 hm1) ⟨81466, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum050 (mem407 Elkies28.K28Z034.datum050 hm2) ⟨81467, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147262

namespace Row147263
local instance : Fact (Nat.Prime 1041869) := ⟨Elkies28.K28Z034.datum052.prime⟩
noncomputable def split : SplitData 1041869 where
  t0 := Elkies28.K28Z034.datum052.translatedRoot
  t1 := Elkies28.K28Z034.datum053.translatedRoot
  t2 := Elkies28.K28Z034.datum054.translatedRoot
  exponent := Elkies28.K28Z034.datum052.exponent
  root0 := Elkies28.K28Z034.datum052.root
  root1 := Elkies28.K28Z034.datum053.root
  root2 := Elkies28.K28Z034.datum054.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147263)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81469, by decide⟩ ⟨81470, by decide⟩ ⟨81471, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147263) = [(81469, 2), (81470, 2), (81471, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum052 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum053 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum054 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum052 (mem407 Elkies28.K28Z034.datum052 hm0) ⟨81469, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum053 (mem407 Elkies28.K28Z034.datum053 hm1) ⟨81470, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum054 (mem407 Elkies28.K28Z034.datum054 hm2) ⟨81471, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147263

namespace Row147264
local instance : Fact (Nat.Prime 1041907) := ⟨Elkies28.K28Z034.datum056.prime⟩
noncomputable def split : SplitData 1041907 where
  t0 := Elkies28.K28Z034.datum056.translatedRoot
  t1 := Elkies28.K28Z034.datum057.translatedRoot
  t2 := Elkies28.K28Z034.datum058.translatedRoot
  exponent := Elkies28.K28Z034.datum056.exponent
  root0 := Elkies28.K28Z034.datum056.root
  root1 := Elkies28.K28Z034.datum057.root
  root2 := Elkies28.K28Z034.datum058.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147264)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81473, by decide⟩ ⟨81474, by decide⟩ ⟨81475, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147264) = [(81473, 2), (81474, 2), (81475, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum056 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum057 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum058 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum056 (mem407 Elkies28.K28Z034.datum056 hm0) ⟨81473, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum057 (mem407 Elkies28.K28Z034.datum057 hm1) ⟨81474, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum058 (mem407 Elkies28.K28Z034.datum058 hm2) ⟨81475, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147264

namespace Row147265
local instance : Fact (Nat.Prime 1042039) := ⟨Elkies28.K28Z034.datum064.prime⟩
noncomputable def split : SplitData 1042039 where
  t0 := Elkies28.K28Z034.datum064.translatedRoot
  t1 := Elkies28.K28Z034.datum065.translatedRoot
  t2 := Elkies28.K28Z034.datum066.translatedRoot
  exponent := Elkies28.K28Z034.datum064.exponent
  root0 := Elkies28.K28Z034.datum064.root
  root1 := Elkies28.K28Z034.datum065.root
  root2 := Elkies28.K28Z034.datum066.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147265)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81481, by decide⟩ ⟨81482, by decide⟩ ⟨81483, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147265) = [(81481, 2), (81482, 2), (81483, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum064 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum065 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum066 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum064 (mem407 Elkies28.K28Z034.datum064 hm0) ⟨81481, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum065 (mem407 Elkies28.K28Z034.datum065 hm1) ⟨81482, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum066 (mem407 Elkies28.K28Z034.datum066 hm2) ⟨81483, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147265

namespace Row147266
local instance : Fact (Nat.Prime 1042043) := ⟨Elkies28.K28Z034.datum067.prime⟩
noncomputable def split : SplitData 1042043 where
  t0 := Elkies28.K28Z034.datum067.translatedRoot
  t1 := Elkies28.K28Z034.datum068.translatedRoot
  t2 := Elkies28.K28Z034.datum069.translatedRoot
  exponent := Elkies28.K28Z034.datum067.exponent
  root0 := Elkies28.K28Z034.datum067.root
  root1 := Elkies28.K28Z034.datum068.root
  root2 := Elkies28.K28Z034.datum069.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147266)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81484, by decide⟩ ⟨81485, by decide⟩ ⟨81486, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147266) = [(81484, 2), (81485, 2), (81486, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum067 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum068 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum069 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum067 (mem407 Elkies28.K28Z034.datum067 hm0) ⟨81484, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum068 (mem407 Elkies28.K28Z034.datum068 hm1) ⟨81485, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum069 (mem407 Elkies28.K28Z034.datum069 hm2) ⟨81486, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147266

namespace Row147267
local instance : Fact (Nat.Prime 1042187) := ⟨Elkies28.K28Z034.datum077.prime⟩
noncomputable def split : SplitData 1042187 where
  t0 := Elkies28.K28Z034.datum077.translatedRoot
  t1 := Elkies28.K28Z034.datum078.translatedRoot
  t2 := Elkies28.K28Z034.datum079.translatedRoot
  exponent := Elkies28.K28Z034.datum077.exponent
  root0 := Elkies28.K28Z034.datum077.root
  root1 := Elkies28.K28Z034.datum078.root
  root2 := Elkies28.K28Z034.datum079.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147267)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81494, by decide⟩ ⟨81495, by decide⟩ ⟨81496, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147267) = [(81494, 2), (81495, 2), (81496, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum077 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum078 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum079 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum077 (mem407 Elkies28.K28Z034.datum077 hm0) ⟨81494, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum078 (mem407 Elkies28.K28Z034.datum078 hm1) ⟨81495, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum079 (mem407 Elkies28.K28Z034.datum079 hm2) ⟨81496, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147267

namespace Row147268
local instance : Fact (Nat.Prime 1042193) := ⟨Elkies28.K28Z034.datum080.prime⟩
noncomputable def split : SplitData 1042193 where
  t0 := Elkies28.K28Z034.datum080.translatedRoot
  t1 := Elkies28.K28Z034.datum081.translatedRoot
  t2 := Elkies28.K28Z034.datum082.translatedRoot
  exponent := Elkies28.K28Z034.datum080.exponent
  root0 := Elkies28.K28Z034.datum080.root
  root1 := Elkies28.K28Z034.datum081.root
  root2 := Elkies28.K28Z034.datum082.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147268)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81497, by decide⟩ ⟨81498, by decide⟩ ⟨81499, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147268) = [(81497, 2), (81498, 2), (81499, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum080 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum081 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum082 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum080 (mem407 Elkies28.K28Z034.datum080 hm0) ⟨81497, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum081 (mem407 Elkies28.K28Z034.datum081 hm1) ⟨81498, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum082 (mem407 Elkies28.K28Z034.datum082 hm2) ⟨81499, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147268

namespace Row147269
local instance : Fact (Nat.Prime 1042243) := ⟨Elkies28.K28Z034.datum084.prime⟩
noncomputable def split : SplitData 1042243 where
  t0 := Elkies28.K28Z034.datum084.translatedRoot
  t1 := Elkies28.K28Z034.datum085.translatedRoot
  t2 := Elkies28.K28Z034.datum086.translatedRoot
  exponent := Elkies28.K28Z034.datum084.exponent
  root0 := Elkies28.K28Z034.datum084.root
  root1 := Elkies28.K28Z034.datum085.root
  root2 := Elkies28.K28Z034.datum086.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147269)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81501, by decide⟩ ⟨81502, by decide⟩ ⟨81503, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147269) = [(81501, 2), (81502, 2), (81503, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum084 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum085 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum086 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum084 (mem407 Elkies28.K28Z034.datum084 hm0) ⟨81501, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum085 (mem407 Elkies28.K28Z034.datum085 hm1) ⟨81502, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum086 (mem407 Elkies28.K28Z034.datum086 hm2) ⟨81503, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147269

namespace Row147270
local instance : Fact (Nat.Prime 1042373) := ⟨Elkies28.K28Z034.datum093.prime⟩
noncomputable def split : SplitData 1042373 where
  t0 := Elkies28.K28Z034.datum093.translatedRoot
  t1 := Elkies28.K28Z034.datum094.translatedRoot
  t2 := Elkies28.K28Z034.datum095.translatedRoot
  exponent := Elkies28.K28Z034.datum093.exponent
  root0 := Elkies28.K28Z034.datum093.root
  root1 := Elkies28.K28Z034.datum094.root
  root2 := Elkies28.K28Z034.datum095.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147270)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81510, by decide⟩ ⟨81511, by decide⟩ ⟨81512, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147270) = [(81510, 2), (81511, 2), (81512, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum093 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum094 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum095 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum093 (mem407 Elkies28.K28Z034.datum093 hm0) ⟨81510, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum094 (mem407 Elkies28.K28Z034.datum094 hm1) ⟨81511, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum095 (mem407 Elkies28.K28Z034.datum095 hm2) ⟨81512, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147270

namespace Row147271
local instance : Fact (Nat.Prime 1042399) := ⟨Elkies28.K28Z034.datum097.prime⟩
noncomputable def split : SplitData 1042399 where
  t0 := Elkies28.K28Z034.datum097.translatedRoot
  t1 := Elkies28.K28Z034.datum098.translatedRoot
  t2 := Elkies28.K28Z034.datum099.translatedRoot
  exponent := Elkies28.K28Z034.datum097.exponent
  root0 := Elkies28.K28Z034.datum097.root
  root1 := Elkies28.K28Z034.datum098.root
  root2 := Elkies28.K28Z034.datum099.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147271)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81514, by decide⟩ ⟨81515, by decide⟩ ⟨81516, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147271) = [(81514, 2), (81515, 2), (81516, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum097 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum098 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum099 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum097 (mem407 Elkies28.K28Z034.datum097 hm0) ⟨81514, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum098 (mem407 Elkies28.K28Z034.datum098 hm1) ⟨81515, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum099 (mem407 Elkies28.K28Z034.datum099 hm2) ⟨81516, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147271

namespace Row147272
local instance : Fact (Nat.Prime 1042577) := ⟨Elkies28.K28Z034.datum106.prime⟩
noncomputable def split : SplitData 1042577 where
  t0 := Elkies28.K28Z034.datum106.translatedRoot
  t1 := Elkies28.K28Z034.datum107.translatedRoot
  t2 := Elkies28.K28Z034.datum108.translatedRoot
  exponent := Elkies28.K28Z034.datum106.exponent
  root0 := Elkies28.K28Z034.datum106.root
  root1 := Elkies28.K28Z034.datum107.root
  root2 := Elkies28.K28Z034.datum108.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147272)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81523, by decide⟩ ⟨81524, by decide⟩ ⟨81525, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147272) = [(81523, 2), (81524, 2), (81525, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum106 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum107 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum108 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum106 (mem407 Elkies28.K28Z034.datum106 hm0) ⟨81523, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum107 (mem407 Elkies28.K28Z034.datum107 hm1) ⟨81524, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum108 (mem407 Elkies28.K28Z034.datum108 hm2) ⟨81525, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147272

namespace Row147273
local instance : Fact (Nat.Prime 1042597) := ⟨Elkies28.K28Z034.datum109.prime⟩
noncomputable def split : SplitData 1042597 where
  t0 := Elkies28.K28Z034.datum109.translatedRoot
  t1 := Elkies28.K28Z034.datum110.translatedRoot
  t2 := Elkies28.K28Z034.datum111.translatedRoot
  exponent := Elkies28.K28Z034.datum109.exponent
  root0 := Elkies28.K28Z034.datum109.root
  root1 := Elkies28.K28Z034.datum110.root
  root2 := Elkies28.K28Z034.datum111.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147273)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81526, by decide⟩ ⟨81527, by decide⟩ ⟨81528, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147273) = [(81526, 2), (81527, 2), (81528, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum109 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum110 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum111 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum109 (mem407 Elkies28.K28Z034.datum109 hm0) ⟨81526, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum110 (mem407 Elkies28.K28Z034.datum110 hm1) ⟨81527, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum111 (mem407 Elkies28.K28Z034.datum111 hm2) ⟨81528, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147273

namespace Row147274
local instance : Fact (Nat.Prime 1042703) := ⟨Elkies28.K28Z034.datum120.prime⟩
noncomputable def split : SplitData 1042703 where
  t0 := Elkies28.K28Z034.datum120.translatedRoot
  t1 := Elkies28.K28Z034.datum121.translatedRoot
  t2 := Elkies28.K28Z034.datum122.translatedRoot
  exponent := Elkies28.K28Z034.datum120.exponent
  root0 := Elkies28.K28Z034.datum120.root
  root1 := Elkies28.K28Z034.datum121.root
  root2 := Elkies28.K28Z034.datum122.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147274)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81537, by decide⟩ ⟨81538, by decide⟩ ⟨81539, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147274) = [(81537, 2), (81538, 2), (81539, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum120 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum121 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum122 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum120 (mem407 Elkies28.K28Z034.datum120 hm0) ⟨81537, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum121 (mem407 Elkies28.K28Z034.datum121 hm1) ⟨81538, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum122 (mem407 Elkies28.K28Z034.datum122 hm2) ⟨81539, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147274

namespace Row147275
local instance : Fact (Nat.Prime 1043177) := ⟨Elkies28.K28Z034.datum139.prime⟩
noncomputable def split : SplitData 1043177 where
  t0 := Elkies28.K28Z034.datum139.translatedRoot
  t1 := Elkies28.K28Z034.datum140.translatedRoot
  t2 := Elkies28.K28Z034.datum141.translatedRoot
  exponent := Elkies28.K28Z034.datum139.exponent
  root0 := Elkies28.K28Z034.datum139.root
  root1 := Elkies28.K28Z034.datum140.root
  root2 := Elkies28.K28Z034.datum141.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147275)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81556, by decide⟩ ⟨81557, by decide⟩ ⟨81558, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147275) = [(81556, 2), (81557, 2), (81558, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum139 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum140 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum141 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum139 (mem407 Elkies28.K28Z034.datum139 hm0) ⟨81556, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum140 (mem407 Elkies28.K28Z034.datum140 hm1) ⟨81557, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum141 (mem407 Elkies28.K28Z034.datum141 hm2) ⟨81558, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147275

namespace Row147276
local instance : Fact (Nat.Prime 1043191) := ⟨Elkies28.K28Z034.datum142.prime⟩
noncomputable def split : SplitData 1043191 where
  t0 := Elkies28.K28Z034.datum142.translatedRoot
  t1 := Elkies28.K28Z034.datum143.translatedRoot
  t2 := Elkies28.K28Z034.datum144.translatedRoot
  exponent := Elkies28.K28Z034.datum142.exponent
  root0 := Elkies28.K28Z034.datum142.root
  root1 := Elkies28.K28Z034.datum143.root
  root2 := Elkies28.K28Z034.datum144.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147276)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81559, by decide⟩ ⟨81560, by decide⟩ ⟨81561, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147276) = [(81559, 2), (81560, 2), (81561, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum142 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum143 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum144 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum142 (mem407 Elkies28.K28Z034.datum142 hm0) ⟨81559, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum143 (mem407 Elkies28.K28Z034.datum143 hm1) ⟨81560, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum144 (mem407 Elkies28.K28Z034.datum144 hm2) ⟨81561, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147276

namespace Row147277
local instance : Fact (Nat.Prime 1043221) := ⟨Elkies28.K28Z034.datum148.prime⟩
noncomputable def split : SplitData 1043221 where
  t0 := Elkies28.K28Z034.datum148.translatedRoot
  t1 := Elkies28.K28Z034.datum149.translatedRoot
  t2 := Elkies28.K28Z034.datum150.translatedRoot
  exponent := Elkies28.K28Z034.datum148.exponent
  root0 := Elkies28.K28Z034.datum148.root
  root1 := Elkies28.K28Z034.datum149.root
  root2 := Elkies28.K28Z034.datum150.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147277)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81565, by decide⟩ ⟨81566, by decide⟩ ⟨81567, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147277) = [(81565, 2), (81566, 2), (81567, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum148 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum149 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum150 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum148 (mem407 Elkies28.K28Z034.datum148 hm0) ⟨81565, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum149 (mem407 Elkies28.K28Z034.datum149 hm1) ⟨81566, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum150 (mem407 Elkies28.K28Z034.datum150 hm2) ⟨81567, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147277

namespace Row147278
local instance : Fact (Nat.Prime 1043311) := ⟨Elkies28.K28Z034.datum155.prime⟩
noncomputable def split : SplitData 1043311 where
  t0 := Elkies28.K28Z034.datum155.translatedRoot
  t1 := Elkies28.K28Z034.datum156.translatedRoot
  t2 := Elkies28.K28Z034.datum157.translatedRoot
  exponent := Elkies28.K28Z034.datum155.exponent
  root0 := Elkies28.K28Z034.datum155.root
  root1 := Elkies28.K28Z034.datum156.root
  root2 := Elkies28.K28Z034.datum157.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147278)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81572, by decide⟩ ⟨81573, by decide⟩ ⟨81574, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147278) = [(81572, 2), (81573, 2), (81574, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum155 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum156 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum157 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum155 (mem407 Elkies28.K28Z034.datum155 hm0) ⟨81572, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum156 (mem407 Elkies28.K28Z034.datum156 hm1) ⟨81573, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum157 (mem407 Elkies28.K28Z034.datum157 hm2) ⟨81574, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147278

namespace Row147279
local instance : Fact (Nat.Prime 1043323) := ⟨Elkies28.K28Z034.datum158.prime⟩
noncomputable def split : SplitData 1043323 where
  t0 := Elkies28.K28Z034.datum158.translatedRoot
  t1 := Elkies28.K28Z034.datum159.translatedRoot
  t2 := Elkies28.K28Z034.datum160.translatedRoot
  exponent := Elkies28.K28Z034.datum158.exponent
  root0 := Elkies28.K28Z034.datum158.root
  root1 := Elkies28.K28Z034.datum159.root
  root2 := Elkies28.K28Z034.datum160.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147279)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81575, by decide⟩ ⟨81576, by decide⟩ ⟨81577, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147279) = [(81575, 2), (81576, 2), (81577, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum158 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum159 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum160 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum158 (mem407 Elkies28.K28Z034.datum158 hm0) ⟨81575, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum159 (mem407 Elkies28.K28Z034.datum159 hm1) ⟨81576, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum160 (mem407 Elkies28.K28Z034.datum160 hm2) ⟨81577, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147279

namespace Row147280
local instance : Fact (Nat.Prime 1043467) := ⟨Elkies28.K28Z034.datum165.prime⟩
noncomputable def split : SplitData 1043467 where
  t0 := Elkies28.K28Z034.datum165.translatedRoot
  t1 := Elkies28.K28Z034.datum166.translatedRoot
  t2 := Elkies28.K28Z034.datum167.translatedRoot
  exponent := Elkies28.K28Z034.datum165.exponent
  root0 := Elkies28.K28Z034.datum165.root
  root1 := Elkies28.K28Z034.datum166.root
  root2 := Elkies28.K28Z034.datum167.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147280)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81582, by decide⟩ ⟨81583, by decide⟩ ⟨81584, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147280) = [(81582, 2), (81583, 2), (81584, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum165 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum166 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum167 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum165 (mem407 Elkies28.K28Z034.datum165 hm0) ⟨81582, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum166 (mem407 Elkies28.K28Z034.datum166 hm1) ⟨81583, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum167 (mem407 Elkies28.K28Z034.datum167 hm2) ⟨81584, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147280

namespace Row147281
local instance : Fact (Nat.Prime 1043587) := ⟨Elkies28.K28Z034.datum171.prime⟩
noncomputable def split : SplitData 1043587 where
  t0 := Elkies28.K28Z034.datum171.translatedRoot
  t1 := Elkies28.K28Z034.datum172.translatedRoot
  t2 := Elkies28.K28Z034.datum173.translatedRoot
  exponent := Elkies28.K28Z034.datum171.exponent
  root0 := Elkies28.K28Z034.datum171.root
  root1 := Elkies28.K28Z034.datum172.root
  root2 := Elkies28.K28Z034.datum173.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147281)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81588, by decide⟩ ⟨81589, by decide⟩ ⟨81590, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147281) = [(81588, 2), (81589, 2), (81590, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum171 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum172 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum173 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum171 (mem407 Elkies28.K28Z034.datum171 hm0) ⟨81588, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum172 (mem407 Elkies28.K28Z034.datum172 hm1) ⟨81589, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum173 (mem407 Elkies28.K28Z034.datum173 hm2) ⟨81590, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147281

namespace Row147282
local instance : Fact (Nat.Prime 1043701) := ⟨Elkies28.K28Z034.datum181.prime⟩
noncomputable def split : SplitData 1043701 where
  t0 := Elkies28.K28Z034.datum181.translatedRoot
  t1 := Elkies28.K28Z034.datum182.translatedRoot
  t2 := Elkies28.K28Z034.datum183.translatedRoot
  exponent := Elkies28.K28Z034.datum181.exponent
  root0 := Elkies28.K28Z034.datum181.root
  root1 := Elkies28.K28Z034.datum182.root
  root2 := Elkies28.K28Z034.datum183.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147282)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81598, by decide⟩ ⟨81599, by decide⟩ ⟨81600, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147282) = [(81598, 2), (81599, 2), (81600, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum181 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum182 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum183 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum181 (mem407 Elkies28.K28Z034.datum181 hm0) ⟨81598, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum182 (mem407 Elkies28.K28Z034.datum182 hm1) ⟨81599, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum183 (mem408 Elkies28.K28Z034.datum183 hm2) ⟨81600, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147282

namespace Row147283
local instance : Fact (Nat.Prime 1043723) := ⟨Elkies28.K28Z034.datum184.prime⟩
noncomputable def split : SplitData 1043723 where
  t0 := Elkies28.K28Z034.datum184.translatedRoot
  t1 := Elkies28.K28Z034.datum185.translatedRoot
  t2 := Elkies28.K28Z034.datum186.translatedRoot
  exponent := Elkies28.K28Z034.datum184.exponent
  root0 := Elkies28.K28Z034.datum184.root
  root1 := Elkies28.K28Z034.datum185.root
  root2 := Elkies28.K28Z034.datum186.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147283)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81601, by decide⟩ ⟨81602, by decide⟩ ⟨81603, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147283) = [(81601, 2), (81602, 2), (81603, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum184 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum185 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum186 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum184 (mem408 Elkies28.K28Z034.datum184 hm0) ⟨81601, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum185 (mem408 Elkies28.K28Z034.datum185 hm1) ⟨81602, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum186 (mem408 Elkies28.K28Z034.datum186 hm2) ⟨81603, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147283

namespace Row147284
local instance : Fact (Nat.Prime 1043839) := ⟨Elkies28.K28Z034.datum193.prime⟩
noncomputable def split : SplitData 1043839 where
  t0 := Elkies28.K28Z034.datum193.translatedRoot
  t1 := Elkies28.K28Z034.datum194.translatedRoot
  t2 := Elkies28.K28Z034.datum195.translatedRoot
  exponent := Elkies28.K28Z034.datum193.exponent
  root0 := Elkies28.K28Z034.datum193.root
  root1 := Elkies28.K28Z034.datum194.root
  root2 := Elkies28.K28Z034.datum195.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147284)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81610, by decide⟩ ⟨81611, by decide⟩ ⟨81612, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147284) = [(81610, 2), (81611, 2), (81612, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum193 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum194 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum195 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum193 (mem408 Elkies28.K28Z034.datum193 hm0) ⟨81610, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum194 (mem408 Elkies28.K28Z034.datum194 hm1) ⟨81611, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum195 (mem408 Elkies28.K28Z034.datum195 hm2) ⟨81612, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147284

namespace Row147285
local instance : Fact (Nat.Prime 1043849) := ⟨Elkies28.K28Z034.datum197.prime⟩
noncomputable def split : SplitData 1043849 where
  t0 := Elkies28.K28Z034.datum197.translatedRoot
  t1 := Elkies28.K28Z034.datum198.translatedRoot
  t2 := Elkies28.K28Z034.datum199.translatedRoot
  exponent := Elkies28.K28Z034.datum197.exponent
  root0 := Elkies28.K28Z034.datum197.root
  root1 := Elkies28.K28Z034.datum198.root
  root2 := Elkies28.K28Z034.datum199.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147285)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81614, by decide⟩ ⟨81615, by decide⟩ ⟨81616, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147285) = [(81614, 2), (81615, 2), (81616, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum197 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum198 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum199 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum197 (mem408 Elkies28.K28Z034.datum197 hm0) ⟨81614, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum198 (mem408 Elkies28.K28Z034.datum198 hm1) ⟨81615, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum199 (mem408 Elkies28.K28Z034.datum199 hm2) ⟨81616, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147285

namespace Row147286
local instance : Fact (Nat.Prime 1043899) := ⟨Elkies28.K28Z034.datum202.prime⟩
noncomputable def split : SplitData 1043899 where
  t0 := Elkies28.K28Z034.datum202.translatedRoot
  t1 := Elkies28.K28Z034.datum203.translatedRoot
  t2 := Elkies28.K28Z034.datum204.translatedRoot
  exponent := Elkies28.K28Z034.datum202.exponent
  root0 := Elkies28.K28Z034.datum202.root
  root1 := Elkies28.K28Z034.datum203.root
  root2 := Elkies28.K28Z034.datum204.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147286)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81619, by decide⟩ ⟨81620, by decide⟩ ⟨81621, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147286) = [(81619, 2), (81620, 2), (81621, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum202 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum203 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum204 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum202 (mem408 Elkies28.K28Z034.datum202 hm0) ⟨81619, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum203 (mem408 Elkies28.K28Z034.datum203 hm1) ⟨81620, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum204 (mem408 Elkies28.K28Z034.datum204 hm2) ⟨81621, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147286

namespace Row147287
local instance : Fact (Nat.Prime 1044041) := ⟨Elkies28.K28Z034.datum208.prime⟩
noncomputable def split : SplitData 1044041 where
  t0 := Elkies28.K28Z034.datum208.translatedRoot
  t1 := Elkies28.K28Z034.datum209.translatedRoot
  t2 := Elkies28.K28Z034.datum210.translatedRoot
  exponent := Elkies28.K28Z034.datum208.exponent
  root0 := Elkies28.K28Z034.datum208.root
  root1 := Elkies28.K28Z034.datum209.root
  root2 := Elkies28.K28Z034.datum210.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147287)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81625, by decide⟩ ⟨81626, by decide⟩ ⟨81627, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147287) = [(81625, 2), (81626, 2), (81627, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum208 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum209 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum210 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum208 (mem408 Elkies28.K28Z034.datum208 hm0) ⟨81625, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum209 (mem408 Elkies28.K28Z034.datum209 hm1) ⟨81626, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum210 (mem408 Elkies28.K28Z034.datum210 hm2) ⟨81627, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147287

namespace Row147288
local instance : Fact (Nat.Prime 1044079) := ⟨Elkies28.K28Z034.datum212.prime⟩
noncomputable def split : SplitData 1044079 where
  t0 := Elkies28.K28Z034.datum212.translatedRoot
  t1 := Elkies28.K28Z034.datum213.translatedRoot
  t2 := Elkies28.K28Z034.datum214.translatedRoot
  exponent := Elkies28.K28Z034.datum212.exponent
  root0 := Elkies28.K28Z034.datum212.root
  root1 := Elkies28.K28Z034.datum213.root
  root2 := Elkies28.K28Z034.datum214.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147288)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81629, by decide⟩ ⟨81630, by decide⟩ ⟨81631, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147288) = [(81629, 2), (81630, 2), (81631, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum212 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum213 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum214 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum212 (mem408 Elkies28.K28Z034.datum212 hm0) ⟨81629, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum213 (mem408 Elkies28.K28Z034.datum213 hm1) ⟨81630, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum214 (mem408 Elkies28.K28Z034.datum214 hm2) ⟨81631, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147288

namespace Row147289
local instance : Fact (Nat.Prime 1044149) := ⟨Elkies28.K28Z034.datum216.prime⟩
noncomputable def split : SplitData 1044149 where
  t0 := Elkies28.K28Z034.datum216.translatedRoot
  t1 := Elkies28.K28Z034.datum217.translatedRoot
  t2 := Elkies28.K28Z034.datum218.translatedRoot
  exponent := Elkies28.K28Z034.datum216.exponent
  root0 := Elkies28.K28Z034.datum216.root
  root1 := Elkies28.K28Z034.datum217.root
  root2 := Elkies28.K28Z034.datum218.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147289)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81633, by decide⟩ ⟨81634, by decide⟩ ⟨81635, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147289) = [(81633, 2), (81634, 2), (81635, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum216 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum217 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum218 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum216 (mem408 Elkies28.K28Z034.datum216 hm0) ⟨81633, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum217 (mem408 Elkies28.K28Z034.datum217 hm1) ⟨81634, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum218 (mem408 Elkies28.K28Z034.datum218 hm2) ⟨81635, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147289

namespace Row147290
local instance : Fact (Nat.Prime 1044209) := ⟨Elkies28.K28Z034.datum224.prime⟩
noncomputable def split : SplitData 1044209 where
  t0 := Elkies28.K28Z034.datum224.translatedRoot
  t1 := Elkies28.K28Z034.datum225.translatedRoot
  t2 := Elkies28.K28Z034.datum226.translatedRoot
  exponent := Elkies28.K28Z034.datum224.exponent
  root0 := Elkies28.K28Z034.datum224.root
  root1 := Elkies28.K28Z034.datum225.root
  root2 := Elkies28.K28Z034.datum226.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147290)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81641, by decide⟩ ⟨81642, by decide⟩ ⟨81643, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147290) = [(81641, 2), (81642, 2), (81643, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum224 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum225 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum226 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum224 (mem408 Elkies28.K28Z034.datum224 hm0) ⟨81641, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum225 (mem408 Elkies28.K28Z034.datum225 hm1) ⟨81642, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum226 (mem408 Elkies28.K28Z034.datum226 hm2) ⟨81643, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147290

namespace Row147291
local instance : Fact (Nat.Prime 1044247) := ⟨Elkies28.K28Z034.datum229.prime⟩
noncomputable def split : SplitData 1044247 where
  t0 := Elkies28.K28Z034.datum229.translatedRoot
  t1 := Elkies28.K28Z034.datum230.translatedRoot
  t2 := Elkies28.K28Z034.datum231.translatedRoot
  exponent := Elkies28.K28Z034.datum229.exponent
  root0 := Elkies28.K28Z034.datum229.root
  root1 := Elkies28.K28Z034.datum230.root
  root2 := Elkies28.K28Z034.datum231.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147291)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81646, by decide⟩ ⟨81647, by decide⟩ ⟨81648, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147291) = [(81646, 2), (81647, 2), (81648, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum229 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum230 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum231 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum229 (mem408 Elkies28.K28Z034.datum229 hm0) ⟨81646, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum230 (mem408 Elkies28.K28Z034.datum230 hm1) ⟨81647, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum231 (mem408 Elkies28.K28Z034.datum231 hm2) ⟨81648, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147291

namespace Row147292
local instance : Fact (Nat.Prime 1044257) := ⟨Elkies28.K28Z034.datum232.prime⟩
noncomputable def split : SplitData 1044257 where
  t0 := Elkies28.K28Z034.datum232.translatedRoot
  t1 := Elkies28.K28Z034.datum233.translatedRoot
  t2 := Elkies28.K28Z034.datum234.translatedRoot
  exponent := Elkies28.K28Z034.datum232.exponent
  root0 := Elkies28.K28Z034.datum232.root
  root1 := Elkies28.K28Z034.datum233.root
  root2 := Elkies28.K28Z034.datum234.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147292)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81649, by decide⟩ ⟨81650, by decide⟩ ⟨81651, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147292) = [(81649, 2), (81650, 2), (81651, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum232 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum233 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum234 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum232 (mem408 Elkies28.K28Z034.datum232 hm0) ⟨81649, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum233 (mem408 Elkies28.K28Z034.datum233 hm1) ⟨81650, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum234 (mem408 Elkies28.K28Z034.datum234 hm2) ⟨81651, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147292

namespace Row147293
local instance : Fact (Nat.Prime 1044343) := ⟨Elkies28.K28Z034.datum239.prime⟩
noncomputable def split : SplitData 1044343 where
  t0 := Elkies28.K28Z034.datum239.translatedRoot
  t1 := Elkies28.K28Z034.datum240.translatedRoot
  t2 := Elkies28.K28Z034.datum241.translatedRoot
  exponent := Elkies28.K28Z034.datum239.exponent
  root0 := Elkies28.K28Z034.datum239.root
  root1 := Elkies28.K28Z034.datum240.root
  root2 := Elkies28.K28Z034.datum241.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147293)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81656, by decide⟩ ⟨81657, by decide⟩ ⟨81658, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147293) = [(81656, 2), (81657, 2), (81658, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum239 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum240 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum241 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum239 (mem408 Elkies28.K28Z034.datum239 hm0) ⟨81656, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum240 (mem408 Elkies28.K28Z034.datum240 hm1) ⟨81657, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum241 (mem408 Elkies28.K28Z034.datum241 hm2) ⟨81658, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147293

namespace Row147294
local instance : Fact (Nat.Prime 1044457) := ⟨Elkies28.K28Z034.datum248.prime⟩
noncomputable def split : SplitData 1044457 where
  t0 := Elkies28.K28Z034.datum248.translatedRoot
  t1 := Elkies28.K28Z034.datum249.translatedRoot
  t2 := Elkies28.K28Z034.datum250.translatedRoot
  exponent := Elkies28.K28Z034.datum248.exponent
  root0 := Elkies28.K28Z034.datum248.root
  root1 := Elkies28.K28Z034.datum249.root
  root2 := Elkies28.K28Z034.datum250.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147294)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81665, by decide⟩ ⟨81666, by decide⟩ ⟨81667, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147294) = [(81665, 2), (81666, 2), (81667, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum248 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum249 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum250 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum248 (mem408 Elkies28.K28Z034.datum248 hm0) ⟨81665, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum249 (mem408 Elkies28.K28Z034.datum249 hm1) ⟨81666, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum250 (mem408 Elkies28.K28Z034.datum250 hm2) ⟨81667, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147294

namespace Row147295
local instance : Fact (Nat.Prime 1044833) := ⟨Elkies28.K28Z034.datum267.prime⟩
noncomputable def split : SplitData 1044833 where
  t0 := Elkies28.K28Z034.datum267.translatedRoot
  t1 := Elkies28.K28Z034.datum268.translatedRoot
  t2 := Elkies28.K28Z034.datum269.translatedRoot
  exponent := Elkies28.K28Z034.datum267.exponent
  root0 := Elkies28.K28Z034.datum267.root
  root1 := Elkies28.K28Z034.datum268.root
  root2 := Elkies28.K28Z034.datum269.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147295)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81684, by decide⟩ ⟨81685, by decide⟩ ⟨81686, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147295) = [(81684, 2), (81685, 2), (81686, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum267 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum268 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum269 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum267 (mem408 Elkies28.K28Z034.datum267 hm0) ⟨81684, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum268 (mem408 Elkies28.K28Z034.datum268 hm1) ⟨81685, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum269 (mem408 Elkies28.K28Z034.datum269 hm2) ⟨81686, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147295

namespace Row147296
local instance : Fact (Nat.Prime 1044851) := ⟨Elkies28.K28Z034.datum271.prime⟩
noncomputable def split : SplitData 1044851 where
  t0 := Elkies28.K28Z034.datum271.translatedRoot
  t1 := Elkies28.K28Z034.datum272.translatedRoot
  t2 := Elkies28.K28Z034.datum273.translatedRoot
  exponent := Elkies28.K28Z034.datum271.exponent
  root0 := Elkies28.K28Z034.datum271.root
  root1 := Elkies28.K28Z034.datum272.root
  root2 := Elkies28.K28Z034.datum273.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147296)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81688, by decide⟩ ⟨81689, by decide⟩ ⟨81690, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147296) = [(81688, 2), (81689, 2), (81690, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum271 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum272 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum273 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum271 (mem408 Elkies28.K28Z034.datum271 hm0) ⟨81688, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum272 (mem408 Elkies28.K28Z034.datum272 hm1) ⟨81689, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum273 (mem408 Elkies28.K28Z034.datum273 hm2) ⟨81690, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147296

namespace Row147297
local instance : Fact (Nat.Prime 1044877) := ⟨Elkies28.K28Z034.datum274.prime⟩
noncomputable def split : SplitData 1044877 where
  t0 := Elkies28.K28Z034.datum274.translatedRoot
  t1 := Elkies28.K28Z034.datum275.translatedRoot
  t2 := Elkies28.K28Z034.datum276.translatedRoot
  exponent := Elkies28.K28Z034.datum274.exponent
  root0 := Elkies28.K28Z034.datum274.root
  root1 := Elkies28.K28Z034.datum275.root
  root2 := Elkies28.K28Z034.datum276.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147297)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81691, by decide⟩ ⟨81692, by decide⟩ ⟨81693, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147297) = [(81691, 2), (81692, 2), (81693, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum274 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum275 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum276 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum274 (mem408 Elkies28.K28Z034.datum274 hm0) ⟨81691, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum275 (mem408 Elkies28.K28Z034.datum275 hm1) ⟨81692, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum276 (mem408 Elkies28.K28Z034.datum276 hm2) ⟨81693, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147297

namespace Row147298
local instance : Fact (Nat.Prime 1044931) := ⟨Elkies28.K28Z034.datum278.prime⟩
noncomputable def split : SplitData 1044931 where
  t0 := Elkies28.K28Z034.datum278.translatedRoot
  t1 := Elkies28.K28Z034.datum279.translatedRoot
  t2 := Elkies28.K28Z034.datum280.translatedRoot
  exponent := Elkies28.K28Z034.datum278.exponent
  root0 := Elkies28.K28Z034.datum278.root
  root1 := Elkies28.K28Z034.datum279.root
  root2 := Elkies28.K28Z034.datum280.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147298)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81695, by decide⟩ ⟨81696, by decide⟩ ⟨81697, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147298) = [(81695, 2), (81696, 2), (81697, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum278 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum279 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum280 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum278 (mem408 Elkies28.K28Z034.datum278 hm0) ⟨81695, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum279 (mem408 Elkies28.K28Z034.datum279 hm1) ⟨81696, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum280 (mem408 Elkies28.K28Z034.datum280 hm2) ⟨81697, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147298

namespace Row147299
local instance : Fact (Nat.Prime 1045027) := ⟨Elkies28.K28Z034.datum285.prime⟩
noncomputable def split : SplitData 1045027 where
  t0 := Elkies28.K28Z034.datum285.translatedRoot
  t1 := Elkies28.K28Z034.datum286.translatedRoot
  t2 := Elkies28.K28Z034.datum287.translatedRoot
  exponent := Elkies28.K28Z034.datum285.exponent
  root0 := Elkies28.K28Z034.datum285.root
  root1 := Elkies28.K28Z034.datum286.root
  root2 := Elkies28.K28Z034.datum287.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147299)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81702, by decide⟩ ⟨81703, by decide⟩ ⟨81704, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147299) = [(81702, 2), (81703, 2), (81704, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum285 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum286 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum287 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum285 (mem408 Elkies28.K28Z034.datum285 hm0) ⟨81702, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum286 (mem408 Elkies28.K28Z034.datum286 hm1) ⟨81703, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum287 (mem408 Elkies28.K28Z034.datum287 hm2) ⟨81704, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147299

namespace Row147300
local instance : Fact (Nat.Prime 1045117) := ⟨Elkies28.K28Z034.datum292.prime⟩
noncomputable def split : SplitData 1045117 where
  t0 := Elkies28.K28Z034.datum292.translatedRoot
  t1 := Elkies28.K28Z034.datum293.translatedRoot
  t2 := Elkies28.K28Z034.datum294.translatedRoot
  exponent := Elkies28.K28Z034.datum292.exponent
  root0 := Elkies28.K28Z034.datum292.root
  root1 := Elkies28.K28Z034.datum293.root
  root2 := Elkies28.K28Z034.datum294.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147300)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81709, by decide⟩ ⟨81710, by decide⟩ ⟨81711, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147300) = [(81709, 2), (81710, 2), (81711, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum292 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum293 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum294 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum292 (mem408 Elkies28.K28Z034.datum292 hm0) ⟨81709, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum293 (mem408 Elkies28.K28Z034.datum293 hm1) ⟨81710, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum294 (mem408 Elkies28.K28Z034.datum294 hm2) ⟨81711, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147300

namespace Row147301
local instance : Fact (Nat.Prime 1045151) := ⟨Elkies28.K28Z034.datum295.prime⟩
noncomputable def split : SplitData 1045151 where
  t0 := Elkies28.K28Z034.datum295.translatedRoot
  t1 := Elkies28.K28Z034.datum296.translatedRoot
  t2 := Elkies28.K28Z034.datum297.translatedRoot
  exponent := Elkies28.K28Z034.datum295.exponent
  root0 := Elkies28.K28Z034.datum295.root
  root1 := Elkies28.K28Z034.datum296.root
  root2 := Elkies28.K28Z034.datum297.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147301)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81712, by decide⟩ ⟨81713, by decide⟩ ⟨81714, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147301) = [(81712, 2), (81713, 2), (81714, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum295 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum296 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum297 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum295 (mem408 Elkies28.K28Z034.datum295 hm0) ⟨81712, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum296 (mem408 Elkies28.K28Z034.datum296 hm1) ⟨81713, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum297 (mem408 Elkies28.K28Z034.datum297 hm2) ⟨81714, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147301

namespace Row147302
local instance : Fact (Nat.Prime 1045157) := ⟨Elkies28.K28Z034.datum298.prime⟩
noncomputable def split : SplitData 1045157 where
  t0 := Elkies28.K28Z034.datum298.translatedRoot
  t1 := Elkies28.K28Z034.datum299.translatedRoot
  t2 := Elkies28.K28Z034.datum300.translatedRoot
  exponent := Elkies28.K28Z034.datum298.exponent
  root0 := Elkies28.K28Z034.datum298.root
  root1 := Elkies28.K28Z034.datum299.root
  root2 := Elkies28.K28Z034.datum300.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147302)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81715, by decide⟩ ⟨81716, by decide⟩ ⟨81717, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147302) = [(81715, 2), (81716, 2), (81717, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum298 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum299 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum300 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum298 (mem408 Elkies28.K28Z034.datum298 hm0) ⟨81715, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum299 (mem408 Elkies28.K28Z034.datum299 hm1) ⟨81716, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum300 (mem408 Elkies28.K28Z034.datum300 hm2) ⟨81717, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147302

namespace Row147303
local instance : Fact (Nat.Prime 1045193) := ⟨Elkies28.K28Z034.datum302.prime⟩
noncomputable def split : SplitData 1045193 where
  t0 := Elkies28.K28Z034.datum302.translatedRoot
  t1 := Elkies28.K28Z034.datum303.translatedRoot
  t2 := Elkies28.K28Z034.datum304.translatedRoot
  exponent := Elkies28.K28Z034.datum302.exponent
  root0 := Elkies28.K28Z034.datum302.root
  root1 := Elkies28.K28Z034.datum303.root
  root2 := Elkies28.K28Z034.datum304.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147303)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81719, by decide⟩ ⟨81720, by decide⟩ ⟨81721, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147303) = [(81719, 2), (81720, 2), (81721, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum302 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum303 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum304 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum302 (mem408 Elkies28.K28Z034.datum302 hm0) ⟨81719, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum303 (mem408 Elkies28.K28Z034.datum303 hm1) ⟨81720, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum304 (mem408 Elkies28.K28Z034.datum304 hm2) ⟨81721, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147303

namespace Row147304
local instance : Fact (Nat.Prime 1045241) := ⟨Elkies28.K28Z034.datum306.prime⟩
noncomputable def split : SplitData 1045241 where
  t0 := Elkies28.K28Z034.datum306.translatedRoot
  t1 := Elkies28.K28Z034.datum307.translatedRoot
  t2 := Elkies28.K28Z034.datum308.translatedRoot
  exponent := Elkies28.K28Z034.datum306.exponent
  root0 := Elkies28.K28Z034.datum306.root
  root1 := Elkies28.K28Z034.datum307.root
  root2 := Elkies28.K28Z034.datum308.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147304)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81723, by decide⟩ ⟨81724, by decide⟩ ⟨81725, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147304) = [(81723, 2), (81724, 2), (81725, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum306 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum307 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum308 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum306 (mem408 Elkies28.K28Z034.datum306 hm0) ⟨81723, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum307 (mem408 Elkies28.K28Z034.datum307 hm1) ⟨81724, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum308 (mem408 Elkies28.K28Z034.datum308 hm2) ⟨81725, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147304

namespace Row147305
local instance : Fact (Nat.Prime 1045409) := ⟨Elkies28.K28Z034.datum313.prime⟩
noncomputable def split : SplitData 1045409 where
  t0 := Elkies28.K28Z034.datum313.translatedRoot
  t1 := Elkies28.K28Z034.datum314.translatedRoot
  t2 := Elkies28.K28Z034.datum315.translatedRoot
  exponent := Elkies28.K28Z034.datum313.exponent
  root0 := Elkies28.K28Z034.datum313.root
  root1 := Elkies28.K28Z034.datum314.root
  root2 := Elkies28.K28Z034.datum315.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147305)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81730, by decide⟩ ⟨81731, by decide⟩ ⟨81732, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147305) = [(81730, 2), (81731, 2), (81732, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum313 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum314 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum315 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum313 (mem408 Elkies28.K28Z034.datum313 hm0) ⟨81730, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum314 (mem408 Elkies28.K28Z034.datum314 hm1) ⟨81731, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum315 (mem408 Elkies28.K28Z034.datum315 hm2) ⟨81732, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147305

namespace Row147306
local instance : Fact (Nat.Prime 1045507) := ⟨Elkies28.K28Z034.datum320.prime⟩
noncomputable def split : SplitData 1045507 where
  t0 := Elkies28.K28Z034.datum320.translatedRoot
  t1 := Elkies28.K28Z034.datum321.translatedRoot
  t2 := Elkies28.K28Z034.datum322.translatedRoot
  exponent := Elkies28.K28Z034.datum320.exponent
  root0 := Elkies28.K28Z034.datum320.root
  root1 := Elkies28.K28Z034.datum321.root
  root2 := Elkies28.K28Z034.datum322.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147306)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81737, by decide⟩ ⟨81738, by decide⟩ ⟨81739, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147306) = [(81737, 2), (81738, 2), (81739, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum320 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum321 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum322 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum320 (mem408 Elkies28.K28Z034.datum320 hm0) ⟨81737, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum321 (mem408 Elkies28.K28Z034.datum321 hm1) ⟨81738, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum322 (mem408 Elkies28.K28Z034.datum322 hm2) ⟨81739, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147306

namespace Row147307
local instance : Fact (Nat.Prime 1045573) := ⟨Elkies28.K28Z034.datum326.prime⟩
noncomputable def split : SplitData 1045573 where
  t0 := Elkies28.K28Z034.datum326.translatedRoot
  t1 := Elkies28.K28Z034.datum327.translatedRoot
  t2 := Elkies28.K28Z034.datum328.translatedRoot
  exponent := Elkies28.K28Z034.datum326.exponent
  root0 := Elkies28.K28Z034.datum326.root
  root1 := Elkies28.K28Z034.datum327.root
  root2 := Elkies28.K28Z034.datum328.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147307)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81743, by decide⟩ ⟨81744, by decide⟩ ⟨81745, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147307) = [(81743, 2), (81744, 2), (81745, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum326 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum327 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum328 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum326 (mem408 Elkies28.K28Z034.datum326 hm0) ⟨81743, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum327 (mem408 Elkies28.K28Z034.datum327 hm1) ⟨81744, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum328 (mem408 Elkies28.K28Z034.datum328 hm2) ⟨81745, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147307

namespace Row147308
local instance : Fact (Nat.Prime 1045607) := ⟨Elkies28.K28Z034.datum329.prime⟩
noncomputable def split : SplitData 1045607 where
  t0 := Elkies28.K28Z034.datum329.translatedRoot
  t1 := Elkies28.K28Z034.datum330.translatedRoot
  t2 := Elkies28.K28Z034.datum331.translatedRoot
  exponent := Elkies28.K28Z034.datum329.exponent
  root0 := Elkies28.K28Z034.datum329.root
  root1 := Elkies28.K28Z034.datum330.root
  root2 := Elkies28.K28Z034.datum331.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147308)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81746, by decide⟩ ⟨81747, by decide⟩ ⟨81748, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147308) = [(81746, 2), (81747, 2), (81748, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum329 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum330 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum331 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum329 (mem408 Elkies28.K28Z034.datum329 hm0) ⟨81746, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum330 (mem408 Elkies28.K28Z034.datum330 hm1) ⟨81747, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum331 (mem408 Elkies28.K28Z034.datum331 hm2) ⟨81748, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147308

namespace Row147309
local instance : Fact (Nat.Prime 1045801) := ⟨Elkies28.K28Z034.datum342.prime⟩
noncomputable def split : SplitData 1045801 where
  t0 := Elkies28.K28Z034.datum342.translatedRoot
  t1 := Elkies28.K28Z034.datum343.translatedRoot
  t2 := Elkies28.K28Z034.datum344.translatedRoot
  exponent := Elkies28.K28Z034.datum342.exponent
  root0 := Elkies28.K28Z034.datum342.root
  root1 := Elkies28.K28Z034.datum343.root
  root2 := Elkies28.K28Z034.datum344.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147309)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81759, by decide⟩ ⟨81760, by decide⟩ ⟨81761, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147309) = [(81759, 2), (81760, 2), (81761, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum342 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum343 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum344 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum342 (mem408 Elkies28.K28Z034.datum342 hm0) ⟨81759, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum343 (mem408 Elkies28.K28Z034.datum343 hm1) ⟨81760, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum344 (mem408 Elkies28.K28Z034.datum344 hm2) ⟨81761, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147309

namespace Row147310
local instance : Fact (Nat.Prime 1045829) := ⟨Elkies28.K28Z034.datum346.prime⟩
noncomputable def split : SplitData 1045829 where
  t0 := Elkies28.K28Z034.datum346.translatedRoot
  t1 := Elkies28.K28Z034.datum347.translatedRoot
  t2 := Elkies28.K28Z034.datum348.translatedRoot
  exponent := Elkies28.K28Z034.datum346.exponent
  root0 := Elkies28.K28Z034.datum346.root
  root1 := Elkies28.K28Z034.datum347.root
  root2 := Elkies28.K28Z034.datum348.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147310)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81763, by decide⟩ ⟨81764, by decide⟩ ⟨81765, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147310) = [(81763, 2), (81764, 2), (81765, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum346 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum347 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum348 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum346 (mem408 Elkies28.K28Z034.datum346 hm0) ⟨81763, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum347 (mem408 Elkies28.K28Z034.datum347 hm1) ⟨81764, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum348 (mem408 Elkies28.K28Z034.datum348 hm2) ⟨81765, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147310

namespace Row147311
local instance : Fact (Nat.Prime 1046203) := ⟨Elkies28.K28Z034.datum366.prime⟩
noncomputable def split : SplitData 1046203 where
  t0 := Elkies28.K28Z034.datum366.translatedRoot
  t1 := Elkies28.K28Z034.datum367.translatedRoot
  t2 := Elkies28.K28Z034.datum368.translatedRoot
  exponent := Elkies28.K28Z034.datum366.exponent
  root0 := Elkies28.K28Z034.datum366.root
  root1 := Elkies28.K28Z034.datum367.root
  root2 := Elkies28.K28Z034.datum368.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147311)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81783, by decide⟩ ⟨81784, by decide⟩ ⟨81785, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147311) = [(81783, 2), (81784, 2), (81785, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum366 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum367 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum368 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum366 (mem408 Elkies28.K28Z034.datum366 hm0) ⟨81783, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum367 (mem408 Elkies28.K28Z034.datum367 hm1) ⟨81784, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum368 (mem408 Elkies28.K28Z034.datum368 hm2) ⟨81785, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147311

namespace Row147312
local instance : Fact (Nat.Prime 1046519) := ⟨Elkies28.K28Z034.datum377.prime⟩
noncomputable def split : SplitData 1046519 where
  t0 := Elkies28.K28Z034.datum377.translatedRoot
  t1 := Elkies28.K28Z034.datum378.translatedRoot
  t2 := Elkies28.K28Z034.datum379.translatedRoot
  exponent := Elkies28.K28Z034.datum377.exponent
  root0 := Elkies28.K28Z034.datum377.root
  root1 := Elkies28.K28Z034.datum378.root
  root2 := Elkies28.K28Z034.datum379.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147312)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81794, by decide⟩ ⟨81795, by decide⟩ ⟨81796, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147312) = [(81794, 2), (81795, 2), (81796, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum377 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum378 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum379 ∈ Elkies28.K28C408.rawData := by simp [Elkies28.K28C408.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum377 (mem408 Elkies28.K28Z034.datum377 hm0) ⟨81794, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum378 (mem408 Elkies28.K28Z034.datum378 hm1) ⟨81795, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum379 (mem408 Elkies28.K28Z034.datum379 hm2) ⟨81796, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147312

namespace Row147313
local instance : Fact (Nat.Prime 1046677) := ⟨Elkies28.K28Z034.datum386.prime⟩
noncomputable def split : SplitData 1046677 where
  t0 := Elkies28.K28Z034.datum386.translatedRoot
  t1 := Elkies28.K28Z034.datum387.translatedRoot
  t2 := Elkies28.K28Z034.datum388.translatedRoot
  exponent := Elkies28.K28Z034.datum386.exponent
  root0 := Elkies28.K28Z034.datum386.root
  root1 := Elkies28.K28Z034.datum387.root
  root2 := Elkies28.K28Z034.datum388.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147313)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81803, by decide⟩ ⟨81804, by decide⟩ ⟨81805, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147313) = [(81803, 2), (81804, 2), (81805, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum386 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum387 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum388 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum386 (mem409 Elkies28.K28Z034.datum386 hm0) ⟨81803, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum387 (mem409 Elkies28.K28Z034.datum387 hm1) ⟨81804, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum388 (mem409 Elkies28.K28Z034.datum388 hm2) ⟨81805, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147313

namespace Row147314
local instance : Fact (Nat.Prime 1046701) := ⟨Elkies28.K28Z034.datum390.prime⟩
noncomputable def split : SplitData 1046701 where
  t0 := Elkies28.K28Z034.datum390.translatedRoot
  t1 := Elkies28.K28Z034.datum391.translatedRoot
  t2 := Elkies28.K28Z034.datum392.translatedRoot
  exponent := Elkies28.K28Z034.datum390.exponent
  root0 := Elkies28.K28Z034.datum390.root
  root1 := Elkies28.K28Z034.datum391.root
  root2 := Elkies28.K28Z034.datum392.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147314)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81807, by decide⟩ ⟨81808, by decide⟩ ⟨81809, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147314) = [(81807, 2), (81808, 2), (81809, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum390 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum391 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum392 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum390 (mem409 Elkies28.K28Z034.datum390 hm0) ⟨81807, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum391 (mem409 Elkies28.K28Z034.datum391 hm1) ⟨81808, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum392 (mem409 Elkies28.K28Z034.datum392 hm2) ⟨81809, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147314

namespace Row147315
local instance : Fact (Nat.Prime 1046711) := ⟨Elkies28.K28Z034.datum393.prime⟩
noncomputable def split : SplitData 1046711 where
  t0 := Elkies28.K28Z034.datum393.translatedRoot
  t1 := Elkies28.K28Z034.datum394.translatedRoot
  t2 := Elkies28.K28Z034.datum395.translatedRoot
  exponent := Elkies28.K28Z034.datum393.exponent
  root0 := Elkies28.K28Z034.datum393.root
  root1 := Elkies28.K28Z034.datum394.root
  root2 := Elkies28.K28Z034.datum395.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147315)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81810, by decide⟩ ⟨81811, by decide⟩ ⟨81812, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147315) = [(81810, 2), (81811, 2), (81812, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum393 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum394 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum395 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum393 (mem409 Elkies28.K28Z034.datum393 hm0) ⟨81810, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum394 (mem409 Elkies28.K28Z034.datum394 hm1) ⟨81811, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum395 (mem409 Elkies28.K28Z034.datum395 hm2) ⟨81812, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147315

namespace Row147316
local instance : Fact (Nat.Prime 1046807) := ⟨Elkies28.K28Z034.datum398.prime⟩
noncomputable def split : SplitData 1046807 where
  t0 := Elkies28.K28Z034.datum398.translatedRoot
  t1 := Elkies28.K28Z034.datum399.translatedRoot
  t2 := Elkies28.K28Z034.datum400.translatedRoot
  exponent := Elkies28.K28Z034.datum398.exponent
  root0 := Elkies28.K28Z034.datum398.root
  root1 := Elkies28.K28Z034.datum399.root
  root2 := Elkies28.K28Z034.datum400.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147316)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81815, by decide⟩ ⟨81816, by decide⟩ ⟨81817, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147316) = [(81815, 2), (81816, 2), (81817, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum398 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum399 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum400 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum398 (mem409 Elkies28.K28Z034.datum398 hm0) ⟨81815, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum399 (mem409 Elkies28.K28Z034.datum399 hm1) ⟨81816, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum400 (mem409 Elkies28.K28Z034.datum400 hm2) ⟨81817, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147316

namespace Row147317
local instance : Fact (Nat.Prime 1046951) := ⟨Elkies28.K28Z034.datum406.prime⟩
noncomputable def split : SplitData 1046951 where
  t0 := Elkies28.K28Z034.datum406.translatedRoot
  t1 := Elkies28.K28Z034.datum407.translatedRoot
  t2 := Elkies28.K28Z034.datum408.translatedRoot
  exponent := Elkies28.K28Z034.datum406.exponent
  root0 := Elkies28.K28Z034.datum406.root
  root1 := Elkies28.K28Z034.datum407.root
  root2 := Elkies28.K28Z034.datum408.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147317)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81823, by decide⟩ ⟨81824, by decide⟩ ⟨81825, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147317) = [(81823, 2), (81824, 2), (81825, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum406 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum407 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum408 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum406 (mem409 Elkies28.K28Z034.datum406 hm0) ⟨81823, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum407 (mem409 Elkies28.K28Z034.datum407 hm1) ⟨81824, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum408 (mem409 Elkies28.K28Z034.datum408 hm2) ⟨81825, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147317

namespace Row147318
local instance : Fact (Nat.Prime 1047107) := ⟨Elkies28.K28Z034.datum416.prime⟩
noncomputable def split : SplitData 1047107 where
  t0 := Elkies28.K28Z034.datum416.translatedRoot
  t1 := Elkies28.K28Z034.datum417.translatedRoot
  t2 := Elkies28.K28Z034.datum418.translatedRoot
  exponent := Elkies28.K28Z034.datum416.exponent
  root0 := Elkies28.K28Z034.datum416.root
  root1 := Elkies28.K28Z034.datum417.root
  root2 := Elkies28.K28Z034.datum418.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147318)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81833, by decide⟩ ⟨81834, by decide⟩ ⟨81835, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147318) = [(81833, 2), (81834, 2), (81835, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum416 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum417 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum418 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum416 (mem409 Elkies28.K28Z034.datum416 hm0) ⟨81833, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum417 (mem409 Elkies28.K28Z034.datum417 hm1) ⟨81834, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum418 (mem409 Elkies28.K28Z034.datum418 hm2) ⟨81835, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147318

namespace Row147319
local instance : Fact (Nat.Prime 1047127) := ⟨Elkies28.K28Z034.datum419.prime⟩
noncomputable def split : SplitData 1047127 where
  t0 := Elkies28.K28Z034.datum419.translatedRoot
  t1 := Elkies28.K28Z034.datum420.translatedRoot
  t2 := Elkies28.K28Z034.datum421.translatedRoot
  exponent := Elkies28.K28Z034.datum419.exponent
  root0 := Elkies28.K28Z034.datum419.root
  root1 := Elkies28.K28Z034.datum420.root
  root2 := Elkies28.K28Z034.datum421.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147319)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81836, by decide⟩ ⟨81837, by decide⟩ ⟨81838, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147319) = [(81836, 2), (81837, 2), (81838, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum419 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum420 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum421 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum419 (mem409 Elkies28.K28Z034.datum419 hm0) ⟨81836, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum420 (mem409 Elkies28.K28Z034.datum420 hm1) ⟨81837, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum421 (mem409 Elkies28.K28Z034.datum421 hm2) ⟨81838, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147319

namespace Row147320
local instance : Fact (Nat.Prime 1047139) := ⟨Elkies28.K28Z034.datum423.prime⟩
noncomputable def split : SplitData 1047139 where
  t0 := Elkies28.K28Z034.datum423.translatedRoot
  t1 := Elkies28.K28Z034.datum424.translatedRoot
  t2 := Elkies28.K28Z034.datum425.translatedRoot
  exponent := Elkies28.K28Z034.datum423.exponent
  root0 := Elkies28.K28Z034.datum423.root
  root1 := Elkies28.K28Z034.datum424.root
  root2 := Elkies28.K28Z034.datum425.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147320)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81840, by decide⟩ ⟨81841, by decide⟩ ⟨81842, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147320) = [(81840, 2), (81841, 2), (81842, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum423 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum424 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum425 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum423 (mem409 Elkies28.K28Z034.datum423 hm0) ⟨81840, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum424 (mem409 Elkies28.K28Z034.datum424 hm1) ⟨81841, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum425 (mem409 Elkies28.K28Z034.datum425 hm2) ⟨81842, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147320

namespace Row147321
local instance : Fact (Nat.Prime 1047199) := ⟨Elkies28.K28Z034.datum429.prime⟩
noncomputable def split : SplitData 1047199 where
  t0 := Elkies28.K28Z034.datum429.translatedRoot
  t1 := Elkies28.K28Z034.datum430.translatedRoot
  t2 := Elkies28.K28Z034.datum431.translatedRoot
  exponent := Elkies28.K28Z034.datum429.exponent
  root0 := Elkies28.K28Z034.datum429.root
  root1 := Elkies28.K28Z034.datum430.root
  root2 := Elkies28.K28Z034.datum431.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147321)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81846, by decide⟩ ⟨81847, by decide⟩ ⟨81848, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147321) = [(81846, 2), (81847, 2), (81848, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum429 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum430 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum431 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum429 (mem409 Elkies28.K28Z034.datum429 hm0) ⟨81846, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum430 (mem409 Elkies28.K28Z034.datum430 hm1) ⟨81847, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum431 (mem409 Elkies28.K28Z034.datum431 hm2) ⟨81848, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147321

namespace Row147322
local instance : Fact (Nat.Prime 1047373) := ⟨Elkies28.K28Z034.datum439.prime⟩
noncomputable def split : SplitData 1047373 where
  t0 := Elkies28.K28Z034.datum439.translatedRoot
  t1 := Elkies28.K28Z034.datum440.translatedRoot
  t2 := Elkies28.K28Z034.datum441.translatedRoot
  exponent := Elkies28.K28Z034.datum439.exponent
  root0 := Elkies28.K28Z034.datum439.root
  root1 := Elkies28.K28Z034.datum440.root
  root2 := Elkies28.K28Z034.datum441.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147322)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81856, by decide⟩ ⟨81857, by decide⟩ ⟨81858, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147322) = [(81856, 2), (81857, 2), (81858, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum439 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum440 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum441 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum439 (mem409 Elkies28.K28Z034.datum439 hm0) ⟨81856, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum440 (mem409 Elkies28.K28Z034.datum440 hm1) ⟨81857, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum441 (mem409 Elkies28.K28Z034.datum441 hm2) ⟨81858, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147322

namespace Row147323
local instance : Fact (Nat.Prime 1047479) := ⟨Elkies28.K28Z034.datum444.prime⟩
noncomputable def split : SplitData 1047479 where
  t0 := Elkies28.K28Z034.datum444.translatedRoot
  t1 := Elkies28.K28Z034.datum445.translatedRoot
  t2 := Elkies28.K28Z034.datum446.translatedRoot
  exponent := Elkies28.K28Z034.datum444.exponent
  root0 := Elkies28.K28Z034.datum444.root
  root1 := Elkies28.K28Z034.datum445.root
  root2 := Elkies28.K28Z034.datum446.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147323)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81861, by decide⟩ ⟨81862, by decide⟩ ⟨81863, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147323) = [(81861, 2), (81862, 2), (81863, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum444 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum445 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum446 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum444 (mem409 Elkies28.K28Z034.datum444 hm0) ⟨81861, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum445 (mem409 Elkies28.K28Z034.datum445 hm1) ⟨81862, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum446 (mem409 Elkies28.K28Z034.datum446 hm2) ⟨81863, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147323

namespace Row147324
local instance : Fact (Nat.Prime 1047589) := ⟨Elkies28.K28Z034.datum452.prime⟩
noncomputable def split : SplitData 1047589 where
  t0 := Elkies28.K28Z034.datum452.translatedRoot
  t1 := Elkies28.K28Z034.datum453.translatedRoot
  t2 := Elkies28.K28Z034.datum454.translatedRoot
  exponent := Elkies28.K28Z034.datum452.exponent
  root0 := Elkies28.K28Z034.datum452.root
  root1 := Elkies28.K28Z034.datum453.root
  root2 := Elkies28.K28Z034.datum454.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147324)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81869, by decide⟩ ⟨81870, by decide⟩ ⟨81871, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147324) = [(81869, 2), (81870, 2), (81871, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum452 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum453 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum454 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum452 (mem409 Elkies28.K28Z034.datum452 hm0) ⟨81869, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum453 (mem409 Elkies28.K28Z034.datum453 hm1) ⟨81870, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum454 (mem409 Elkies28.K28Z034.datum454 hm2) ⟨81871, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147324

namespace Row147325
local instance : Fact (Nat.Prime 1047649) := ⟨Elkies28.K28Z034.datum456.prime⟩
noncomputable def split : SplitData 1047649 where
  t0 := Elkies28.K28Z034.datum456.translatedRoot
  t1 := Elkies28.K28Z034.datum457.translatedRoot
  t2 := Elkies28.K28Z034.datum458.translatedRoot
  exponent := Elkies28.K28Z034.datum456.exponent
  root0 := Elkies28.K28Z034.datum456.root
  root1 := Elkies28.K28Z034.datum457.root
  root2 := Elkies28.K28Z034.datum458.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147325)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81873, by decide⟩ ⟨81874, by decide⟩ ⟨81875, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147325) = [(81873, 2), (81874, 2), (81875, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum456 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum457 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum458 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum456 (mem409 Elkies28.K28Z034.datum456 hm0) ⟨81873, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum457 (mem409 Elkies28.K28Z034.datum457 hm1) ⟨81874, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum458 (mem409 Elkies28.K28Z034.datum458 hm2) ⟨81875, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147325

namespace Row147326
local instance : Fact (Nat.Prime 1047689) := ⟨Elkies28.K28Z034.datum462.prime⟩
noncomputable def split : SplitData 1047689 where
  t0 := Elkies28.K28Z034.datum462.translatedRoot
  t1 := Elkies28.K28Z034.datum463.translatedRoot
  t2 := Elkies28.K28Z034.datum464.translatedRoot
  exponent := Elkies28.K28Z034.datum462.exponent
  root0 := Elkies28.K28Z034.datum462.root
  root1 := Elkies28.K28Z034.datum463.root
  root2 := Elkies28.K28Z034.datum464.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147326)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81879, by decide⟩ ⟨81880, by decide⟩ ⟨81881, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147326) = [(81879, 2), (81880, 2), (81881, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum462 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum463 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum464 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum462 (mem409 Elkies28.K28Z034.datum462 hm0) ⟨81879, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum463 (mem409 Elkies28.K28Z034.datum463 hm1) ⟨81880, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum464 (mem409 Elkies28.K28Z034.datum464 hm2) ⟨81881, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147326

namespace Row147327
local instance : Fact (Nat.Prime 1047887) := ⟨Elkies28.K28Z034.datum471.prime⟩
noncomputable def split : SplitData 1047887 where
  t0 := Elkies28.K28Z034.datum471.translatedRoot
  t1 := Elkies28.K28Z034.datum472.translatedRoot
  t2 := Elkies28.K28Z034.datum473.translatedRoot
  exponent := Elkies28.K28Z034.datum471.exponent
  root0 := Elkies28.K28Z034.datum471.root
  root1 := Elkies28.K28Z034.datum472.root
  root2 := Elkies28.K28Z034.datum473.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147327)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81888, by decide⟩ ⟨81889, by decide⟩ ⟨81890, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147327) = [(81888, 2), (81889, 2), (81890, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum471 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum472 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum473 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum471 (mem409 Elkies28.K28Z034.datum471 hm0) ⟨81888, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum472 (mem409 Elkies28.K28Z034.datum472 hm1) ⟨81889, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum473 (mem409 Elkies28.K28Z034.datum473 hm2) ⟨81890, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147327

namespace Row147328
local instance : Fact (Nat.Prime 1047941) := ⟨Elkies28.K28Z034.datum476.prime⟩
noncomputable def split : SplitData 1047941 where
  t0 := Elkies28.K28Z034.datum476.translatedRoot
  t1 := Elkies28.K28Z034.datum477.translatedRoot
  t2 := Elkies28.K28Z034.datum478.translatedRoot
  exponent := Elkies28.K28Z034.datum476.exponent
  root0 := Elkies28.K28Z034.datum476.root
  root1 := Elkies28.K28Z034.datum477.root
  root2 := Elkies28.K28Z034.datum478.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147328)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81893, by decide⟩ ⟨81894, by decide⟩ ⟨81895, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147328) = [(81893, 2), (81894, 2), (81895, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum476 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum477 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum478 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum476 (mem409 Elkies28.K28Z034.datum476 hm0) ⟨81893, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum477 (mem409 Elkies28.K28Z034.datum477 hm1) ⟨81894, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum478 (mem409 Elkies28.K28Z034.datum478 hm2) ⟨81895, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147328

namespace Row147329
local instance : Fact (Nat.Prime 1047971) := ⟨Elkies28.K28Z034.datum479.prime⟩
noncomputable def split : SplitData 1047971 where
  t0 := Elkies28.K28Z034.datum479.translatedRoot
  t1 := Elkies28.K28Z034.datum480.translatedRoot
  t2 := Elkies28.K28Z034.datum481.translatedRoot
  exponent := Elkies28.K28Z034.datum479.exponent
  root0 := Elkies28.K28Z034.datum479.root
  root1 := Elkies28.K28Z034.datum480.root
  root2 := Elkies28.K28Z034.datum481.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147329)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81896, by decide⟩ ⟨81897, by decide⟩ ⟨81898, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147329) = [(81896, 2), (81897, 2), (81898, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum479 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum480 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum481 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum479 (mem409 Elkies28.K28Z034.datum479 hm0) ⟨81896, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum480 (mem409 Elkies28.K28Z034.datum480 hm1) ⟨81897, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum481 (mem409 Elkies28.K28Z034.datum481 hm2) ⟨81898, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147329

namespace Row147330
local instance : Fact (Nat.Prime 1048009) := ⟨Elkies28.K28Z034.datum486.prime⟩
noncomputable def split : SplitData 1048009 where
  t0 := Elkies28.K28Z034.datum486.translatedRoot
  t1 := Elkies28.K28Z034.datum487.translatedRoot
  t2 := Elkies28.K28Z034.datum488.translatedRoot
  exponent := Elkies28.K28Z034.datum486.exponent
  root0 := Elkies28.K28Z034.datum486.root
  root1 := Elkies28.K28Z034.datum487.root
  root2 := Elkies28.K28Z034.datum488.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147330)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81903, by decide⟩ ⟨81904, by decide⟩ ⟨81905, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147330) = [(81903, 2), (81904, 2), (81905, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum486 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum487 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum488 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum486 (mem409 Elkies28.K28Z034.datum486 hm0) ⟨81903, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum487 (mem409 Elkies28.K28Z034.datum487 hm1) ⟨81904, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum488 (mem409 Elkies28.K28Z034.datum488 hm2) ⟨81905, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147330

namespace Row147331
local instance : Fact (Nat.Prime 1048043) := ⟨Elkies28.K28Z034.datum489.prime⟩
noncomputable def split : SplitData 1048043 where
  t0 := Elkies28.K28Z034.datum489.translatedRoot
  t1 := Elkies28.K28Z034.datum490.translatedRoot
  t2 := Elkies28.K28Z034.datum491.translatedRoot
  exponent := Elkies28.K28Z034.datum489.exponent
  root0 := Elkies28.K28Z034.datum489.root
  root1 := Elkies28.K28Z034.datum490.root
  root2 := Elkies28.K28Z034.datum491.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147331)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81906, by decide⟩ ⟨81907, by decide⟩ ⟨81908, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147331) = [(81906, 2), (81907, 2), (81908, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum489 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum490 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum491 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum489 (mem409 Elkies28.K28Z034.datum489 hm0) ⟨81906, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum490 (mem409 Elkies28.K28Z034.datum490 hm1) ⟨81907, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum491 (mem409 Elkies28.K28Z034.datum491 hm2) ⟨81908, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147331

namespace Row147332
local instance : Fact (Nat.Prime 1048051) := ⟨Elkies28.K28Z034.datum492.prime⟩
noncomputable def split : SplitData 1048051 where
  t0 := Elkies28.K28Z034.datum492.translatedRoot
  t1 := Elkies28.K28Z034.datum493.translatedRoot
  t2 := Elkies28.K28Z034.datum494.translatedRoot
  exponent := Elkies28.K28Z034.datum492.exponent
  root0 := Elkies28.K28Z034.datum492.root
  root1 := Elkies28.K28Z034.datum493.root
  root2 := Elkies28.K28Z034.datum494.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147332)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81909, by decide⟩ ⟨81910, by decide⟩ ⟨81911, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147332) = [(81909, 2), (81910, 2), (81911, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum492 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum493 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum494 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum492 (mem409 Elkies28.K28Z034.datum492 hm0) ⟨81909, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum493 (mem409 Elkies28.K28Z034.datum493 hm1) ⟨81910, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum494 (mem409 Elkies28.K28Z034.datum494 hm2) ⟨81911, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147332

namespace Row147333
local instance : Fact (Nat.Prime 1048063) := ⟨Elkies28.K28Z034.datum495.prime⟩
noncomputable def split : SplitData 1048063 where
  t0 := Elkies28.K28Z034.datum495.translatedRoot
  t1 := Elkies28.K28Z034.datum496.translatedRoot
  t2 := Elkies28.K28Z034.datum497.translatedRoot
  exponent := Elkies28.K28Z034.datum495.exponent
  root0 := Elkies28.K28Z034.datum495.root
  root1 := Elkies28.K28Z034.datum496.root
  root2 := Elkies28.K28Z034.datum497.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147333)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81912, by decide⟩ ⟨81913, by decide⟩ ⟨81914, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147333) = [(81912, 2), (81913, 2), (81914, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum495 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum496 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum497 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum495 (mem409 Elkies28.K28Z034.datum495 hm0) ⟨81912, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum496 (mem409 Elkies28.K28Z034.datum496 hm1) ⟨81913, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum497 (mem409 Elkies28.K28Z034.datum497 hm2) ⟨81914, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147333

namespace Row147334
local instance : Fact (Nat.Prime 1048127) := ⟨Elkies28.K28Z034.datum498.prime⟩
noncomputable def split : SplitData 1048127 where
  t0 := Elkies28.K28Z034.datum498.translatedRoot
  t1 := Elkies28.K28Z034.datum499.translatedRoot
  t2 := Elkies28.K28Z034.datum500.translatedRoot
  exponent := Elkies28.K28Z034.datum498.exponent
  root0 := Elkies28.K28Z034.datum498.root
  root1 := Elkies28.K28Z034.datum499.root
  root2 := Elkies28.K28Z034.datum500.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147334)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81915, by decide⟩ ⟨81916, by decide⟩ ⟨81917, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147334) = [(81915, 2), (81916, 2), (81917, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum498 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum499 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum500 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum498 (mem409 Elkies28.K28Z034.datum498 hm0) ⟨81915, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum499 (mem409 Elkies28.K28Z034.datum499 hm1) ⟨81916, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum500 (mem409 Elkies28.K28Z034.datum500 hm2) ⟨81917, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147334

namespace Row147335
local instance : Fact (Nat.Prime 1048139) := ⟨Elkies28.K28Z034.datum501.prime⟩
noncomputable def split : SplitData 1048139 where
  t0 := Elkies28.K28Z034.datum501.translatedRoot
  t1 := Elkies28.K28Z034.datum502.translatedRoot
  t2 := Elkies28.K28Z034.datum503.translatedRoot
  exponent := Elkies28.K28Z034.datum501.exponent
  root0 := Elkies28.K28Z034.datum501.root
  root1 := Elkies28.K28Z034.datum502.root
  root2 := Elkies28.K28Z034.datum503.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147335)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81918, by decide⟩ ⟨81919, by decide⟩ ⟨81920, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147335) = [(81918, 2), (81919, 2), (81920, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum501 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum502 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum503 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum501 (mem409 Elkies28.K28Z034.datum501 hm0) ⟨81918, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum502 (mem409 Elkies28.K28Z034.datum502 hm1) ⟨81919, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum503 (mem409 Elkies28.K28Z034.datum503 hm2) ⟨81920, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147335

namespace Row147336
local instance : Fact (Nat.Prime 1048193) := ⟨Elkies28.K28Z034.datum505.prime⟩
noncomputable def split : SplitData 1048193 where
  t0 := Elkies28.K28Z034.datum505.translatedRoot
  t1 := Elkies28.K28Z034.datum506.translatedRoot
  t2 := Elkies28.K28Z034.datum507.translatedRoot
  exponent := Elkies28.K28Z034.datum505.exponent
  root0 := Elkies28.K28Z034.datum505.root
  root1 := Elkies28.K28Z034.datum506.root
  root2 := Elkies28.K28Z034.datum507.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147336)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81922, by decide⟩ ⟨81923, by decide⟩ ⟨81924, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147336) = [(81922, 2), (81923, 2), (81924, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum505 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum506 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum507 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum505 (mem409 Elkies28.K28Z034.datum505 hm0) ⟨81922, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum506 (mem409 Elkies28.K28Z034.datum506 hm1) ⟨81923, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum507 (mem409 Elkies28.K28Z034.datum507 hm2) ⟨81924, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147336

namespace Row147337
local instance : Fact (Nat.Prime 1048343) := ⟨Elkies28.K28Z034.datum512.prime⟩
noncomputable def split : SplitData 1048343 where
  t0 := Elkies28.K28Z034.datum512.translatedRoot
  t1 := Elkies28.K28Z034.datum513.translatedRoot
  t2 := Elkies28.K28Z034.datum514.translatedRoot
  exponent := Elkies28.K28Z034.datum512.exponent
  root0 := Elkies28.K28Z034.datum512.root
  root1 := Elkies28.K28Z034.datum513.root
  root2 := Elkies28.K28Z034.datum514.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147337)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81929, by decide⟩ ⟨81930, by decide⟩ ⟨81931, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147337) = [(81929, 2), (81930, 2), (81931, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum512 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum513 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum514 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum512 (mem409 Elkies28.K28Z034.datum512 hm0) ⟨81929, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum513 (mem409 Elkies28.K28Z034.datum513 hm1) ⟨81930, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum514 (mem409 Elkies28.K28Z034.datum514 hm2) ⟨81931, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147337

namespace Row147338
local instance : Fact (Nat.Prime 1048361) := ⟨Elkies28.K28Z034.datum516.prime⟩
noncomputable def split : SplitData 1048361 where
  t0 := Elkies28.K28Z034.datum516.translatedRoot
  t1 := Elkies28.K28Z034.datum517.translatedRoot
  t2 := Elkies28.K28Z034.datum518.translatedRoot
  exponent := Elkies28.K28Z034.datum516.exponent
  root0 := Elkies28.K28Z034.datum516.root
  root1 := Elkies28.K28Z034.datum517.root
  root2 := Elkies28.K28Z034.datum518.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147338)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81933, by decide⟩ ⟨81934, by decide⟩ ⟨81935, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147338) = [(81933, 2), (81934, 2), (81935, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum516 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum517 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum518 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum516 (mem409 Elkies28.K28Z034.datum516 hm0) ⟨81933, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum517 (mem409 Elkies28.K28Z034.datum517 hm1) ⟨81934, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum518 (mem409 Elkies28.K28Z034.datum518 hm2) ⟨81935, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147338

namespace Row147339
local instance : Fact (Nat.Prime 1048391) := ⟨Elkies28.K28Z034.datum520.prime⟩
noncomputable def split : SplitData 1048391 where
  t0 := Elkies28.K28Z034.datum520.translatedRoot
  t1 := Elkies28.K28Z034.datum521.translatedRoot
  t2 := Elkies28.K28Z034.datum522.translatedRoot
  exponent := Elkies28.K28Z034.datum520.exponent
  root0 := Elkies28.K28Z034.datum520.root
  root1 := Elkies28.K28Z034.datum521.root
  root2 := Elkies28.K28Z034.datum522.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147339)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81937, by decide⟩ ⟨81938, by decide⟩ ⟨81939, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147339) = [(81937, 2), (81938, 2), (81939, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum520 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum521 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum522 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum520 (mem409 Elkies28.K28Z034.datum520 hm0) ⟨81937, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum521 (mem409 Elkies28.K28Z034.datum521 hm1) ⟨81938, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum522 (mem409 Elkies28.K28Z034.datum522 hm2) ⟨81939, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147339

namespace Row147340
local instance : Fact (Nat.Prime 1048601) := ⟨Elkies28.K28Z034.datum527.prime⟩
noncomputable def split : SplitData 1048601 where
  t0 := Elkies28.K28Z034.datum527.translatedRoot
  t1 := Elkies28.K28Z034.datum528.translatedRoot
  t2 := Elkies28.K28Z034.datum529.translatedRoot
  exponent := Elkies28.K28Z034.datum527.exponent
  root0 := Elkies28.K28Z034.datum527.root
  root1 := Elkies28.K28Z034.datum528.root
  root2 := Elkies28.K28Z034.datum529.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147340)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81944, by decide⟩ ⟨81945, by decide⟩ ⟨81946, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147340) = [(81944, 2), (81945, 2), (81946, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum527 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum528 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum529 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum527 (mem409 Elkies28.K28Z034.datum527 hm0) ⟨81944, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum528 (mem409 Elkies28.K28Z034.datum528 hm1) ⟨81945, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum529 (mem409 Elkies28.K28Z034.datum529 hm2) ⟨81946, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147340

namespace Row147341
local instance : Fact (Nat.Prime 1048681) := ⟨Elkies28.K28Z034.datum533.prime⟩
noncomputable def split : SplitData 1048681 where
  t0 := Elkies28.K28Z034.datum533.translatedRoot
  t1 := Elkies28.K28Z034.datum534.translatedRoot
  t2 := Elkies28.K28Z034.datum535.translatedRoot
  exponent := Elkies28.K28Z034.datum533.exponent
  root0 := Elkies28.K28Z034.datum533.root
  root1 := Elkies28.K28Z034.datum534.root
  root2 := Elkies28.K28Z034.datum535.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147341)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81950, by decide⟩ ⟨81951, by decide⟩ ⟨81952, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147341) = [(81950, 2), (81951, 2), (81952, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum533 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum534 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum535 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum533 (mem409 Elkies28.K28Z034.datum533 hm0) ⟨81950, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum534 (mem409 Elkies28.K28Z034.datum534 hm1) ⟨81951, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum535 (mem409 Elkies28.K28Z034.datum535 hm2) ⟨81952, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147341

namespace Row147342
local instance : Fact (Nat.Prime 1048717) := ⟨Elkies28.K28Z034.datum537.prime⟩
noncomputable def split : SplitData 1048717 where
  t0 := Elkies28.K28Z034.datum537.translatedRoot
  t1 := Elkies28.K28Z034.datum538.translatedRoot
  t2 := Elkies28.K28Z034.datum539.translatedRoot
  exponent := Elkies28.K28Z034.datum537.exponent
  root0 := Elkies28.K28Z034.datum537.root
  root1 := Elkies28.K28Z034.datum538.root
  root2 := Elkies28.K28Z034.datum539.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147342)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81954, by decide⟩ ⟨81955, by decide⟩ ⟨81956, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147342) = [(81954, 2), (81955, 2), (81956, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum537 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum538 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum539 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum537 (mem409 Elkies28.K28Z034.datum537 hm0) ⟨81954, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum538 (mem409 Elkies28.K28Z034.datum538 hm1) ⟨81955, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum539 (mem409 Elkies28.K28Z034.datum539 hm2) ⟨81956, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147342

namespace Row147343
local instance : Fact (Nat.Prime 1048829) := ⟨Elkies28.K28Z034.datum543.prime⟩
noncomputable def split : SplitData 1048829 where
  t0 := Elkies28.K28Z034.datum543.translatedRoot
  t1 := Elkies28.K28Z034.datum544.translatedRoot
  t2 := Elkies28.K28Z034.datum545.translatedRoot
  exponent := Elkies28.K28Z034.datum543.exponent
  root0 := Elkies28.K28Z034.datum543.root
  root1 := Elkies28.K28Z034.datum544.root
  root2 := Elkies28.K28Z034.datum545.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147343)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81960, by decide⟩ ⟨81961, by decide⟩ ⟨81962, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147343) = [(81960, 2), (81961, 2), (81962, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum543 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum544 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum545 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum543 (mem409 Elkies28.K28Z034.datum543 hm0) ⟨81960, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum544 (mem409 Elkies28.K28Z034.datum544 hm1) ⟨81961, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum545 (mem409 Elkies28.K28Z034.datum545 hm2) ⟨81962, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147343

namespace Row147344
local instance : Fact (Nat.Prime 1048867) := ⟨Elkies28.K28Z034.datum547.prime⟩
noncomputable def split : SplitData 1048867 where
  t0 := Elkies28.K28Z034.datum547.translatedRoot
  t1 := Elkies28.K28Z034.datum548.translatedRoot
  t2 := Elkies28.K28Z034.datum549.translatedRoot
  exponent := Elkies28.K28Z034.datum547.exponent
  root0 := Elkies28.K28Z034.datum547.root
  root1 := Elkies28.K28Z034.datum548.root
  root2 := Elkies28.K28Z034.datum549.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147344)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81964, by decide⟩ ⟨81965, by decide⟩ ⟨81966, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147344) = [(81964, 2), (81965, 2), (81966, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum547 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum548 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum549 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum547 (mem409 Elkies28.K28Z034.datum547 hm0) ⟨81964, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum548 (mem409 Elkies28.K28Z034.datum548 hm1) ⟨81965, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum549 (mem409 Elkies28.K28Z034.datum549 hm2) ⟨81966, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147344

namespace Row147345
local instance : Fact (Nat.Prime 1048891) := ⟨Elkies28.K28Z034.datum551.prime⟩
noncomputable def split : SplitData 1048891 where
  t0 := Elkies28.K28Z034.datum551.translatedRoot
  t1 := Elkies28.K28Z034.datum552.translatedRoot
  t2 := Elkies28.K28Z034.datum553.translatedRoot
  exponent := Elkies28.K28Z034.datum551.exponent
  root0 := Elkies28.K28Z034.datum551.root
  root1 := Elkies28.K28Z034.datum552.root
  root2 := Elkies28.K28Z034.datum553.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147345)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81968, by decide⟩ ⟨81969, by decide⟩ ⟨81970, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147345) = [(81968, 2), (81969, 2), (81970, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum551 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum552 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum553 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum551 (mem409 Elkies28.K28Z034.datum551 hm0) ⟨81968, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum552 (mem409 Elkies28.K28Z034.datum552 hm1) ⟨81969, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum553 (mem409 Elkies28.K28Z034.datum553 hm2) ⟨81970, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147345

namespace Row147346
local instance : Fact (Nat.Prime 1048991) := ⟨Elkies28.K28Z034.datum557.prime⟩
noncomputable def split : SplitData 1048991 where
  t0 := Elkies28.K28Z034.datum557.translatedRoot
  t1 := Elkies28.K28Z034.datum558.translatedRoot
  t2 := Elkies28.K28Z034.datum559.translatedRoot
  exponent := Elkies28.K28Z034.datum557.exponent
  root0 := Elkies28.K28Z034.datum557.root
  root1 := Elkies28.K28Z034.datum558.root
  root2 := Elkies28.K28Z034.datum559.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147346)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81974, by decide⟩ ⟨81975, by decide⟩ ⟨81976, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147346) = [(81974, 2), (81975, 2), (81976, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum557 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum558 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum559 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum557 (mem409 Elkies28.K28Z034.datum557 hm0) ⟨81974, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum558 (mem409 Elkies28.K28Z034.datum558 hm1) ⟨81975, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum559 (mem409 Elkies28.K28Z034.datum559 hm2) ⟨81976, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147346

namespace Row147347
local instance : Fact (Nat.Prime 1049063) := ⟨Elkies28.K28Z034.datum561.prime⟩
noncomputable def split : SplitData 1049063 where
  t0 := Elkies28.K28Z034.datum561.translatedRoot
  t1 := Elkies28.K28Z034.datum562.translatedRoot
  t2 := Elkies28.K28Z034.datum563.translatedRoot
  exponent := Elkies28.K28Z034.datum561.exponent
  root0 := Elkies28.K28Z034.datum561.root
  root1 := Elkies28.K28Z034.datum562.root
  root2 := Elkies28.K28Z034.datum563.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147347)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81978, by decide⟩ ⟨81979, by decide⟩ ⟨81980, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147347) = [(81978, 2), (81979, 2), (81980, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum561 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum562 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum563 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum561 (mem409 Elkies28.K28Z034.datum561 hm0) ⟨81978, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum562 (mem409 Elkies28.K28Z034.datum562 hm1) ⟨81979, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum563 (mem409 Elkies28.K28Z034.datum563 hm2) ⟨81980, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147347

def part000 : List (Fin 149155) := [rowFin 147248, rowFin 147249, rowFin 147250, rowFin 147251, rowFin 147252, rowFin 147253, rowFin 147254, rowFin 147255, rowFin 147256, rowFin 147257]

def part001 : List (Fin 149155) := [rowFin 147258, rowFin 147259, rowFin 147260, rowFin 147261, rowFin 147262, rowFin 147263, rowFin 147264, rowFin 147265, rowFin 147266, rowFin 147267]

def part002 : List (Fin 149155) := [rowFin 147268, rowFin 147269, rowFin 147270, rowFin 147271, rowFin 147272, rowFin 147273, rowFin 147274, rowFin 147275, rowFin 147276, rowFin 147277]

def part003 : List (Fin 149155) := [rowFin 147278, rowFin 147279, rowFin 147280, rowFin 147281, rowFin 147282, rowFin 147283, rowFin 147284, rowFin 147285, rowFin 147286, rowFin 147287]

def part004 : List (Fin 149155) := [rowFin 147288, rowFin 147289, rowFin 147290, rowFin 147291, rowFin 147292, rowFin 147293, rowFin 147294, rowFin 147295, rowFin 147296, rowFin 147297]

def part005 : List (Fin 149155) := [rowFin 147298, rowFin 147299, rowFin 147300, rowFin 147301, rowFin 147302, rowFin 147303, rowFin 147304, rowFin 147305, rowFin 147306, rowFin 147307]

def part006 : List (Fin 149155) := [rowFin 147308, rowFin 147309, rowFin 147310, rowFin 147311, rowFin 147312, rowFin 147313, rowFin 147314, rowFin 147315, rowFin 147316, rowFin 147317]

def part007 : List (Fin 149155) := [rowFin 147318, rowFin 147319, rowFin 147320, rowFin 147321, rowFin 147322, rowFin 147323, rowFin 147324, rowFin 147325, rowFin 147326, rowFin 147327]

def part008 : List (Fin 149155) := [rowFin 147328, rowFin 147329, rowFin 147330, rowFin 147331, rowFin 147332, rowFin 147333, rowFin 147334, rowFin 147335, rowFin 147336, rowFin 147337]

def part009 : List (Fin 149155) := [rowFin 147338, rowFin 147339, rowFin 147340, rowFin 147341, rowFin 147342, rowFin 147343, rowFin 147344, rowFin 147345, rowFin 147346, rowFin 147347]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147248.done (And.intro Row147249.done (And.intro Row147250.done (And.intro Row147251.done (And.intro Row147252.done (And.intro Row147253.done (And.intro Row147254.done (And.intro Row147255.done (And.intro Row147256.done (Row147257.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147258.done (And.intro Row147259.done (And.intro Row147260.done (And.intro Row147261.done (And.intro Row147262.done (And.intro Row147263.done (And.intro Row147264.done (And.intro Row147265.done (And.intro Row147266.done (Row147267.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147268.done (And.intro Row147269.done (And.intro Row147270.done (And.intro Row147271.done (And.intro Row147272.done (And.intro Row147273.done (And.intro Row147274.done (And.intro Row147275.done (And.intro Row147276.done (Row147277.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147278.done (And.intro Row147279.done (And.intro Row147280.done (And.intro Row147281.done (And.intro Row147282.done (And.intro Row147283.done (And.intro Row147284.done (And.intro Row147285.done (And.intro Row147286.done (Row147287.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147288.done (And.intro Row147289.done (And.intro Row147290.done (And.intro Row147291.done (And.intro Row147292.done (And.intro Row147293.done (And.intro Row147294.done (And.intro Row147295.done (And.intro Row147296.done (Row147297.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147298.done (And.intro Row147299.done (And.intro Row147300.done (And.intro Row147301.done (And.intro Row147302.done (And.intro Row147303.done (And.intro Row147304.done (And.intro Row147305.done (And.intro Row147306.done (Row147307.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147308.done (And.intro Row147309.done (And.intro Row147310.done (And.intro Row147311.done (And.intro Row147312.done (And.intro Row147313.done (And.intro Row147314.done (And.intro Row147315.done (And.intro Row147316.done (Row147317.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147318.done (And.intro Row147319.done (And.intro Row147320.done (And.intro Row147321.done (And.intro Row147322.done (And.intro Row147323.done (And.intro Row147324.done (And.intro Row147325.done (And.intro Row147326.done (Row147327.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147328.done (And.intro Row147329.done (And.intro Row147330.done (And.intro Row147331.done (And.intro Row147332.done (And.intro Row147333.done (And.intro Row147334.done (And.intro Row147335.done (And.intro Row147336.done (Row147337.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147338.done (And.intro Row147339.done (And.intro Row147340.done (And.intro Row147341.done (And.intro Row147342.done (And.intro Row147343.done (And.intro Row147344.done (And.intro Row147345.done (And.intro Row147346.done (Row147347.done)))))))))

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
end Elkies28.ScalarShards.G137
