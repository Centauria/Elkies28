import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28R051
import roots.K28R052
import roots.K28R053
import roots.K28R054

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G018
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem051 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C051.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N006.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))

private lemma mem052 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C052.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N006.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))

private lemma mem053 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C053.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N006.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))

private lemma mem054 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C054.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N006.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr h))))))))))))))

namespace Row135348
local instance : Fact (Nat.Prime 108517) := ⟨Elkies28.K28R051.datum076.prime⟩
noncomputable def split : SplitData 108517 where
  t0 := Elkies28.K28R051.datum076.translatedRoot
  t1 := Elkies28.K28R051.datum077.translatedRoot
  t2 := Elkies28.K28R051.datum078.translatedRoot
  exponent := Elkies28.K28R051.datum076.exponent
  root0 := Elkies28.K28R051.datum076.root
  root1 := Elkies28.K28R051.datum077.root
  root2 := Elkies28.K28R051.datum078.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135348)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10293, by decide⟩ ⟨10294, by decide⟩ ⟨10295, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135348) = [(10293, 2), (10294, 2), (10295, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum076 ∈ Elkies28.K28C051.rawData := by simp [Elkies28.K28C051.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum077 ∈ Elkies28.K28C051.rawData := by simp [Elkies28.K28C051.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum078 ∈ Elkies28.K28C051.rawData := by simp [Elkies28.K28C051.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R051.datum076 (mem051 Elkies28.K28R051.datum076 hm0) ⟨10293, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R051.datum077 (mem051 Elkies28.K28R051.datum077 hm1) ⟨10294, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R051.datum078 (mem051 Elkies28.K28R051.datum078 hm2) ⟨10295, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135348

namespace Row135349
local instance : Fact (Nat.Prime 108631) := ⟨Elkies28.K28R051.datum083.prime⟩
noncomputable def split : SplitData 108631 where
  t0 := Elkies28.K28R051.datum083.translatedRoot
  t1 := Elkies28.K28R051.datum084.translatedRoot
  t2 := Elkies28.K28R051.datum085.translatedRoot
  exponent := Elkies28.K28R051.datum083.exponent
  root0 := Elkies28.K28R051.datum083.root
  root1 := Elkies28.K28R051.datum084.root
  root2 := Elkies28.K28R051.datum085.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135349)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10300, by decide⟩ ⟨10301, by decide⟩ ⟨10302, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135349) = [(10300, 2), (10301, 2), (10302, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum083 ∈ Elkies28.K28C051.rawData := by simp [Elkies28.K28C051.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum084 ∈ Elkies28.K28C051.rawData := by simp [Elkies28.K28C051.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum085 ∈ Elkies28.K28C051.rawData := by simp [Elkies28.K28C051.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R051.datum083 (mem051 Elkies28.K28R051.datum083 hm0) ⟨10300, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R051.datum084 (mem051 Elkies28.K28R051.datum084 hm1) ⟨10301, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R051.datum085 (mem051 Elkies28.K28R051.datum085 hm2) ⟨10302, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135349

namespace Row135350
local instance : Fact (Nat.Prime 108643) := ⟨Elkies28.K28R051.datum087.prime⟩
noncomputable def split : SplitData 108643 where
  t0 := Elkies28.K28R051.datum087.translatedRoot
  t1 := Elkies28.K28R051.datum088.translatedRoot
  t2 := Elkies28.K28R051.datum089.translatedRoot
  exponent := Elkies28.K28R051.datum087.exponent
  root0 := Elkies28.K28R051.datum087.root
  root1 := Elkies28.K28R051.datum088.root
  root2 := Elkies28.K28R051.datum089.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135350)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10304, by decide⟩ ⟨10305, by decide⟩ ⟨10306, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135350) = [(10304, 2), (10305, 2), (10306, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum087 ∈ Elkies28.K28C051.rawData := by simp [Elkies28.K28C051.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum088 ∈ Elkies28.K28C051.rawData := by simp [Elkies28.K28C051.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum089 ∈ Elkies28.K28C051.rawData := by simp [Elkies28.K28C051.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R051.datum087 (mem051 Elkies28.K28R051.datum087 hm0) ⟨10304, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R051.datum088 (mem051 Elkies28.K28R051.datum088 hm1) ⟨10305, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R051.datum089 (mem051 Elkies28.K28R051.datum089 hm2) ⟨10306, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135350

namespace Row135351
local instance : Fact (Nat.Prime 108761) := ⟨Elkies28.K28R051.datum095.prime⟩
noncomputable def split : SplitData 108761 where
  t0 := Elkies28.K28R051.datum095.translatedRoot
  t1 := Elkies28.K28R051.datum096.translatedRoot
  t2 := Elkies28.K28R051.datum097.translatedRoot
  exponent := Elkies28.K28R051.datum095.exponent
  root0 := Elkies28.K28R051.datum095.root
  root1 := Elkies28.K28R051.datum096.root
  root2 := Elkies28.K28R051.datum097.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135351)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10312, by decide⟩ ⟨10313, by decide⟩ ⟨10314, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135351) = [(10312, 2), (10313, 2), (10314, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum095 ∈ Elkies28.K28C051.rawData := by simp [Elkies28.K28C051.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum096 ∈ Elkies28.K28C051.rawData := by simp [Elkies28.K28C051.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum097 ∈ Elkies28.K28C051.rawData := by simp [Elkies28.K28C051.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R051.datum095 (mem051 Elkies28.K28R051.datum095 hm0) ⟨10312, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R051.datum096 (mem051 Elkies28.K28R051.datum096 hm1) ⟨10313, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R051.datum097 (mem051 Elkies28.K28R051.datum097 hm2) ⟨10314, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135351

namespace Row135352
local instance : Fact (Nat.Prime 108821) := ⟨Elkies28.K28R051.datum098.prime⟩
noncomputable def split : SplitData 108821 where
  t0 := Elkies28.K28R051.datum098.translatedRoot
  t1 := Elkies28.K28R051.datum099.translatedRoot
  t2 := Elkies28.K28R051.datum100.translatedRoot
  exponent := Elkies28.K28R051.datum098.exponent
  root0 := Elkies28.K28R051.datum098.root
  root1 := Elkies28.K28R051.datum099.root
  root2 := Elkies28.K28R051.datum100.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135352)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10315, by decide⟩ ⟨10316, by decide⟩ ⟨10317, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135352) = [(10315, 2), (10316, 2), (10317, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum098 ∈ Elkies28.K28C051.rawData := by simp [Elkies28.K28C051.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum099 ∈ Elkies28.K28C051.rawData := by simp [Elkies28.K28C051.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum100 ∈ Elkies28.K28C051.rawData := by simp [Elkies28.K28C051.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R051.datum098 (mem051 Elkies28.K28R051.datum098 hm0) ⟨10315, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R051.datum099 (mem051 Elkies28.K28R051.datum099 hm1) ⟨10316, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R051.datum100 (mem051 Elkies28.K28R051.datum100 hm2) ⟨10317, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135352

namespace Row135353
local instance : Fact (Nat.Prime 108893) := ⟨Elkies28.K28R051.datum104.prime⟩
noncomputable def split : SplitData 108893 where
  t0 := Elkies28.K28R051.datum104.translatedRoot
  t1 := Elkies28.K28R051.datum105.translatedRoot
  t2 := Elkies28.K28R051.datum106.translatedRoot
  exponent := Elkies28.K28R051.datum104.exponent
  root0 := Elkies28.K28R051.datum104.root
  root1 := Elkies28.K28R051.datum105.root
  root2 := Elkies28.K28R051.datum106.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135353)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10321, by decide⟩ ⟨10322, by decide⟩ ⟨10323, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135353) = [(10321, 2), (10322, 2), (10323, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum104 ∈ Elkies28.K28C051.rawData := by simp [Elkies28.K28C051.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum105 ∈ Elkies28.K28C051.rawData := by simp [Elkies28.K28C051.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum106 ∈ Elkies28.K28C051.rawData := by simp [Elkies28.K28C051.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R051.datum104 (mem051 Elkies28.K28R051.datum104 hm0) ⟨10321, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R051.datum105 (mem051 Elkies28.K28R051.datum105 hm1) ⟨10322, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R051.datum106 (mem051 Elkies28.K28R051.datum106 hm2) ⟨10323, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135353

namespace Row135354
local instance : Fact (Nat.Prime 108959) := ⟨Elkies28.K28R051.datum112.prime⟩
noncomputable def split : SplitData 108959 where
  t0 := Elkies28.K28R051.datum112.translatedRoot
  t1 := Elkies28.K28R051.datum113.translatedRoot
  t2 := Elkies28.K28R051.datum114.translatedRoot
  exponent := Elkies28.K28R051.datum112.exponent
  root0 := Elkies28.K28R051.datum112.root
  root1 := Elkies28.K28R051.datum113.root
  root2 := Elkies28.K28R051.datum114.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135354)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10329, by decide⟩ ⟨10330, by decide⟩ ⟨10331, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135354) = [(10329, 2), (10330, 2), (10331, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum112 ∈ Elkies28.K28C051.rawData := by simp [Elkies28.K28C051.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum113 ∈ Elkies28.K28C051.rawData := by simp [Elkies28.K28C051.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum114 ∈ Elkies28.K28C051.rawData := by simp [Elkies28.K28C051.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R051.datum112 (mem051 Elkies28.K28R051.datum112 hm0) ⟨10329, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R051.datum113 (mem051 Elkies28.K28R051.datum113 hm1) ⟨10330, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R051.datum114 (mem051 Elkies28.K28R051.datum114 hm2) ⟨10331, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135354

namespace Row135355
local instance : Fact (Nat.Prime 108961) := ⟨Elkies28.K28R051.datum115.prime⟩
noncomputable def split : SplitData 108961 where
  t0 := Elkies28.K28R051.datum115.translatedRoot
  t1 := Elkies28.K28R051.datum116.translatedRoot
  t2 := Elkies28.K28R051.datum117.translatedRoot
  exponent := Elkies28.K28R051.datum115.exponent
  root0 := Elkies28.K28R051.datum115.root
  root1 := Elkies28.K28R051.datum116.root
  root2 := Elkies28.K28R051.datum117.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135355)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10332, by decide⟩ ⟨10333, by decide⟩ ⟨10334, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135355) = [(10332, 2), (10333, 2), (10334, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum115 ∈ Elkies28.K28C051.rawData := by simp [Elkies28.K28C051.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum116 ∈ Elkies28.K28C051.rawData := by simp [Elkies28.K28C051.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum117 ∈ Elkies28.K28C051.rawData := by simp [Elkies28.K28C051.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R051.datum115 (mem051 Elkies28.K28R051.datum115 hm0) ⟨10332, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R051.datum116 (mem051 Elkies28.K28R051.datum116 hm1) ⟨10333, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R051.datum117 (mem051 Elkies28.K28R051.datum117 hm2) ⟨10334, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135355

namespace Row135356
local instance : Fact (Nat.Prime 109201) := ⟨Elkies28.K28R051.datum132.prime⟩
noncomputable def split : SplitData 109201 where
  t0 := Elkies28.K28R051.datum132.translatedRoot
  t1 := Elkies28.K28R051.datum133.translatedRoot
  t2 := Elkies28.K28R051.datum134.translatedRoot
  exponent := Elkies28.K28R051.datum132.exponent
  root0 := Elkies28.K28R051.datum132.root
  root1 := Elkies28.K28R051.datum133.root
  root2 := Elkies28.K28R051.datum134.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135356)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10349, by decide⟩ ⟨10350, by decide⟩ ⟨10351, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135356) = [(10349, 2), (10350, 2), (10351, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum132 ∈ Elkies28.K28C051.rawData := by simp [Elkies28.K28C051.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum133 ∈ Elkies28.K28C051.rawData := by simp [Elkies28.K28C051.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum134 ∈ Elkies28.K28C051.rawData := by simp [Elkies28.K28C051.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R051.datum132 (mem051 Elkies28.K28R051.datum132 hm0) ⟨10349, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R051.datum133 (mem051 Elkies28.K28R051.datum133 hm1) ⟨10350, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R051.datum134 (mem051 Elkies28.K28R051.datum134 hm2) ⟨10351, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135356

namespace Row135357
local instance : Fact (Nat.Prime 109253) := ⟨Elkies28.K28R051.datum135.prime⟩
noncomputable def split : SplitData 109253 where
  t0 := Elkies28.K28R051.datum135.translatedRoot
  t1 := Elkies28.K28R051.datum136.translatedRoot
  t2 := Elkies28.K28R051.datum137.translatedRoot
  exponent := Elkies28.K28R051.datum135.exponent
  root0 := Elkies28.K28R051.datum135.root
  root1 := Elkies28.K28R051.datum136.root
  root2 := Elkies28.K28R051.datum137.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135357)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10352, by decide⟩ ⟨10353, by decide⟩ ⟨10354, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135357) = [(10352, 2), (10353, 2), (10354, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum135 ∈ Elkies28.K28C051.rawData := by simp [Elkies28.K28C051.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum136 ∈ Elkies28.K28C051.rawData := by simp [Elkies28.K28C051.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum137 ∈ Elkies28.K28C051.rawData := by simp [Elkies28.K28C051.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R051.datum135 (mem051 Elkies28.K28R051.datum135 hm0) ⟨10352, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R051.datum136 (mem051 Elkies28.K28R051.datum136 hm1) ⟨10353, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R051.datum137 (mem051 Elkies28.K28R051.datum137 hm2) ⟨10354, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135357

namespace Row135358
local instance : Fact (Nat.Prime 109297) := ⟨Elkies28.K28R051.datum139.prime⟩
noncomputable def split : SplitData 109297 where
  t0 := Elkies28.K28R051.datum139.translatedRoot
  t1 := Elkies28.K28R051.datum140.translatedRoot
  t2 := Elkies28.K28R051.datum141.translatedRoot
  exponent := Elkies28.K28R051.datum139.exponent
  root0 := Elkies28.K28R051.datum139.root
  root1 := Elkies28.K28R051.datum140.root
  root2 := Elkies28.K28R051.datum141.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135358)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10356, by decide⟩ ⟨10357, by decide⟩ ⟨10358, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135358) = [(10356, 2), (10357, 2), (10358, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum139 ∈ Elkies28.K28C051.rawData := by simp [Elkies28.K28C051.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum140 ∈ Elkies28.K28C051.rawData := by simp [Elkies28.K28C051.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum141 ∈ Elkies28.K28C051.rawData := by simp [Elkies28.K28C051.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R051.datum139 (mem051 Elkies28.K28R051.datum139 hm0) ⟨10356, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R051.datum140 (mem051 Elkies28.K28R051.datum140 hm1) ⟨10357, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R051.datum141 (mem051 Elkies28.K28R051.datum141 hm2) ⟨10358, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135358

namespace Row135359
local instance : Fact (Nat.Prime 109313) := ⟨Elkies28.K28R051.datum143.prime⟩
noncomputable def split : SplitData 109313 where
  t0 := Elkies28.K28R051.datum143.translatedRoot
  t1 := Elkies28.K28R051.datum144.translatedRoot
  t2 := Elkies28.K28R051.datum145.translatedRoot
  exponent := Elkies28.K28R051.datum143.exponent
  root0 := Elkies28.K28R051.datum143.root
  root1 := Elkies28.K28R051.datum144.root
  root2 := Elkies28.K28R051.datum145.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135359)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10360, by decide⟩ ⟨10361, by decide⟩ ⟨10362, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135359) = [(10360, 2), (10361, 2), (10362, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum143 ∈ Elkies28.K28C051.rawData := by simp [Elkies28.K28C051.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum144 ∈ Elkies28.K28C051.rawData := by simp [Elkies28.K28C051.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum145 ∈ Elkies28.K28C051.rawData := by simp [Elkies28.K28C051.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R051.datum143 (mem051 Elkies28.K28R051.datum143 hm0) ⟨10360, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R051.datum144 (mem051 Elkies28.K28R051.datum144 hm1) ⟨10361, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R051.datum145 (mem051 Elkies28.K28R051.datum145 hm2) ⟨10362, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135359

namespace Row135360
local instance : Fact (Nat.Prime 109471) := ⟨Elkies28.K28R051.datum155.prime⟩
noncomputable def split : SplitData 109471 where
  t0 := Elkies28.K28R051.datum155.translatedRoot
  t1 := Elkies28.K28R051.datum156.translatedRoot
  t2 := Elkies28.K28R051.datum157.translatedRoot
  exponent := Elkies28.K28R051.datum155.exponent
  root0 := Elkies28.K28R051.datum155.root
  root1 := Elkies28.K28R051.datum156.root
  root2 := Elkies28.K28R051.datum157.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135360)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10372, by decide⟩ ⟨10373, by decide⟩ ⟨10374, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135360) = [(10372, 2), (10373, 2), (10374, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum155 ∈ Elkies28.K28C051.rawData := by simp [Elkies28.K28C051.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum156 ∈ Elkies28.K28C051.rawData := by simp [Elkies28.K28C051.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum157 ∈ Elkies28.K28C051.rawData := by simp [Elkies28.K28C051.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R051.datum155 (mem051 Elkies28.K28R051.datum155 hm0) ⟨10372, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R051.datum156 (mem051 Elkies28.K28R051.datum156 hm1) ⟨10373, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R051.datum157 (mem051 Elkies28.K28R051.datum157 hm2) ⟨10374, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135360

namespace Row135361
local instance : Fact (Nat.Prime 109621) := ⟨Elkies28.K28R051.datum165.prime⟩
noncomputable def split : SplitData 109621 where
  t0 := Elkies28.K28R051.datum165.translatedRoot
  t1 := Elkies28.K28R051.datum166.translatedRoot
  t2 := Elkies28.K28R051.datum167.translatedRoot
  exponent := Elkies28.K28R051.datum165.exponent
  root0 := Elkies28.K28R051.datum165.root
  root1 := Elkies28.K28R051.datum166.root
  root2 := Elkies28.K28R051.datum167.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135361)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10382, by decide⟩ ⟨10383, by decide⟩ ⟨10384, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135361) = [(10382, 2), (10383, 2), (10384, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum165 ∈ Elkies28.K28C051.rawData := by simp [Elkies28.K28C051.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum166 ∈ Elkies28.K28C051.rawData := by simp [Elkies28.K28C051.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum167 ∈ Elkies28.K28C051.rawData := by simp [Elkies28.K28C051.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R051.datum165 (mem051 Elkies28.K28R051.datum165 hm0) ⟨10382, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R051.datum166 (mem051 Elkies28.K28R051.datum166 hm1) ⟨10383, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R051.datum167 (mem051 Elkies28.K28R051.datum167 hm2) ⟨10384, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135361

namespace Row135362
local instance : Fact (Nat.Prime 109639) := ⟨Elkies28.K28R051.datum168.prime⟩
noncomputable def split : SplitData 109639 where
  t0 := Elkies28.K28R051.datum168.translatedRoot
  t1 := Elkies28.K28R051.datum169.translatedRoot
  t2 := Elkies28.K28R051.datum170.translatedRoot
  exponent := Elkies28.K28R051.datum168.exponent
  root0 := Elkies28.K28R051.datum168.root
  root1 := Elkies28.K28R051.datum169.root
  root2 := Elkies28.K28R051.datum170.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135362)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10385, by decide⟩ ⟨10386, by decide⟩ ⟨10387, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135362) = [(10385, 2), (10386, 2), (10387, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum168 ∈ Elkies28.K28C051.rawData := by simp [Elkies28.K28C051.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum169 ∈ Elkies28.K28C051.rawData := by simp [Elkies28.K28C051.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum170 ∈ Elkies28.K28C051.rawData := by simp [Elkies28.K28C051.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R051.datum168 (mem051 Elkies28.K28R051.datum168 hm0) ⟨10385, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R051.datum169 (mem051 Elkies28.K28R051.datum169 hm1) ⟨10386, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R051.datum170 (mem051 Elkies28.K28R051.datum170 hm2) ⟨10387, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135362

namespace Row135363
local instance : Fact (Nat.Prime 109721) := ⟨Elkies28.K28R051.datum175.prime⟩
noncomputable def split : SplitData 109721 where
  t0 := Elkies28.K28R051.datum175.translatedRoot
  t1 := Elkies28.K28R051.datum176.translatedRoot
  t2 := Elkies28.K28R051.datum177.translatedRoot
  exponent := Elkies28.K28R051.datum175.exponent
  root0 := Elkies28.K28R051.datum175.root
  root1 := Elkies28.K28R051.datum176.root
  root2 := Elkies28.K28R051.datum177.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135363)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10392, by decide⟩ ⟨10393, by decide⟩ ⟨10394, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135363) = [(10392, 2), (10393, 2), (10394, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum175 ∈ Elkies28.K28C051.rawData := by simp [Elkies28.K28C051.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum176 ∈ Elkies28.K28C051.rawData := by simp [Elkies28.K28C051.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum177 ∈ Elkies28.K28C051.rawData := by simp [Elkies28.K28C051.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R051.datum175 (mem051 Elkies28.K28R051.datum175 hm0) ⟨10392, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R051.datum176 (mem051 Elkies28.K28R051.datum176 hm1) ⟨10393, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R051.datum177 (mem051 Elkies28.K28R051.datum177 hm2) ⟨10394, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135363

namespace Row135364
local instance : Fact (Nat.Prime 109741) := ⟨Elkies28.K28R051.datum178.prime⟩
noncomputable def split : SplitData 109741 where
  t0 := Elkies28.K28R051.datum178.translatedRoot
  t1 := Elkies28.K28R051.datum179.translatedRoot
  t2 := Elkies28.K28R051.datum180.translatedRoot
  exponent := Elkies28.K28R051.datum178.exponent
  root0 := Elkies28.K28R051.datum178.root
  root1 := Elkies28.K28R051.datum179.root
  root2 := Elkies28.K28R051.datum180.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135364)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10395, by decide⟩ ⟨10396, by decide⟩ ⟨10397, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135364) = [(10395, 2), (10396, 2), (10397, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum178 ∈ Elkies28.K28C051.rawData := by simp [Elkies28.K28C051.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum179 ∈ Elkies28.K28C051.rawData := by simp [Elkies28.K28C051.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum180 ∈ Elkies28.K28C051.rawData := by simp [Elkies28.K28C051.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R051.datum178 (mem051 Elkies28.K28R051.datum178 hm0) ⟨10395, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R051.datum179 (mem051 Elkies28.K28R051.datum179 hm1) ⟨10396, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R051.datum180 (mem051 Elkies28.K28R051.datum180 hm2) ⟨10397, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135364

namespace Row135365
local instance : Fact (Nat.Prime 109751) := ⟨Elkies28.K28R051.datum181.prime⟩
noncomputable def split : SplitData 109751 where
  t0 := Elkies28.K28R051.datum181.translatedRoot
  t1 := Elkies28.K28R051.datum182.translatedRoot
  t2 := Elkies28.K28R051.datum183.translatedRoot
  exponent := Elkies28.K28R051.datum181.exponent
  root0 := Elkies28.K28R051.datum181.root
  root1 := Elkies28.K28R051.datum182.root
  root2 := Elkies28.K28R051.datum183.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135365)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10398, by decide⟩ ⟨10399, by decide⟩ ⟨10400, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135365) = [(10398, 2), (10399, 2), (10400, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum181 ∈ Elkies28.K28C051.rawData := by simp [Elkies28.K28C051.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum182 ∈ Elkies28.K28C051.rawData := by simp [Elkies28.K28C051.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum183 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R051.datum181 (mem051 Elkies28.K28R051.datum181 hm0) ⟨10398, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R051.datum182 (mem051 Elkies28.K28R051.datum182 hm1) ⟨10399, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R051.datum183 (mem052 Elkies28.K28R051.datum183 hm2) ⟨10400, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135365

namespace Row135366
local instance : Fact (Nat.Prime 109807) := ⟨Elkies28.K28R051.datum185.prime⟩
noncomputable def split : SplitData 109807 where
  t0 := Elkies28.K28R051.datum185.translatedRoot
  t1 := Elkies28.K28R051.datum186.translatedRoot
  t2 := Elkies28.K28R051.datum187.translatedRoot
  exponent := Elkies28.K28R051.datum185.exponent
  root0 := Elkies28.K28R051.datum185.root
  root1 := Elkies28.K28R051.datum186.root
  root2 := Elkies28.K28R051.datum187.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135366)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10402, by decide⟩ ⟨10403, by decide⟩ ⟨10404, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135366) = [(10402, 2), (10403, 2), (10404, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum185 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum186 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum187 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R051.datum185 (mem052 Elkies28.K28R051.datum185 hm0) ⟨10402, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R051.datum186 (mem052 Elkies28.K28R051.datum186 hm1) ⟨10403, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R051.datum187 (mem052 Elkies28.K28R051.datum187 hm2) ⟨10404, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135366

namespace Row135367
local instance : Fact (Nat.Prime 109829) := ⟨Elkies28.K28R051.datum188.prime⟩
noncomputable def split : SplitData 109829 where
  t0 := Elkies28.K28R051.datum188.translatedRoot
  t1 := Elkies28.K28R051.datum189.translatedRoot
  t2 := Elkies28.K28R051.datum190.translatedRoot
  exponent := Elkies28.K28R051.datum188.exponent
  root0 := Elkies28.K28R051.datum188.root
  root1 := Elkies28.K28R051.datum189.root
  root2 := Elkies28.K28R051.datum190.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135367)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10405, by decide⟩ ⟨10406, by decide⟩ ⟨10407, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135367) = [(10405, 2), (10406, 2), (10407, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum188 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum189 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum190 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R051.datum188 (mem052 Elkies28.K28R051.datum188 hm0) ⟨10405, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R051.datum189 (mem052 Elkies28.K28R051.datum189 hm1) ⟨10406, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R051.datum190 (mem052 Elkies28.K28R051.datum190 hm2) ⟨10407, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135367

namespace Row135368
local instance : Fact (Nat.Prime 109961) := ⟨Elkies28.K28R051.datum198.prime⟩
noncomputable def split : SplitData 109961 where
  t0 := Elkies28.K28R051.datum198.translatedRoot
  t1 := Elkies28.K28R051.datum199.translatedRoot
  t2 := Elkies28.K28R052.datum000.translatedRoot
  exponent := Elkies28.K28R051.datum198.exponent
  root0 := Elkies28.K28R051.datum198.root
  root1 := Elkies28.K28R051.datum199.root
  root2 := Elkies28.K28R052.datum000.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135368)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10415, by decide⟩ ⟨10416, by decide⟩ ⟨10417, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135368) = [(10415, 2), (10416, 2), (10417, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum198 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum199 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum000 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R051.datum198 (mem052 Elkies28.K28R051.datum198 hm0) ⟨10415, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R051.datum199 (mem052 Elkies28.K28R051.datum199 hm1) ⟨10416, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R052.datum000 (mem052 Elkies28.K28R052.datum000 hm2) ⟨10417, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135368

namespace Row135369
local instance : Fact (Nat.Prime 110017) := ⟨Elkies28.K28R052.datum001.prime⟩
noncomputable def split : SplitData 110017 where
  t0 := Elkies28.K28R052.datum001.translatedRoot
  t1 := Elkies28.K28R052.datum002.translatedRoot
  t2 := Elkies28.K28R052.datum003.translatedRoot
  exponent := Elkies28.K28R052.datum001.exponent
  root0 := Elkies28.K28R052.datum001.root
  root1 := Elkies28.K28R052.datum002.root
  root2 := Elkies28.K28R052.datum003.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135369)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10418, by decide⟩ ⟨10419, by decide⟩ ⟨10420, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135369) = [(10418, 2), (10419, 2), (10420, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum001 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum002 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum003 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R052.datum001 (mem052 Elkies28.K28R052.datum001 hm0) ⟨10418, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R052.datum002 (mem052 Elkies28.K28R052.datum002 hm1) ⟨10419, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R052.datum003 (mem052 Elkies28.K28R052.datum003 hm2) ⟨10420, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135369

namespace Row135370
local instance : Fact (Nat.Prime 110083) := ⟨Elkies28.K28R052.datum009.prime⟩
noncomputable def split : SplitData 110083 where
  t0 := Elkies28.K28R052.datum009.translatedRoot
  t1 := Elkies28.K28R052.datum010.translatedRoot
  t2 := Elkies28.K28R052.datum011.translatedRoot
  exponent := Elkies28.K28R052.datum009.exponent
  root0 := Elkies28.K28R052.datum009.root
  root1 := Elkies28.K28R052.datum010.root
  root2 := Elkies28.K28R052.datum011.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135370)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10426, by decide⟩ ⟨10427, by decide⟩ ⟨10428, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135370) = [(10426, 2), (10427, 2), (10428, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum009 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum010 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum011 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R052.datum009 (mem052 Elkies28.K28R052.datum009 hm0) ⟨10426, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R052.datum010 (mem052 Elkies28.K28R052.datum010 hm1) ⟨10427, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R052.datum011 (mem052 Elkies28.K28R052.datum011 hm2) ⟨10428, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135370

namespace Row135371
local instance : Fact (Nat.Prime 110221) := ⟨Elkies28.K28R052.datum013.prime⟩
noncomputable def split : SplitData 110221 where
  t0 := Elkies28.K28R052.datum013.translatedRoot
  t1 := Elkies28.K28R052.datum014.translatedRoot
  t2 := Elkies28.K28R052.datum015.translatedRoot
  exponent := Elkies28.K28R052.datum013.exponent
  root0 := Elkies28.K28R052.datum013.root
  root1 := Elkies28.K28R052.datum014.root
  root2 := Elkies28.K28R052.datum015.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135371)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10430, by decide⟩ ⟨10431, by decide⟩ ⟨10432, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135371) = [(10430, 2), (10431, 2), (10432, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum013 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum014 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum015 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R052.datum013 (mem052 Elkies28.K28R052.datum013 hm0) ⟨10430, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R052.datum014 (mem052 Elkies28.K28R052.datum014 hm1) ⟨10431, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R052.datum015 (mem052 Elkies28.K28R052.datum015 hm2) ⟨10432, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135371

namespace Row135372
local instance : Fact (Nat.Prime 110359) := ⟨Elkies28.K28R052.datum025.prime⟩
noncomputable def split : SplitData 110359 where
  t0 := Elkies28.K28R052.datum025.translatedRoot
  t1 := Elkies28.K28R052.datum026.translatedRoot
  t2 := Elkies28.K28R052.datum027.translatedRoot
  exponent := Elkies28.K28R052.datum025.exponent
  root0 := Elkies28.K28R052.datum025.root
  root1 := Elkies28.K28R052.datum026.root
  root2 := Elkies28.K28R052.datum027.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135372)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10442, by decide⟩ ⟨10443, by decide⟩ ⟨10444, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135372) = [(10442, 2), (10443, 2), (10444, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum025 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum026 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum027 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R052.datum025 (mem052 Elkies28.K28R052.datum025 hm0) ⟨10442, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R052.datum026 (mem052 Elkies28.K28R052.datum026 hm1) ⟨10443, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R052.datum027 (mem052 Elkies28.K28R052.datum027 hm2) ⟨10444, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135372

namespace Row135373
local instance : Fact (Nat.Prime 110437) := ⟨Elkies28.K28R052.datum029.prime⟩
noncomputable def split : SplitData 110437 where
  t0 := Elkies28.K28R052.datum029.translatedRoot
  t1 := Elkies28.K28R052.datum030.translatedRoot
  t2 := Elkies28.K28R052.datum031.translatedRoot
  exponent := Elkies28.K28R052.datum029.exponent
  root0 := Elkies28.K28R052.datum029.root
  root1 := Elkies28.K28R052.datum030.root
  root2 := Elkies28.K28R052.datum031.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135373)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10446, by decide⟩ ⟨10447, by decide⟩ ⟨10448, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135373) = [(10446, 2), (10447, 2), (10448, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum029 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum030 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum031 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R052.datum029 (mem052 Elkies28.K28R052.datum029 hm0) ⟨10446, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R052.datum030 (mem052 Elkies28.K28R052.datum030 hm1) ⟨10447, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R052.datum031 (mem052 Elkies28.K28R052.datum031 hm2) ⟨10448, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135373

namespace Row135374
local instance : Fact (Nat.Prime 110503) := ⟨Elkies28.K28R052.datum034.prime⟩
noncomputable def split : SplitData 110503 where
  t0 := Elkies28.K28R052.datum034.translatedRoot
  t1 := Elkies28.K28R052.datum035.translatedRoot
  t2 := Elkies28.K28R052.datum036.translatedRoot
  exponent := Elkies28.K28R052.datum034.exponent
  root0 := Elkies28.K28R052.datum034.root
  root1 := Elkies28.K28R052.datum035.root
  root2 := Elkies28.K28R052.datum036.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135374)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10451, by decide⟩ ⟨10452, by decide⟩ ⟨10453, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135374) = [(10451, 2), (10452, 2), (10453, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum034 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum035 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum036 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R052.datum034 (mem052 Elkies28.K28R052.datum034 hm0) ⟨10451, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R052.datum035 (mem052 Elkies28.K28R052.datum035 hm1) ⟨10452, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R052.datum036 (mem052 Elkies28.K28R052.datum036 hm2) ⟨10453, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135374

namespace Row135375
local instance : Fact (Nat.Prime 110563) := ⟨Elkies28.K28R052.datum040.prime⟩
noncomputable def split : SplitData 110563 where
  t0 := Elkies28.K28R052.datum040.translatedRoot
  t1 := Elkies28.K28R052.datum041.translatedRoot
  t2 := Elkies28.K28R052.datum042.translatedRoot
  exponent := Elkies28.K28R052.datum040.exponent
  root0 := Elkies28.K28R052.datum040.root
  root1 := Elkies28.K28R052.datum041.root
  root2 := Elkies28.K28R052.datum042.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135375)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10457, by decide⟩ ⟨10458, by decide⟩ ⟨10459, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135375) = [(10457, 2), (10458, 2), (10459, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum040 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum041 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum042 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R052.datum040 (mem052 Elkies28.K28R052.datum040 hm0) ⟨10457, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R052.datum041 (mem052 Elkies28.K28R052.datum041 hm1) ⟨10458, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R052.datum042 (mem052 Elkies28.K28R052.datum042 hm2) ⟨10459, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135375

namespace Row135376
local instance : Fact (Nat.Prime 110603) := ⟨Elkies28.K28R052.datum047.prime⟩
noncomputable def split : SplitData 110603 where
  t0 := Elkies28.K28R052.datum047.translatedRoot
  t1 := Elkies28.K28R052.datum048.translatedRoot
  t2 := Elkies28.K28R052.datum049.translatedRoot
  exponent := Elkies28.K28R052.datum047.exponent
  root0 := Elkies28.K28R052.datum047.root
  root1 := Elkies28.K28R052.datum048.root
  root2 := Elkies28.K28R052.datum049.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135376)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10464, by decide⟩ ⟨10465, by decide⟩ ⟨10466, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135376) = [(10464, 2), (10465, 2), (10466, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum047 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum048 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum049 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R052.datum047 (mem052 Elkies28.K28R052.datum047 hm0) ⟨10464, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R052.datum048 (mem052 Elkies28.K28R052.datum048 hm1) ⟨10465, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R052.datum049 (mem052 Elkies28.K28R052.datum049 hm2) ⟨10466, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135376

namespace Row135377
local instance : Fact (Nat.Prime 110641) := ⟨Elkies28.K28R052.datum052.prime⟩
noncomputable def split : SplitData 110641 where
  t0 := Elkies28.K28R052.datum052.translatedRoot
  t1 := Elkies28.K28R052.datum053.translatedRoot
  t2 := Elkies28.K28R052.datum054.translatedRoot
  exponent := Elkies28.K28R052.datum052.exponent
  root0 := Elkies28.K28R052.datum052.root
  root1 := Elkies28.K28R052.datum053.root
  root2 := Elkies28.K28R052.datum054.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135377)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10469, by decide⟩ ⟨10470, by decide⟩ ⟨10471, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135377) = [(10469, 2), (10470, 2), (10471, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum052 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum053 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum054 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R052.datum052 (mem052 Elkies28.K28R052.datum052 hm0) ⟨10469, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R052.datum053 (mem052 Elkies28.K28R052.datum053 hm1) ⟨10470, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R052.datum054 (mem052 Elkies28.K28R052.datum054 hm2) ⟨10471, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135377

namespace Row135378
local instance : Fact (Nat.Prime 110647) := ⟨Elkies28.K28R052.datum055.prime⟩
noncomputable def split : SplitData 110647 where
  t0 := Elkies28.K28R052.datum055.translatedRoot
  t1 := Elkies28.K28R052.datum056.translatedRoot
  t2 := Elkies28.K28R052.datum057.translatedRoot
  exponent := Elkies28.K28R052.datum055.exponent
  root0 := Elkies28.K28R052.datum055.root
  root1 := Elkies28.K28R052.datum056.root
  root2 := Elkies28.K28R052.datum057.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135378)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10472, by decide⟩ ⟨10473, by decide⟩ ⟨10474, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135378) = [(10472, 2), (10473, 2), (10474, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum055 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum056 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum057 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R052.datum055 (mem052 Elkies28.K28R052.datum055 hm0) ⟨10472, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R052.datum056 (mem052 Elkies28.K28R052.datum056 hm1) ⟨10473, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R052.datum057 (mem052 Elkies28.K28R052.datum057 hm2) ⟨10474, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135378

namespace Row135379
local instance : Fact (Nat.Prime 110681) := ⟨Elkies28.K28R052.datum059.prime⟩
noncomputable def split : SplitData 110681 where
  t0 := Elkies28.K28R052.datum059.translatedRoot
  t1 := Elkies28.K28R052.datum060.translatedRoot
  t2 := Elkies28.K28R052.datum061.translatedRoot
  exponent := Elkies28.K28R052.datum059.exponent
  root0 := Elkies28.K28R052.datum059.root
  root1 := Elkies28.K28R052.datum060.root
  root2 := Elkies28.K28R052.datum061.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135379)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10476, by decide⟩ ⟨10477, by decide⟩ ⟨10478, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135379) = [(10476, 2), (10477, 2), (10478, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum059 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum060 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum061 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R052.datum059 (mem052 Elkies28.K28R052.datum059 hm0) ⟨10476, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R052.datum060 (mem052 Elkies28.K28R052.datum060 hm1) ⟨10477, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R052.datum061 (mem052 Elkies28.K28R052.datum061 hm2) ⟨10478, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135379

namespace Row135380
local instance : Fact (Nat.Prime 110711) := ⟨Elkies28.K28R052.datum062.prime⟩
noncomputable def split : SplitData 110711 where
  t0 := Elkies28.K28R052.datum062.translatedRoot
  t1 := Elkies28.K28R052.datum063.translatedRoot
  t2 := Elkies28.K28R052.datum064.translatedRoot
  exponent := Elkies28.K28R052.datum062.exponent
  root0 := Elkies28.K28R052.datum062.root
  root1 := Elkies28.K28R052.datum063.root
  root2 := Elkies28.K28R052.datum064.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135380)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10479, by decide⟩ ⟨10480, by decide⟩ ⟨10481, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135380) = [(10479, 2), (10480, 2), (10481, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum062 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum063 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum064 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R052.datum062 (mem052 Elkies28.K28R052.datum062 hm0) ⟨10479, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R052.datum063 (mem052 Elkies28.K28R052.datum063 hm1) ⟨10480, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R052.datum064 (mem052 Elkies28.K28R052.datum064 hm2) ⟨10481, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135380

namespace Row135381
local instance : Fact (Nat.Prime 110731) := ⟨Elkies28.K28R052.datum066.prime⟩
noncomputable def split : SplitData 110731 where
  t0 := Elkies28.K28R052.datum066.translatedRoot
  t1 := Elkies28.K28R052.datum067.translatedRoot
  t2 := Elkies28.K28R052.datum068.translatedRoot
  exponent := Elkies28.K28R052.datum066.exponent
  root0 := Elkies28.K28R052.datum066.root
  root1 := Elkies28.K28R052.datum067.root
  root2 := Elkies28.K28R052.datum068.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135381)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10483, by decide⟩ ⟨10484, by decide⟩ ⟨10485, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135381) = [(10483, 2), (10484, 2), (10485, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum066 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum067 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum068 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R052.datum066 (mem052 Elkies28.K28R052.datum066 hm0) ⟨10483, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R052.datum067 (mem052 Elkies28.K28R052.datum067 hm1) ⟨10484, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R052.datum068 (mem052 Elkies28.K28R052.datum068 hm2) ⟨10485, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135381

namespace Row135382
local instance : Fact (Nat.Prime 110879) := ⟨Elkies28.K28R052.datum076.prime⟩
noncomputable def split : SplitData 110879 where
  t0 := Elkies28.K28R052.datum076.translatedRoot
  t1 := Elkies28.K28R052.datum077.translatedRoot
  t2 := Elkies28.K28R052.datum078.translatedRoot
  exponent := Elkies28.K28R052.datum076.exponent
  root0 := Elkies28.K28R052.datum076.root
  root1 := Elkies28.K28R052.datum077.root
  root2 := Elkies28.K28R052.datum078.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135382)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10493, by decide⟩ ⟨10494, by decide⟩ ⟨10495, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135382) = [(10493, 2), (10494, 2), (10495, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum076 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum077 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum078 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R052.datum076 (mem052 Elkies28.K28R052.datum076 hm0) ⟨10493, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R052.datum077 (mem052 Elkies28.K28R052.datum077 hm1) ⟨10494, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R052.datum078 (mem052 Elkies28.K28R052.datum078 hm2) ⟨10495, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135382

namespace Row135383
local instance : Fact (Nat.Prime 111029) := ⟨Elkies28.K28R052.datum086.prime⟩
noncomputable def split : SplitData 111029 where
  t0 := Elkies28.K28R052.datum086.translatedRoot
  t1 := Elkies28.K28R052.datum087.translatedRoot
  t2 := Elkies28.K28R052.datum088.translatedRoot
  exponent := Elkies28.K28R052.datum086.exponent
  root0 := Elkies28.K28R052.datum086.root
  root1 := Elkies28.K28R052.datum087.root
  root2 := Elkies28.K28R052.datum088.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135383)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10503, by decide⟩ ⟨10504, by decide⟩ ⟨10505, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135383) = [(10503, 2), (10504, 2), (10505, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum086 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum087 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum088 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R052.datum086 (mem052 Elkies28.K28R052.datum086 hm0) ⟨10503, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R052.datum087 (mem052 Elkies28.K28R052.datum087 hm1) ⟨10504, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R052.datum088 (mem052 Elkies28.K28R052.datum088 hm2) ⟨10505, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135383

namespace Row135384
local instance : Fact (Nat.Prime 111049) := ⟨Elkies28.K28R052.datum090.prime⟩
noncomputable def split : SplitData 111049 where
  t0 := Elkies28.K28R052.datum090.translatedRoot
  t1 := Elkies28.K28R052.datum091.translatedRoot
  t2 := Elkies28.K28R052.datum092.translatedRoot
  exponent := Elkies28.K28R052.datum090.exponent
  root0 := Elkies28.K28R052.datum090.root
  root1 := Elkies28.K28R052.datum091.root
  root2 := Elkies28.K28R052.datum092.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135384)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10507, by decide⟩ ⟨10508, by decide⟩ ⟨10509, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135384) = [(10507, 2), (10508, 2), (10509, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum090 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum091 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum092 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R052.datum090 (mem052 Elkies28.K28R052.datum090 hm0) ⟨10507, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R052.datum091 (mem052 Elkies28.K28R052.datum091 hm1) ⟨10508, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R052.datum092 (mem052 Elkies28.K28R052.datum092 hm2) ⟨10509, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135384

namespace Row135385
local instance : Fact (Nat.Prime 111109) := ⟨Elkies28.K28R052.datum095.prime⟩
noncomputable def split : SplitData 111109 where
  t0 := Elkies28.K28R052.datum095.translatedRoot
  t1 := Elkies28.K28R052.datum096.translatedRoot
  t2 := Elkies28.K28R052.datum097.translatedRoot
  exponent := Elkies28.K28R052.datum095.exponent
  root0 := Elkies28.K28R052.datum095.root
  root1 := Elkies28.K28R052.datum096.root
  root2 := Elkies28.K28R052.datum097.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135385)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10512, by decide⟩ ⟨10513, by decide⟩ ⟨10514, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135385) = [(10512, 2), (10513, 2), (10514, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum095 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum096 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum097 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R052.datum095 (mem052 Elkies28.K28R052.datum095 hm0) ⟨10512, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R052.datum096 (mem052 Elkies28.K28R052.datum096 hm1) ⟨10513, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R052.datum097 (mem052 Elkies28.K28R052.datum097 hm2) ⟨10514, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135385

namespace Row135386
local instance : Fact (Nat.Prime 111187) := ⟨Elkies28.K28R052.datum101.prime⟩
noncomputable def split : SplitData 111187 where
  t0 := Elkies28.K28R052.datum101.translatedRoot
  t1 := Elkies28.K28R052.datum102.translatedRoot
  t2 := Elkies28.K28R052.datum103.translatedRoot
  exponent := Elkies28.K28R052.datum101.exponent
  root0 := Elkies28.K28R052.datum101.root
  root1 := Elkies28.K28R052.datum102.root
  root2 := Elkies28.K28R052.datum103.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135386)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10518, by decide⟩ ⟨10519, by decide⟩ ⟨10520, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135386) = [(10518, 2), (10519, 2), (10520, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum101 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum102 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum103 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R052.datum101 (mem052 Elkies28.K28R052.datum101 hm0) ⟨10518, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R052.datum102 (mem052 Elkies28.K28R052.datum102 hm1) ⟨10519, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R052.datum103 (mem052 Elkies28.K28R052.datum103 hm2) ⟨10520, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135386

namespace Row135387
local instance : Fact (Nat.Prime 111253) := ⟨Elkies28.K28R052.datum106.prime⟩
noncomputable def split : SplitData 111253 where
  t0 := Elkies28.K28R052.datum106.translatedRoot
  t1 := Elkies28.K28R052.datum107.translatedRoot
  t2 := Elkies28.K28R052.datum108.translatedRoot
  exponent := Elkies28.K28R052.datum106.exponent
  root0 := Elkies28.K28R052.datum106.root
  root1 := Elkies28.K28R052.datum107.root
  root2 := Elkies28.K28R052.datum108.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135387)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10523, by decide⟩ ⟨10524, by decide⟩ ⟨10525, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135387) = [(10523, 2), (10524, 2), (10525, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum106 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum107 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum108 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R052.datum106 (mem052 Elkies28.K28R052.datum106 hm0) ⟨10523, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R052.datum107 (mem052 Elkies28.K28R052.datum107 hm1) ⟨10524, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R052.datum108 (mem052 Elkies28.K28R052.datum108 hm2) ⟨10525, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135387

namespace Row135388
local instance : Fact (Nat.Prime 111269) := ⟨Elkies28.K28R052.datum110.prime⟩
noncomputable def split : SplitData 111269 where
  t0 := Elkies28.K28R052.datum110.translatedRoot
  t1 := Elkies28.K28R052.datum111.translatedRoot
  t2 := Elkies28.K28R052.datum112.translatedRoot
  exponent := Elkies28.K28R052.datum110.exponent
  root0 := Elkies28.K28R052.datum110.root
  root1 := Elkies28.K28R052.datum111.root
  root2 := Elkies28.K28R052.datum112.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135388)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10527, by decide⟩ ⟨10528, by decide⟩ ⟨10529, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135388) = [(10527, 2), (10528, 2), (10529, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum110 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum111 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum112 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R052.datum110 (mem052 Elkies28.K28R052.datum110 hm0) ⟨10527, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R052.datum111 (mem052 Elkies28.K28R052.datum111 hm1) ⟨10528, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R052.datum112 (mem052 Elkies28.K28R052.datum112 hm2) ⟨10529, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135388

namespace Row135389
local instance : Fact (Nat.Prime 111533) := ⟨Elkies28.K28R052.datum123.prime⟩
noncomputable def split : SplitData 111533 where
  t0 := Elkies28.K28R052.datum123.translatedRoot
  t1 := Elkies28.K28R052.datum124.translatedRoot
  t2 := Elkies28.K28R052.datum125.translatedRoot
  exponent := Elkies28.K28R052.datum123.exponent
  root0 := Elkies28.K28R052.datum123.root
  root1 := Elkies28.K28R052.datum124.root
  root2 := Elkies28.K28R052.datum125.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135389)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10540, by decide⟩ ⟨10541, by decide⟩ ⟨10542, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135389) = [(10540, 2), (10541, 2), (10542, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum123 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum124 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum125 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R052.datum123 (mem052 Elkies28.K28R052.datum123 hm0) ⟨10540, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R052.datum124 (mem052 Elkies28.K28R052.datum124 hm1) ⟨10541, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R052.datum125 (mem052 Elkies28.K28R052.datum125 hm2) ⟨10542, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135389

namespace Row135390
local instance : Fact (Nat.Prime 111637) := ⟨Elkies28.K28R052.datum132.prime⟩
noncomputable def split : SplitData 111637 where
  t0 := Elkies28.K28R052.datum132.translatedRoot
  t1 := Elkies28.K28R052.datum133.translatedRoot
  t2 := Elkies28.K28R052.datum134.translatedRoot
  exponent := Elkies28.K28R052.datum132.exponent
  root0 := Elkies28.K28R052.datum132.root
  root1 := Elkies28.K28R052.datum133.root
  root2 := Elkies28.K28R052.datum134.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135390)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10549, by decide⟩ ⟨10550, by decide⟩ ⟨10551, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135390) = [(10549, 2), (10550, 2), (10551, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum132 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum133 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum134 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R052.datum132 (mem052 Elkies28.K28R052.datum132 hm0) ⟨10549, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R052.datum133 (mem052 Elkies28.K28R052.datum133 hm1) ⟨10550, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R052.datum134 (mem052 Elkies28.K28R052.datum134 hm2) ⟨10551, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135390

namespace Row135391
local instance : Fact (Nat.Prime 111659) := ⟨Elkies28.K28R052.datum136.prime⟩
noncomputable def split : SplitData 111659 where
  t0 := Elkies28.K28R052.datum136.translatedRoot
  t1 := Elkies28.K28R052.datum137.translatedRoot
  t2 := Elkies28.K28R052.datum138.translatedRoot
  exponent := Elkies28.K28R052.datum136.exponent
  root0 := Elkies28.K28R052.datum136.root
  root1 := Elkies28.K28R052.datum137.root
  root2 := Elkies28.K28R052.datum138.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135391)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10553, by decide⟩ ⟨10554, by decide⟩ ⟨10555, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135391) = [(10553, 2), (10554, 2), (10555, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum136 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum137 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum138 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R052.datum136 (mem052 Elkies28.K28R052.datum136 hm0) ⟨10553, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R052.datum137 (mem052 Elkies28.K28R052.datum137 hm1) ⟨10554, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R052.datum138 (mem052 Elkies28.K28R052.datum138 hm2) ⟨10555, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135391

namespace Row135392
local instance : Fact (Nat.Prime 111667) := ⟨Elkies28.K28R052.datum139.prime⟩
noncomputable def split : SplitData 111667 where
  t0 := Elkies28.K28R052.datum139.translatedRoot
  t1 := Elkies28.K28R052.datum140.translatedRoot
  t2 := Elkies28.K28R052.datum141.translatedRoot
  exponent := Elkies28.K28R052.datum139.exponent
  root0 := Elkies28.K28R052.datum139.root
  root1 := Elkies28.K28R052.datum140.root
  root2 := Elkies28.K28R052.datum141.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135392)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10556, by decide⟩ ⟨10557, by decide⟩ ⟨10558, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135392) = [(10556, 2), (10557, 2), (10558, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum139 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum140 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum141 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R052.datum139 (mem052 Elkies28.K28R052.datum139 hm0) ⟨10556, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R052.datum140 (mem052 Elkies28.K28R052.datum140 hm1) ⟨10557, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R052.datum141 (mem052 Elkies28.K28R052.datum141 hm2) ⟨10558, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135392

namespace Row135393
local instance : Fact (Nat.Prime 111773) := ⟨Elkies28.K28R052.datum147.prime⟩
noncomputable def split : SplitData 111773 where
  t0 := Elkies28.K28R052.datum147.translatedRoot
  t1 := Elkies28.K28R052.datum148.translatedRoot
  t2 := Elkies28.K28R052.datum149.translatedRoot
  exponent := Elkies28.K28R052.datum147.exponent
  root0 := Elkies28.K28R052.datum147.root
  root1 := Elkies28.K28R052.datum148.root
  root2 := Elkies28.K28R052.datum149.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135393)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10564, by decide⟩ ⟨10565, by decide⟩ ⟨10566, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135393) = [(10564, 2), (10565, 2), (10566, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum147 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum148 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum149 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R052.datum147 (mem052 Elkies28.K28R052.datum147 hm0) ⟨10564, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R052.datum148 (mem052 Elkies28.K28R052.datum148 hm1) ⟨10565, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R052.datum149 (mem052 Elkies28.K28R052.datum149 hm2) ⟨10566, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135393

namespace Row135394
local instance : Fact (Nat.Prime 111779) := ⟨Elkies28.K28R052.datum150.prime⟩
noncomputable def split : SplitData 111779 where
  t0 := Elkies28.K28R052.datum150.translatedRoot
  t1 := Elkies28.K28R052.datum151.translatedRoot
  t2 := Elkies28.K28R052.datum152.translatedRoot
  exponent := Elkies28.K28R052.datum150.exponent
  root0 := Elkies28.K28R052.datum150.root
  root1 := Elkies28.K28R052.datum151.root
  root2 := Elkies28.K28R052.datum152.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135394)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10567, by decide⟩ ⟨10568, by decide⟩ ⟨10569, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135394) = [(10567, 2), (10568, 2), (10569, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum150 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum151 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum152 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R052.datum150 (mem052 Elkies28.K28R052.datum150 hm0) ⟨10567, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R052.datum151 (mem052 Elkies28.K28R052.datum151 hm1) ⟨10568, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R052.datum152 (mem052 Elkies28.K28R052.datum152 hm2) ⟨10569, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135394

namespace Row135395
local instance : Fact (Nat.Prime 111857) := ⟨Elkies28.K28R052.datum158.prime⟩
noncomputable def split : SplitData 111857 where
  t0 := Elkies28.K28R052.datum158.translatedRoot
  t1 := Elkies28.K28R052.datum159.translatedRoot
  t2 := Elkies28.K28R052.datum160.translatedRoot
  exponent := Elkies28.K28R052.datum158.exponent
  root0 := Elkies28.K28R052.datum158.root
  root1 := Elkies28.K28R052.datum159.root
  root2 := Elkies28.K28R052.datum160.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135395)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10575, by decide⟩ ⟨10576, by decide⟩ ⟨10577, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135395) = [(10575, 2), (10576, 2), (10577, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum158 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum159 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum160 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R052.datum158 (mem052 Elkies28.K28R052.datum158 hm0) ⟨10575, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R052.datum159 (mem052 Elkies28.K28R052.datum159 hm1) ⟨10576, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R052.datum160 (mem052 Elkies28.K28R052.datum160 hm2) ⟨10577, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135395

namespace Row135396
local instance : Fact (Nat.Prime 111863) := ⟨Elkies28.K28R052.datum161.prime⟩
noncomputable def split : SplitData 111863 where
  t0 := Elkies28.K28R052.datum161.translatedRoot
  t1 := Elkies28.K28R052.datum162.translatedRoot
  t2 := Elkies28.K28R052.datum163.translatedRoot
  exponent := Elkies28.K28R052.datum161.exponent
  root0 := Elkies28.K28R052.datum161.root
  root1 := Elkies28.K28R052.datum162.root
  root2 := Elkies28.K28R052.datum163.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135396)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10578, by decide⟩ ⟨10579, by decide⟩ ⟨10580, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135396) = [(10578, 2), (10579, 2), (10580, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum161 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum162 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum163 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R052.datum161 (mem052 Elkies28.K28R052.datum161 hm0) ⟨10578, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R052.datum162 (mem052 Elkies28.K28R052.datum162 hm1) ⟨10579, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R052.datum163 (mem052 Elkies28.K28R052.datum163 hm2) ⟨10580, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135396

namespace Row135397
local instance : Fact (Nat.Prime 111871) := ⟨Elkies28.K28R052.datum164.prime⟩
noncomputable def split : SplitData 111871 where
  t0 := Elkies28.K28R052.datum164.translatedRoot
  t1 := Elkies28.K28R052.datum165.translatedRoot
  t2 := Elkies28.K28R052.datum166.translatedRoot
  exponent := Elkies28.K28R052.datum164.exponent
  root0 := Elkies28.K28R052.datum164.root
  root1 := Elkies28.K28R052.datum165.root
  root2 := Elkies28.K28R052.datum166.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135397)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10581, by decide⟩ ⟨10582, by decide⟩ ⟨10583, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135397) = [(10581, 2), (10582, 2), (10583, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum164 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum165 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum166 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R052.datum164 (mem052 Elkies28.K28R052.datum164 hm0) ⟨10581, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R052.datum165 (mem052 Elkies28.K28R052.datum165 hm1) ⟨10582, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R052.datum166 (mem052 Elkies28.K28R052.datum166 hm2) ⟨10583, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135397

namespace Row135398
local instance : Fact (Nat.Prime 111893) := ⟨Elkies28.K28R052.datum167.prime⟩
noncomputable def split : SplitData 111893 where
  t0 := Elkies28.K28R052.datum167.translatedRoot
  t1 := Elkies28.K28R052.datum168.translatedRoot
  t2 := Elkies28.K28R052.datum169.translatedRoot
  exponent := Elkies28.K28R052.datum167.exponent
  root0 := Elkies28.K28R052.datum167.root
  root1 := Elkies28.K28R052.datum168.root
  root2 := Elkies28.K28R052.datum169.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135398)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10584, by decide⟩ ⟨10585, by decide⟩ ⟨10586, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135398) = [(10584, 2), (10585, 2), (10586, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum167 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum168 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum169 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R052.datum167 (mem052 Elkies28.K28R052.datum167 hm0) ⟨10584, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R052.datum168 (mem052 Elkies28.K28R052.datum168 hm1) ⟨10585, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R052.datum169 (mem052 Elkies28.K28R052.datum169 hm2) ⟨10586, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135398

namespace Row135399
local instance : Fact (Nat.Prime 111973) := ⟨Elkies28.K28R052.datum172.prime⟩
noncomputable def split : SplitData 111973 where
  t0 := Elkies28.K28R052.datum172.translatedRoot
  t1 := Elkies28.K28R052.datum173.translatedRoot
  t2 := Elkies28.K28R052.datum174.translatedRoot
  exponent := Elkies28.K28R052.datum172.exponent
  root0 := Elkies28.K28R052.datum172.root
  root1 := Elkies28.K28R052.datum173.root
  root2 := Elkies28.K28R052.datum174.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135399)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10589, by decide⟩ ⟨10590, by decide⟩ ⟨10591, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135399) = [(10589, 2), (10590, 2), (10591, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum172 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum173 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum174 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R052.datum172 (mem052 Elkies28.K28R052.datum172 hm0) ⟨10589, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R052.datum173 (mem052 Elkies28.K28R052.datum173 hm1) ⟨10590, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R052.datum174 (mem052 Elkies28.K28R052.datum174 hm2) ⟨10591, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135399

namespace Row135400
local instance : Fact (Nat.Prime 112019) := ⟨Elkies28.K28R052.datum177.prime⟩
noncomputable def split : SplitData 112019 where
  t0 := Elkies28.K28R052.datum177.translatedRoot
  t1 := Elkies28.K28R052.datum178.translatedRoot
  t2 := Elkies28.K28R052.datum179.translatedRoot
  exponent := Elkies28.K28R052.datum177.exponent
  root0 := Elkies28.K28R052.datum177.root
  root1 := Elkies28.K28R052.datum178.root
  root2 := Elkies28.K28R052.datum179.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135400)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10594, by decide⟩ ⟨10595, by decide⟩ ⟨10596, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135400) = [(10594, 2), (10595, 2), (10596, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum177 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum178 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum179 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R052.datum177 (mem052 Elkies28.K28R052.datum177 hm0) ⟨10594, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R052.datum178 (mem052 Elkies28.K28R052.datum178 hm1) ⟨10595, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R052.datum179 (mem052 Elkies28.K28R052.datum179 hm2) ⟨10596, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135400

namespace Row135401
local instance : Fact (Nat.Prime 112061) := ⟨Elkies28.K28R052.datum181.prime⟩
noncomputable def split : SplitData 112061 where
  t0 := Elkies28.K28R052.datum181.translatedRoot
  t1 := Elkies28.K28R052.datum182.translatedRoot
  t2 := Elkies28.K28R052.datum183.translatedRoot
  exponent := Elkies28.K28R052.datum181.exponent
  root0 := Elkies28.K28R052.datum181.root
  root1 := Elkies28.K28R052.datum182.root
  root2 := Elkies28.K28R052.datum183.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135401)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10598, by decide⟩ ⟨10599, by decide⟩ ⟨10600, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135401) = [(10598, 2), (10599, 2), (10600, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum181 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum182 ∈ Elkies28.K28C052.rawData := by simp [Elkies28.K28C052.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum183 ∈ Elkies28.K28C053.rawData := by simp [Elkies28.K28C053.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R052.datum181 (mem052 Elkies28.K28R052.datum181 hm0) ⟨10598, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R052.datum182 (mem052 Elkies28.K28R052.datum182 hm1) ⟨10599, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R052.datum183 (mem053 Elkies28.K28R052.datum183 hm2) ⟨10600, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135401

namespace Row135402
local instance : Fact (Nat.Prime 112253) := ⟨Elkies28.K28R052.datum192.prime⟩
noncomputable def split : SplitData 112253 where
  t0 := Elkies28.K28R052.datum192.translatedRoot
  t1 := Elkies28.K28R052.datum193.translatedRoot
  t2 := Elkies28.K28R052.datum194.translatedRoot
  exponent := Elkies28.K28R052.datum192.exponent
  root0 := Elkies28.K28R052.datum192.root
  root1 := Elkies28.K28R052.datum193.root
  root2 := Elkies28.K28R052.datum194.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135402)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10609, by decide⟩ ⟨10610, by decide⟩ ⟨10611, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135402) = [(10609, 2), (10610, 2), (10611, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum192 ∈ Elkies28.K28C053.rawData := by simp [Elkies28.K28C053.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum193 ∈ Elkies28.K28C053.rawData := by simp [Elkies28.K28C053.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum194 ∈ Elkies28.K28C053.rawData := by simp [Elkies28.K28C053.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R052.datum192 (mem053 Elkies28.K28R052.datum192 hm0) ⟨10609, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R052.datum193 (mem053 Elkies28.K28R052.datum193 hm1) ⟨10610, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R052.datum194 (mem053 Elkies28.K28R052.datum194 hm2) ⟨10611, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135402

namespace Row135403
local instance : Fact (Nat.Prime 112261) := ⟨Elkies28.K28R052.datum195.prime⟩
noncomputable def split : SplitData 112261 where
  t0 := Elkies28.K28R052.datum195.translatedRoot
  t1 := Elkies28.K28R052.datum196.translatedRoot
  t2 := Elkies28.K28R052.datum197.translatedRoot
  exponent := Elkies28.K28R052.datum195.exponent
  root0 := Elkies28.K28R052.datum195.root
  root1 := Elkies28.K28R052.datum196.root
  root2 := Elkies28.K28R052.datum197.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135403)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10612, by decide⟩ ⟨10613, by decide⟩ ⟨10614, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135403) = [(10612, 2), (10613, 2), (10614, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum195 ∈ Elkies28.K28C053.rawData := by simp [Elkies28.K28C053.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum196 ∈ Elkies28.K28C053.rawData := by simp [Elkies28.K28C053.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum197 ∈ Elkies28.K28C053.rawData := by simp [Elkies28.K28C053.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R052.datum195 (mem053 Elkies28.K28R052.datum195 hm0) ⟨10612, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R052.datum196 (mem053 Elkies28.K28R052.datum196 hm1) ⟨10613, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R052.datum197 (mem053 Elkies28.K28R052.datum197 hm2) ⟨10614, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135403

namespace Row135404
local instance : Fact (Nat.Prime 112339) := ⟨Elkies28.K28R053.datum005.prime⟩
noncomputable def split : SplitData 112339 where
  t0 := Elkies28.K28R053.datum005.translatedRoot
  t1 := Elkies28.K28R053.datum006.translatedRoot
  t2 := Elkies28.K28R053.datum007.translatedRoot
  exponent := Elkies28.K28R053.datum005.exponent
  root0 := Elkies28.K28R053.datum005.root
  root1 := Elkies28.K28R053.datum006.root
  root2 := Elkies28.K28R053.datum007.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135404)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10622, by decide⟩ ⟨10623, by decide⟩ ⟨10624, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135404) = [(10622, 2), (10623, 2), (10624, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum005 ∈ Elkies28.K28C053.rawData := by simp [Elkies28.K28C053.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum006 ∈ Elkies28.K28C053.rawData := by simp [Elkies28.K28C053.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum007 ∈ Elkies28.K28C053.rawData := by simp [Elkies28.K28C053.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R053.datum005 (mem053 Elkies28.K28R053.datum005 hm0) ⟨10622, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R053.datum006 (mem053 Elkies28.K28R053.datum006 hm1) ⟨10623, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R053.datum007 (mem053 Elkies28.K28R053.datum007 hm2) ⟨10624, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135404

namespace Row135405
local instance : Fact (Nat.Prime 112349) := ⟨Elkies28.K28R053.datum008.prime⟩
noncomputable def split : SplitData 112349 where
  t0 := Elkies28.K28R053.datum008.translatedRoot
  t1 := Elkies28.K28R053.datum009.translatedRoot
  t2 := Elkies28.K28R053.datum010.translatedRoot
  exponent := Elkies28.K28R053.datum008.exponent
  root0 := Elkies28.K28R053.datum008.root
  root1 := Elkies28.K28R053.datum009.root
  root2 := Elkies28.K28R053.datum010.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135405)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10625, by decide⟩ ⟨10626, by decide⟩ ⟨10627, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135405) = [(10625, 2), (10626, 2), (10627, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum008 ∈ Elkies28.K28C053.rawData := by simp [Elkies28.K28C053.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum009 ∈ Elkies28.K28C053.rawData := by simp [Elkies28.K28C053.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum010 ∈ Elkies28.K28C053.rawData := by simp [Elkies28.K28C053.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R053.datum008 (mem053 Elkies28.K28R053.datum008 hm0) ⟨10625, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R053.datum009 (mem053 Elkies28.K28R053.datum009 hm1) ⟨10626, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R053.datum010 (mem053 Elkies28.K28R053.datum010 hm2) ⟨10627, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135405

namespace Row135406
local instance : Fact (Nat.Prime 112543) := ⟨Elkies28.K28R053.datum014.prime⟩
noncomputable def split : SplitData 112543 where
  t0 := Elkies28.K28R053.datum014.translatedRoot
  t1 := Elkies28.K28R053.datum015.translatedRoot
  t2 := Elkies28.K28R053.datum016.translatedRoot
  exponent := Elkies28.K28R053.datum014.exponent
  root0 := Elkies28.K28R053.datum014.root
  root1 := Elkies28.K28R053.datum015.root
  root2 := Elkies28.K28R053.datum016.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135406)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10631, by decide⟩ ⟨10632, by decide⟩ ⟨10633, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135406) = [(10631, 2), (10632, 2), (10633, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum014 ∈ Elkies28.K28C053.rawData := by simp [Elkies28.K28C053.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum015 ∈ Elkies28.K28C053.rawData := by simp [Elkies28.K28C053.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum016 ∈ Elkies28.K28C053.rawData := by simp [Elkies28.K28C053.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R053.datum014 (mem053 Elkies28.K28R053.datum014 hm0) ⟨10631, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R053.datum015 (mem053 Elkies28.K28R053.datum015 hm1) ⟨10632, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R053.datum016 (mem053 Elkies28.K28R053.datum016 hm2) ⟨10633, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135406

namespace Row135407
local instance : Fact (Nat.Prime 112621) := ⟨Elkies28.K28R053.datum022.prime⟩
noncomputable def split : SplitData 112621 where
  t0 := Elkies28.K28R053.datum022.translatedRoot
  t1 := Elkies28.K28R053.datum023.translatedRoot
  t2 := Elkies28.K28R053.datum024.translatedRoot
  exponent := Elkies28.K28R053.datum022.exponent
  root0 := Elkies28.K28R053.datum022.root
  root1 := Elkies28.K28R053.datum023.root
  root2 := Elkies28.K28R053.datum024.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135407)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10639, by decide⟩ ⟨10640, by decide⟩ ⟨10641, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135407) = [(10639, 2), (10640, 2), (10641, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum022 ∈ Elkies28.K28C053.rawData := by simp [Elkies28.K28C053.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum023 ∈ Elkies28.K28C053.rawData := by simp [Elkies28.K28C053.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum024 ∈ Elkies28.K28C053.rawData := by simp [Elkies28.K28C053.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R053.datum022 (mem053 Elkies28.K28R053.datum022 hm0) ⟨10639, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R053.datum023 (mem053 Elkies28.K28R053.datum023 hm1) ⟨10640, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R053.datum024 (mem053 Elkies28.K28R053.datum024 hm2) ⟨10641, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135407

namespace Row135408
local instance : Fact (Nat.Prime 112663) := ⟨Elkies28.K28R053.datum026.prime⟩
noncomputable def split : SplitData 112663 where
  t0 := Elkies28.K28R053.datum026.translatedRoot
  t1 := Elkies28.K28R053.datum027.translatedRoot
  t2 := Elkies28.K28R053.datum028.translatedRoot
  exponent := Elkies28.K28R053.datum026.exponent
  root0 := Elkies28.K28R053.datum026.root
  root1 := Elkies28.K28R053.datum027.root
  root2 := Elkies28.K28R053.datum028.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135408)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10643, by decide⟩ ⟨10644, by decide⟩ ⟨10645, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135408) = [(10643, 2), (10644, 2), (10645, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum026 ∈ Elkies28.K28C053.rawData := by simp [Elkies28.K28C053.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum027 ∈ Elkies28.K28C053.rawData := by simp [Elkies28.K28C053.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum028 ∈ Elkies28.K28C053.rawData := by simp [Elkies28.K28C053.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R053.datum026 (mem053 Elkies28.K28R053.datum026 hm0) ⟨10643, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R053.datum027 (mem053 Elkies28.K28R053.datum027 hm1) ⟨10644, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R053.datum028 (mem053 Elkies28.K28R053.datum028 hm2) ⟨10645, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135408

namespace Row135409
local instance : Fact (Nat.Prime 112757) := ⟨Elkies28.K28R053.datum031.prime⟩
noncomputable def split : SplitData 112757 where
  t0 := Elkies28.K28R053.datum031.translatedRoot
  t1 := Elkies28.K28R053.datum032.translatedRoot
  t2 := Elkies28.K28R053.datum033.translatedRoot
  exponent := Elkies28.K28R053.datum031.exponent
  root0 := Elkies28.K28R053.datum031.root
  root1 := Elkies28.K28R053.datum032.root
  root2 := Elkies28.K28R053.datum033.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135409)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10648, by decide⟩ ⟨10649, by decide⟩ ⟨10650, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135409) = [(10648, 2), (10649, 2), (10650, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum031 ∈ Elkies28.K28C053.rawData := by simp [Elkies28.K28C053.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum032 ∈ Elkies28.K28C053.rawData := by simp [Elkies28.K28C053.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum033 ∈ Elkies28.K28C053.rawData := by simp [Elkies28.K28C053.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R053.datum031 (mem053 Elkies28.K28R053.datum031 hm0) ⟨10648, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R053.datum032 (mem053 Elkies28.K28R053.datum032 hm1) ⟨10649, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R053.datum033 (mem053 Elkies28.K28R053.datum033 hm2) ⟨10650, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135409

namespace Row135410
local instance : Fact (Nat.Prime 113123) := ⟨Elkies28.K28R053.datum054.prime⟩
noncomputable def split : SplitData 113123 where
  t0 := Elkies28.K28R053.datum054.translatedRoot
  t1 := Elkies28.K28R053.datum055.translatedRoot
  t2 := Elkies28.K28R053.datum056.translatedRoot
  exponent := Elkies28.K28R053.datum054.exponent
  root0 := Elkies28.K28R053.datum054.root
  root1 := Elkies28.K28R053.datum055.root
  root2 := Elkies28.K28R053.datum056.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135410)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10671, by decide⟩ ⟨10672, by decide⟩ ⟨10673, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135410) = [(10671, 2), (10672, 2), (10673, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum054 ∈ Elkies28.K28C053.rawData := by simp [Elkies28.K28C053.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum055 ∈ Elkies28.K28C053.rawData := by simp [Elkies28.K28C053.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum056 ∈ Elkies28.K28C053.rawData := by simp [Elkies28.K28C053.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R053.datum054 (mem053 Elkies28.K28R053.datum054 hm0) ⟨10671, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R053.datum055 (mem053 Elkies28.K28R053.datum055 hm1) ⟨10672, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R053.datum056 (mem053 Elkies28.K28R053.datum056 hm2) ⟨10673, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135410

namespace Row135411
local instance : Fact (Nat.Prime 113159) := ⟨Elkies28.K28R053.datum060.prime⟩
noncomputable def split : SplitData 113159 where
  t0 := Elkies28.K28R053.datum060.translatedRoot
  t1 := Elkies28.K28R053.datum061.translatedRoot
  t2 := Elkies28.K28R053.datum062.translatedRoot
  exponent := Elkies28.K28R053.datum060.exponent
  root0 := Elkies28.K28R053.datum060.root
  root1 := Elkies28.K28R053.datum061.root
  root2 := Elkies28.K28R053.datum062.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135411)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10677, by decide⟩ ⟨10678, by decide⟩ ⟨10679, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135411) = [(10677, 2), (10678, 2), (10679, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum060 ∈ Elkies28.K28C053.rawData := by simp [Elkies28.K28C053.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum061 ∈ Elkies28.K28C053.rawData := by simp [Elkies28.K28C053.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum062 ∈ Elkies28.K28C053.rawData := by simp [Elkies28.K28C053.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R053.datum060 (mem053 Elkies28.K28R053.datum060 hm0) ⟨10677, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R053.datum061 (mem053 Elkies28.K28R053.datum061 hm1) ⟨10678, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R053.datum062 (mem053 Elkies28.K28R053.datum062 hm2) ⟨10679, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135411

namespace Row135412
local instance : Fact (Nat.Prime 113279) := ⟨Elkies28.K28R053.datum070.prime⟩
noncomputable def split : SplitData 113279 where
  t0 := Elkies28.K28R053.datum070.translatedRoot
  t1 := Elkies28.K28R053.datum071.translatedRoot
  t2 := Elkies28.K28R053.datum072.translatedRoot
  exponent := Elkies28.K28R053.datum070.exponent
  root0 := Elkies28.K28R053.datum070.root
  root1 := Elkies28.K28R053.datum071.root
  root2 := Elkies28.K28R053.datum072.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135412)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10687, by decide⟩ ⟨10688, by decide⟩ ⟨10689, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135412) = [(10687, 2), (10688, 2), (10689, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum070 ∈ Elkies28.K28C053.rawData := by simp [Elkies28.K28C053.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum071 ∈ Elkies28.K28C053.rawData := by simp [Elkies28.K28C053.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum072 ∈ Elkies28.K28C053.rawData := by simp [Elkies28.K28C053.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R053.datum070 (mem053 Elkies28.K28R053.datum070 hm0) ⟨10687, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R053.datum071 (mem053 Elkies28.K28R053.datum071 hm1) ⟨10688, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R053.datum072 (mem053 Elkies28.K28R053.datum072 hm2) ⟨10689, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135412

namespace Row135413
local instance : Fact (Nat.Prime 113363) := ⟨Elkies28.K28R053.datum076.prime⟩
noncomputable def split : SplitData 113363 where
  t0 := Elkies28.K28R053.datum076.translatedRoot
  t1 := Elkies28.K28R053.datum077.translatedRoot
  t2 := Elkies28.K28R053.datum078.translatedRoot
  exponent := Elkies28.K28R053.datum076.exponent
  root0 := Elkies28.K28R053.datum076.root
  root1 := Elkies28.K28R053.datum077.root
  root2 := Elkies28.K28R053.datum078.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135413)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10693, by decide⟩ ⟨10694, by decide⟩ ⟨10695, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135413) = [(10693, 2), (10694, 2), (10695, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum076 ∈ Elkies28.K28C053.rawData := by simp [Elkies28.K28C053.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum077 ∈ Elkies28.K28C053.rawData := by simp [Elkies28.K28C053.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum078 ∈ Elkies28.K28C053.rawData := by simp [Elkies28.K28C053.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R053.datum076 (mem053 Elkies28.K28R053.datum076 hm0) ⟨10693, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R053.datum077 (mem053 Elkies28.K28R053.datum077 hm1) ⟨10694, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R053.datum078 (mem053 Elkies28.K28R053.datum078 hm2) ⟨10695, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135413

namespace Row135414
local instance : Fact (Nat.Prime 113567) := ⟨Elkies28.K28R053.datum088.prime⟩
noncomputable def split : SplitData 113567 where
  t0 := Elkies28.K28R053.datum088.translatedRoot
  t1 := Elkies28.K28R053.datum089.translatedRoot
  t2 := Elkies28.K28R053.datum090.translatedRoot
  exponent := Elkies28.K28R053.datum088.exponent
  root0 := Elkies28.K28R053.datum088.root
  root1 := Elkies28.K28R053.datum089.root
  root2 := Elkies28.K28R053.datum090.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135414)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10705, by decide⟩ ⟨10706, by decide⟩ ⟨10707, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135414) = [(10705, 2), (10706, 2), (10707, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum088 ∈ Elkies28.K28C053.rawData := by simp [Elkies28.K28C053.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum089 ∈ Elkies28.K28C053.rawData := by simp [Elkies28.K28C053.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum090 ∈ Elkies28.K28C053.rawData := by simp [Elkies28.K28C053.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R053.datum088 (mem053 Elkies28.K28R053.datum088 hm0) ⟨10705, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R053.datum089 (mem053 Elkies28.K28R053.datum089 hm1) ⟨10706, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R053.datum090 (mem053 Elkies28.K28R053.datum090 hm2) ⟨10707, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135414

namespace Row135415
local instance : Fact (Nat.Prime 113683) := ⟨Elkies28.K28R053.datum093.prime⟩
noncomputable def split : SplitData 113683 where
  t0 := Elkies28.K28R053.datum093.translatedRoot
  t1 := Elkies28.K28R053.datum094.translatedRoot
  t2 := Elkies28.K28R053.datum095.translatedRoot
  exponent := Elkies28.K28R053.datum093.exponent
  root0 := Elkies28.K28R053.datum093.root
  root1 := Elkies28.K28R053.datum094.root
  root2 := Elkies28.K28R053.datum095.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135415)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10710, by decide⟩ ⟨10711, by decide⟩ ⟨10712, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135415) = [(10710, 2), (10711, 2), (10712, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum093 ∈ Elkies28.K28C053.rawData := by simp [Elkies28.K28C053.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum094 ∈ Elkies28.K28C053.rawData := by simp [Elkies28.K28C053.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum095 ∈ Elkies28.K28C053.rawData := by simp [Elkies28.K28C053.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R053.datum093 (mem053 Elkies28.K28R053.datum093 hm0) ⟨10710, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R053.datum094 (mem053 Elkies28.K28R053.datum094 hm1) ⟨10711, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R053.datum095 (mem053 Elkies28.K28R053.datum095 hm2) ⟨10712, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135415

namespace Row135416
local instance : Fact (Nat.Prime 113717) := ⟨Elkies28.K28R053.datum096.prime⟩
noncomputable def split : SplitData 113717 where
  t0 := Elkies28.K28R053.datum096.translatedRoot
  t1 := Elkies28.K28R053.datum097.translatedRoot
  t2 := Elkies28.K28R053.datum098.translatedRoot
  exponent := Elkies28.K28R053.datum096.exponent
  root0 := Elkies28.K28R053.datum096.root
  root1 := Elkies28.K28R053.datum097.root
  root2 := Elkies28.K28R053.datum098.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135416)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10713, by decide⟩ ⟨10714, by decide⟩ ⟨10715, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135416) = [(10713, 2), (10714, 2), (10715, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum096 ∈ Elkies28.K28C053.rawData := by simp [Elkies28.K28C053.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum097 ∈ Elkies28.K28C053.rawData := by simp [Elkies28.K28C053.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum098 ∈ Elkies28.K28C053.rawData := by simp [Elkies28.K28C053.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R053.datum096 (mem053 Elkies28.K28R053.datum096 hm0) ⟨10713, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R053.datum097 (mem053 Elkies28.K28R053.datum097 hm1) ⟨10714, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R053.datum098 (mem053 Elkies28.K28R053.datum098 hm2) ⟨10715, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135416

namespace Row135417
local instance : Fact (Nat.Prime 113719) := ⟨Elkies28.K28R053.datum099.prime⟩
noncomputable def split : SplitData 113719 where
  t0 := Elkies28.K28R053.datum099.translatedRoot
  t1 := Elkies28.K28R053.datum100.translatedRoot
  t2 := Elkies28.K28R053.datum101.translatedRoot
  exponent := Elkies28.K28R053.datum099.exponent
  root0 := Elkies28.K28R053.datum099.root
  root1 := Elkies28.K28R053.datum100.root
  root2 := Elkies28.K28R053.datum101.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135417)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10716, by decide⟩ ⟨10717, by decide⟩ ⟨10718, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135417) = [(10716, 2), (10717, 2), (10718, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum099 ∈ Elkies28.K28C053.rawData := by simp [Elkies28.K28C053.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum100 ∈ Elkies28.K28C053.rawData := by simp [Elkies28.K28C053.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum101 ∈ Elkies28.K28C053.rawData := by simp [Elkies28.K28C053.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R053.datum099 (mem053 Elkies28.K28R053.datum099 hm0) ⟨10716, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R053.datum100 (mem053 Elkies28.K28R053.datum100 hm1) ⟨10717, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R053.datum101 (mem053 Elkies28.K28R053.datum101 hm2) ⟨10718, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135417

namespace Row135418
local instance : Fact (Nat.Prime 113777) := ⟨Elkies28.K28R053.datum106.prime⟩
noncomputable def split : SplitData 113777 where
  t0 := Elkies28.K28R053.datum106.translatedRoot
  t1 := Elkies28.K28R053.datum107.translatedRoot
  t2 := Elkies28.K28R053.datum108.translatedRoot
  exponent := Elkies28.K28R053.datum106.exponent
  root0 := Elkies28.K28R053.datum106.root
  root1 := Elkies28.K28R053.datum107.root
  root2 := Elkies28.K28R053.datum108.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135418)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10723, by decide⟩ ⟨10724, by decide⟩ ⟨10725, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135418) = [(10723, 2), (10724, 2), (10725, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum106 ∈ Elkies28.K28C053.rawData := by simp [Elkies28.K28C053.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum107 ∈ Elkies28.K28C053.rawData := by simp [Elkies28.K28C053.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum108 ∈ Elkies28.K28C053.rawData := by simp [Elkies28.K28C053.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R053.datum106 (mem053 Elkies28.K28R053.datum106 hm0) ⟨10723, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R053.datum107 (mem053 Elkies28.K28R053.datum107 hm1) ⟨10724, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R053.datum108 (mem053 Elkies28.K28R053.datum108 hm2) ⟨10725, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135418

namespace Row135419
local instance : Fact (Nat.Prime 113783) := ⟨Elkies28.K28R053.datum110.prime⟩
noncomputable def split : SplitData 113783 where
  t0 := Elkies28.K28R053.datum110.translatedRoot
  t1 := Elkies28.K28R053.datum111.translatedRoot
  t2 := Elkies28.K28R053.datum112.translatedRoot
  exponent := Elkies28.K28R053.datum110.exponent
  root0 := Elkies28.K28R053.datum110.root
  root1 := Elkies28.K28R053.datum111.root
  root2 := Elkies28.K28R053.datum112.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135419)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10727, by decide⟩ ⟨10728, by decide⟩ ⟨10729, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135419) = [(10727, 2), (10728, 2), (10729, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum110 ∈ Elkies28.K28C053.rawData := by simp [Elkies28.K28C053.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum111 ∈ Elkies28.K28C053.rawData := by simp [Elkies28.K28C053.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum112 ∈ Elkies28.K28C053.rawData := by simp [Elkies28.K28C053.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R053.datum110 (mem053 Elkies28.K28R053.datum110 hm0) ⟨10727, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R053.datum111 (mem053 Elkies28.K28R053.datum111 hm1) ⟨10728, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R053.datum112 (mem053 Elkies28.K28R053.datum112 hm2) ⟨10729, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135419

namespace Row135420
local instance : Fact (Nat.Prime 113891) := ⟨Elkies28.K28R053.datum118.prime⟩
noncomputable def split : SplitData 113891 where
  t0 := Elkies28.K28R053.datum118.translatedRoot
  t1 := Elkies28.K28R053.datum119.translatedRoot
  t2 := Elkies28.K28R053.datum120.translatedRoot
  exponent := Elkies28.K28R053.datum118.exponent
  root0 := Elkies28.K28R053.datum118.root
  root1 := Elkies28.K28R053.datum119.root
  root2 := Elkies28.K28R053.datum120.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135420)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10735, by decide⟩ ⟨10736, by decide⟩ ⟨10737, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135420) = [(10735, 2), (10736, 2), (10737, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum118 ∈ Elkies28.K28C053.rawData := by simp [Elkies28.K28C053.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum119 ∈ Elkies28.K28C053.rawData := by simp [Elkies28.K28C053.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum120 ∈ Elkies28.K28C053.rawData := by simp [Elkies28.K28C053.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R053.datum118 (mem053 Elkies28.K28R053.datum118 hm0) ⟨10735, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R053.datum119 (mem053 Elkies28.K28R053.datum119 hm1) ⟨10736, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R053.datum120 (mem053 Elkies28.K28R053.datum120 hm2) ⟨10737, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135420

namespace Row135421
local instance : Fact (Nat.Prime 113903) := ⟨Elkies28.K28R053.datum122.prime⟩
noncomputable def split : SplitData 113903 where
  t0 := Elkies28.K28R053.datum122.translatedRoot
  t1 := Elkies28.K28R053.datum123.translatedRoot
  t2 := Elkies28.K28R053.datum124.translatedRoot
  exponent := Elkies28.K28R053.datum122.exponent
  root0 := Elkies28.K28R053.datum122.root
  root1 := Elkies28.K28R053.datum123.root
  root2 := Elkies28.K28R053.datum124.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135421)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10739, by decide⟩ ⟨10740, by decide⟩ ⟨10741, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135421) = [(10739, 2), (10740, 2), (10741, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum122 ∈ Elkies28.K28C053.rawData := by simp [Elkies28.K28C053.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum123 ∈ Elkies28.K28C053.rawData := by simp [Elkies28.K28C053.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum124 ∈ Elkies28.K28C053.rawData := by simp [Elkies28.K28C053.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R053.datum122 (mem053 Elkies28.K28R053.datum122 hm0) ⟨10739, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R053.datum123 (mem053 Elkies28.K28R053.datum123 hm1) ⟨10740, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R053.datum124 (mem053 Elkies28.K28R053.datum124 hm2) ⟨10741, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135421

namespace Row135422
local instance : Fact (Nat.Prime 113957) := ⟨Elkies28.K28R053.datum126.prime⟩
noncomputable def split : SplitData 113957 where
  t0 := Elkies28.K28R053.datum126.translatedRoot
  t1 := Elkies28.K28R053.datum127.translatedRoot
  t2 := Elkies28.K28R053.datum128.translatedRoot
  exponent := Elkies28.K28R053.datum126.exponent
  root0 := Elkies28.K28R053.datum126.root
  root1 := Elkies28.K28R053.datum127.root
  root2 := Elkies28.K28R053.datum128.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135422)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10743, by decide⟩ ⟨10744, by decide⟩ ⟨10745, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135422) = [(10743, 2), (10744, 2), (10745, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum126 ∈ Elkies28.K28C053.rawData := by simp [Elkies28.K28C053.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum127 ∈ Elkies28.K28C053.rawData := by simp [Elkies28.K28C053.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum128 ∈ Elkies28.K28C053.rawData := by simp [Elkies28.K28C053.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R053.datum126 (mem053 Elkies28.K28R053.datum126 hm0) ⟨10743, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R053.datum127 (mem053 Elkies28.K28R053.datum127 hm1) ⟨10744, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R053.datum128 (mem053 Elkies28.K28R053.datum128 hm2) ⟨10745, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135422

namespace Row135423
local instance : Fact (Nat.Prime 114077) := ⟨Elkies28.K28R053.datum136.prime⟩
noncomputable def split : SplitData 114077 where
  t0 := Elkies28.K28R053.datum136.translatedRoot
  t1 := Elkies28.K28R053.datum137.translatedRoot
  t2 := Elkies28.K28R053.datum138.translatedRoot
  exponent := Elkies28.K28R053.datum136.exponent
  root0 := Elkies28.K28R053.datum136.root
  root1 := Elkies28.K28R053.datum137.root
  root2 := Elkies28.K28R053.datum138.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135423)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10753, by decide⟩ ⟨10754, by decide⟩ ⟨10755, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135423) = [(10753, 2), (10754, 2), (10755, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum136 ∈ Elkies28.K28C053.rawData := by simp [Elkies28.K28C053.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum137 ∈ Elkies28.K28C053.rawData := by simp [Elkies28.K28C053.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum138 ∈ Elkies28.K28C053.rawData := by simp [Elkies28.K28C053.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R053.datum136 (mem053 Elkies28.K28R053.datum136 hm0) ⟨10753, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R053.datum137 (mem053 Elkies28.K28R053.datum137 hm1) ⟨10754, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R053.datum138 (mem053 Elkies28.K28R053.datum138 hm2) ⟨10755, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135423

namespace Row135424
local instance : Fact (Nat.Prime 114089) := ⟨Elkies28.K28R053.datum140.prime⟩
noncomputable def split : SplitData 114089 where
  t0 := Elkies28.K28R053.datum140.translatedRoot
  t1 := Elkies28.K28R053.datum141.translatedRoot
  t2 := Elkies28.K28R053.datum142.translatedRoot
  exponent := Elkies28.K28R053.datum140.exponent
  root0 := Elkies28.K28R053.datum140.root
  root1 := Elkies28.K28R053.datum141.root
  root2 := Elkies28.K28R053.datum142.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135424)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10757, by decide⟩ ⟨10758, by decide⟩ ⟨10759, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135424) = [(10757, 2), (10758, 2), (10759, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum140 ∈ Elkies28.K28C053.rawData := by simp [Elkies28.K28C053.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum141 ∈ Elkies28.K28C053.rawData := by simp [Elkies28.K28C053.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum142 ∈ Elkies28.K28C053.rawData := by simp [Elkies28.K28C053.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R053.datum140 (mem053 Elkies28.K28R053.datum140 hm0) ⟨10757, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R053.datum141 (mem053 Elkies28.K28R053.datum141 hm1) ⟨10758, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R053.datum142 (mem053 Elkies28.K28R053.datum142 hm2) ⟨10759, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135424

namespace Row135425
local instance : Fact (Nat.Prime 114217) := ⟨Elkies28.K28R053.datum150.prime⟩
noncomputable def split : SplitData 114217 where
  t0 := Elkies28.K28R053.datum150.translatedRoot
  t1 := Elkies28.K28R053.datum151.translatedRoot
  t2 := Elkies28.K28R053.datum152.translatedRoot
  exponent := Elkies28.K28R053.datum150.exponent
  root0 := Elkies28.K28R053.datum150.root
  root1 := Elkies28.K28R053.datum151.root
  root2 := Elkies28.K28R053.datum152.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135425)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10767, by decide⟩ ⟨10768, by decide⟩ ⟨10769, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135425) = [(10767, 2), (10768, 2), (10769, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum150 ∈ Elkies28.K28C053.rawData := by simp [Elkies28.K28C053.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum151 ∈ Elkies28.K28C053.rawData := by simp [Elkies28.K28C053.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum152 ∈ Elkies28.K28C053.rawData := by simp [Elkies28.K28C053.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R053.datum150 (mem053 Elkies28.K28R053.datum150 hm0) ⟨10767, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R053.datum151 (mem053 Elkies28.K28R053.datum151 hm1) ⟨10768, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R053.datum152 (mem053 Elkies28.K28R053.datum152 hm2) ⟨10769, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135425

namespace Row135426
local instance : Fact (Nat.Prime 114299) := ⟨Elkies28.K28R053.datum157.prime⟩
noncomputable def split : SplitData 114299 where
  t0 := Elkies28.K28R053.datum157.translatedRoot
  t1 := Elkies28.K28R053.datum158.translatedRoot
  t2 := Elkies28.K28R053.datum159.translatedRoot
  exponent := Elkies28.K28R053.datum157.exponent
  root0 := Elkies28.K28R053.datum157.root
  root1 := Elkies28.K28R053.datum158.root
  root2 := Elkies28.K28R053.datum159.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135426)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10774, by decide⟩ ⟨10775, by decide⟩ ⟨10776, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135426) = [(10774, 2), (10775, 2), (10776, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum157 ∈ Elkies28.K28C053.rawData := by simp [Elkies28.K28C053.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum158 ∈ Elkies28.K28C053.rawData := by simp [Elkies28.K28C053.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum159 ∈ Elkies28.K28C053.rawData := by simp [Elkies28.K28C053.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R053.datum157 (mem053 Elkies28.K28R053.datum157 hm0) ⟨10774, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R053.datum158 (mem053 Elkies28.K28R053.datum158 hm1) ⟨10775, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R053.datum159 (mem053 Elkies28.K28R053.datum159 hm2) ⟨10776, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135426

namespace Row135427
local instance : Fact (Nat.Prime 114311) := ⟨Elkies28.K28R053.datum160.prime⟩
noncomputable def split : SplitData 114311 where
  t0 := Elkies28.K28R053.datum160.translatedRoot
  t1 := Elkies28.K28R053.datum161.translatedRoot
  t2 := Elkies28.K28R053.datum162.translatedRoot
  exponent := Elkies28.K28R053.datum160.exponent
  root0 := Elkies28.K28R053.datum160.root
  root1 := Elkies28.K28R053.datum161.root
  root2 := Elkies28.K28R053.datum162.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135427)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10777, by decide⟩ ⟨10778, by decide⟩ ⟨10779, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135427) = [(10777, 2), (10778, 2), (10779, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum160 ∈ Elkies28.K28C053.rawData := by simp [Elkies28.K28C053.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum161 ∈ Elkies28.K28C053.rawData := by simp [Elkies28.K28C053.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum162 ∈ Elkies28.K28C053.rawData := by simp [Elkies28.K28C053.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R053.datum160 (mem053 Elkies28.K28R053.datum160 hm0) ⟨10777, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R053.datum161 (mem053 Elkies28.K28R053.datum161 hm1) ⟨10778, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R053.datum162 (mem053 Elkies28.K28R053.datum162 hm2) ⟨10779, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135427

namespace Row135428
local instance : Fact (Nat.Prime 114371) := ⟨Elkies28.K28R053.datum164.prime⟩
noncomputable def split : SplitData 114371 where
  t0 := Elkies28.K28R053.datum164.translatedRoot
  t1 := Elkies28.K28R053.datum165.translatedRoot
  t2 := Elkies28.K28R053.datum166.translatedRoot
  exponent := Elkies28.K28R053.datum164.exponent
  root0 := Elkies28.K28R053.datum164.root
  root1 := Elkies28.K28R053.datum165.root
  root2 := Elkies28.K28R053.datum166.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135428)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10781, by decide⟩ ⟨10782, by decide⟩ ⟨10783, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135428) = [(10781, 2), (10782, 2), (10783, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum164 ∈ Elkies28.K28C053.rawData := by simp [Elkies28.K28C053.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum165 ∈ Elkies28.K28C053.rawData := by simp [Elkies28.K28C053.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum166 ∈ Elkies28.K28C053.rawData := by simp [Elkies28.K28C053.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R053.datum164 (mem053 Elkies28.K28R053.datum164 hm0) ⟨10781, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R053.datum165 (mem053 Elkies28.K28R053.datum165 hm1) ⟨10782, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R053.datum166 (mem053 Elkies28.K28R053.datum166 hm2) ⟨10783, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135428

namespace Row135429
local instance : Fact (Nat.Prime 114553) := ⟨Elkies28.K28R053.datum175.prime⟩
noncomputable def split : SplitData 114553 where
  t0 := Elkies28.K28R053.datum175.translatedRoot
  t1 := Elkies28.K28R053.datum176.translatedRoot
  t2 := Elkies28.K28R053.datum177.translatedRoot
  exponent := Elkies28.K28R053.datum175.exponent
  root0 := Elkies28.K28R053.datum175.root
  root1 := Elkies28.K28R053.datum176.root
  root2 := Elkies28.K28R053.datum177.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135429)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10792, by decide⟩ ⟨10793, by decide⟩ ⟨10794, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135429) = [(10792, 2), (10793, 2), (10794, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum175 ∈ Elkies28.K28C053.rawData := by simp [Elkies28.K28C053.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum176 ∈ Elkies28.K28C053.rawData := by simp [Elkies28.K28C053.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum177 ∈ Elkies28.K28C053.rawData := by simp [Elkies28.K28C053.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R053.datum175 (mem053 Elkies28.K28R053.datum175 hm0) ⟨10792, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R053.datum176 (mem053 Elkies28.K28R053.datum176 hm1) ⟨10793, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R053.datum177 (mem053 Elkies28.K28R053.datum177 hm2) ⟨10794, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135429

namespace Row135430
local instance : Fact (Nat.Prime 114613) := ⟨Elkies28.K28R053.datum182.prime⟩
noncomputable def split : SplitData 114613 where
  t0 := Elkies28.K28R053.datum182.translatedRoot
  t1 := Elkies28.K28R053.datum183.translatedRoot
  t2 := Elkies28.K28R053.datum184.translatedRoot
  exponent := Elkies28.K28R053.datum182.exponent
  root0 := Elkies28.K28R053.datum182.root
  root1 := Elkies28.K28R053.datum183.root
  root2 := Elkies28.K28R053.datum184.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135430)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10799, by decide⟩ ⟨10800, by decide⟩ ⟨10801, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135430) = [(10799, 2), (10800, 2), (10801, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum182 ∈ Elkies28.K28C053.rawData := by simp [Elkies28.K28C053.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum183 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum184 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R053.datum182 (mem053 Elkies28.K28R053.datum182 hm0) ⟨10799, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R053.datum183 (mem054 Elkies28.K28R053.datum183 hm1) ⟨10800, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R053.datum184 (mem054 Elkies28.K28R053.datum184 hm2) ⟨10801, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135430

namespace Row135431
local instance : Fact (Nat.Prime 114617) := ⟨Elkies28.K28R053.datum185.prime⟩
noncomputable def split : SplitData 114617 where
  t0 := Elkies28.K28R053.datum185.translatedRoot
  t1 := Elkies28.K28R053.datum186.translatedRoot
  t2 := Elkies28.K28R053.datum187.translatedRoot
  exponent := Elkies28.K28R053.datum185.exponent
  root0 := Elkies28.K28R053.datum185.root
  root1 := Elkies28.K28R053.datum186.root
  root2 := Elkies28.K28R053.datum187.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135431)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10802, by decide⟩ ⟨10803, by decide⟩ ⟨10804, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135431) = [(10802, 2), (10803, 2), (10804, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum185 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum186 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum187 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R053.datum185 (mem054 Elkies28.K28R053.datum185 hm0) ⟨10802, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R053.datum186 (mem054 Elkies28.K28R053.datum186 hm1) ⟨10803, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R053.datum187 (mem054 Elkies28.K28R053.datum187 hm2) ⟨10804, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135431

namespace Row135432
local instance : Fact (Nat.Prime 114671) := ⟨Elkies28.K28R053.datum191.prime⟩
noncomputable def split : SplitData 114671 where
  t0 := Elkies28.K28R053.datum191.translatedRoot
  t1 := Elkies28.K28R053.datum192.translatedRoot
  t2 := Elkies28.K28R053.datum193.translatedRoot
  exponent := Elkies28.K28R053.datum191.exponent
  root0 := Elkies28.K28R053.datum191.root
  root1 := Elkies28.K28R053.datum192.root
  root2 := Elkies28.K28R053.datum193.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135432)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10808, by decide⟩ ⟨10809, by decide⟩ ⟨10810, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135432) = [(10808, 2), (10809, 2), (10810, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum191 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum192 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum193 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R053.datum191 (mem054 Elkies28.K28R053.datum191 hm0) ⟨10808, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R053.datum192 (mem054 Elkies28.K28R053.datum192 hm1) ⟨10809, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R053.datum193 (mem054 Elkies28.K28R053.datum193 hm2) ⟨10810, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135432

namespace Row135433
local instance : Fact (Nat.Prime 114689) := ⟨Elkies28.K28R053.datum195.prime⟩
noncomputable def split : SplitData 114689 where
  t0 := Elkies28.K28R053.datum195.translatedRoot
  t1 := Elkies28.K28R053.datum196.translatedRoot
  t2 := Elkies28.K28R053.datum197.translatedRoot
  exponent := Elkies28.K28R053.datum195.exponent
  root0 := Elkies28.K28R053.datum195.root
  root1 := Elkies28.K28R053.datum196.root
  root2 := Elkies28.K28R053.datum197.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135433)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10812, by decide⟩ ⟨10813, by decide⟩ ⟨10814, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135433) = [(10812, 2), (10813, 2), (10814, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum195 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum196 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum197 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R053.datum195 (mem054 Elkies28.K28R053.datum195 hm0) ⟨10812, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R053.datum196 (mem054 Elkies28.K28R053.datum196 hm1) ⟨10813, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R053.datum197 (mem054 Elkies28.K28R053.datum197 hm2) ⟨10814, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135433

namespace Row135434
local instance : Fact (Nat.Prime 114781) := ⟨Elkies28.K28R054.datum003.prime⟩
noncomputable def split : SplitData 114781 where
  t0 := Elkies28.K28R054.datum003.translatedRoot
  t1 := Elkies28.K28R054.datum004.translatedRoot
  t2 := Elkies28.K28R054.datum005.translatedRoot
  exponent := Elkies28.K28R054.datum003.exponent
  root0 := Elkies28.K28R054.datum003.root
  root1 := Elkies28.K28R054.datum004.root
  root2 := Elkies28.K28R054.datum005.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135434)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10820, by decide⟩ ⟨10821, by decide⟩ ⟨10822, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135434) = [(10820, 2), (10821, 2), (10822, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum003 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum004 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum005 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R054.datum003 (mem054 Elkies28.K28R054.datum003 hm0) ⟨10820, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R054.datum004 (mem054 Elkies28.K28R054.datum004 hm1) ⟨10821, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R054.datum005 (mem054 Elkies28.K28R054.datum005 hm2) ⟨10822, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135434

namespace Row135435
local instance : Fact (Nat.Prime 114797) := ⟨Elkies28.K28R054.datum006.prime⟩
noncomputable def split : SplitData 114797 where
  t0 := Elkies28.K28R054.datum006.translatedRoot
  t1 := Elkies28.K28R054.datum007.translatedRoot
  t2 := Elkies28.K28R054.datum008.translatedRoot
  exponent := Elkies28.K28R054.datum006.exponent
  root0 := Elkies28.K28R054.datum006.root
  root1 := Elkies28.K28R054.datum007.root
  root2 := Elkies28.K28R054.datum008.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135435)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10823, by decide⟩ ⟨10824, by decide⟩ ⟨10825, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135435) = [(10823, 2), (10824, 2), (10825, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum006 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum007 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum008 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R054.datum006 (mem054 Elkies28.K28R054.datum006 hm0) ⟨10823, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R054.datum007 (mem054 Elkies28.K28R054.datum007 hm1) ⟨10824, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R054.datum008 (mem054 Elkies28.K28R054.datum008 hm2) ⟨10825, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135435

namespace Row135436
local instance : Fact (Nat.Prime 114809) := ⟨Elkies28.K28R054.datum009.prime⟩
noncomputable def split : SplitData 114809 where
  t0 := Elkies28.K28R054.datum009.translatedRoot
  t1 := Elkies28.K28R054.datum010.translatedRoot
  t2 := Elkies28.K28R054.datum011.translatedRoot
  exponent := Elkies28.K28R054.datum009.exponent
  root0 := Elkies28.K28R054.datum009.root
  root1 := Elkies28.K28R054.datum010.root
  root2 := Elkies28.K28R054.datum011.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135436)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10826, by decide⟩ ⟨10827, by decide⟩ ⟨10828, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135436) = [(10826, 2), (10827, 2), (10828, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum009 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum010 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum011 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R054.datum009 (mem054 Elkies28.K28R054.datum009 hm0) ⟨10826, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R054.datum010 (mem054 Elkies28.K28R054.datum010 hm1) ⟨10827, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R054.datum011 (mem054 Elkies28.K28R054.datum011 hm2) ⟨10828, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135436

namespace Row135437
local instance : Fact (Nat.Prime 114827) := ⟨Elkies28.K28R054.datum012.prime⟩
noncomputable def split : SplitData 114827 where
  t0 := Elkies28.K28R054.datum012.translatedRoot
  t1 := Elkies28.K28R054.datum013.translatedRoot
  t2 := Elkies28.K28R054.datum014.translatedRoot
  exponent := Elkies28.K28R054.datum012.exponent
  root0 := Elkies28.K28R054.datum012.root
  root1 := Elkies28.K28R054.datum013.root
  root2 := Elkies28.K28R054.datum014.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135437)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10829, by decide⟩ ⟨10830, by decide⟩ ⟨10831, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135437) = [(10829, 2), (10830, 2), (10831, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum012 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum013 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum014 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R054.datum012 (mem054 Elkies28.K28R054.datum012 hm0) ⟨10829, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R054.datum013 (mem054 Elkies28.K28R054.datum013 hm1) ⟨10830, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R054.datum014 (mem054 Elkies28.K28R054.datum014 hm2) ⟨10831, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135437

namespace Row135438
local instance : Fact (Nat.Prime 114883) := ⟨Elkies28.K28R054.datum018.prime⟩
noncomputable def split : SplitData 114883 where
  t0 := Elkies28.K28R054.datum018.translatedRoot
  t1 := Elkies28.K28R054.datum019.translatedRoot
  t2 := Elkies28.K28R054.datum020.translatedRoot
  exponent := Elkies28.K28R054.datum018.exponent
  root0 := Elkies28.K28R054.datum018.root
  root1 := Elkies28.K28R054.datum019.root
  root2 := Elkies28.K28R054.datum020.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135438)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10835, by decide⟩ ⟨10836, by decide⟩ ⟨10837, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135438) = [(10835, 2), (10836, 2), (10837, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum018 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum019 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum020 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R054.datum018 (mem054 Elkies28.K28R054.datum018 hm0) ⟨10835, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R054.datum019 (mem054 Elkies28.K28R054.datum019 hm1) ⟨10836, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R054.datum020 (mem054 Elkies28.K28R054.datum020 hm2) ⟨10837, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135438

namespace Row135439
local instance : Fact (Nat.Prime 115079) := ⟨Elkies28.K28R054.datum031.prime⟩
noncomputable def split : SplitData 115079 where
  t0 := Elkies28.K28R054.datum031.translatedRoot
  t1 := Elkies28.K28R054.datum032.translatedRoot
  t2 := Elkies28.K28R054.datum033.translatedRoot
  exponent := Elkies28.K28R054.datum031.exponent
  root0 := Elkies28.K28R054.datum031.root
  root1 := Elkies28.K28R054.datum032.root
  root2 := Elkies28.K28R054.datum033.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135439)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10848, by decide⟩ ⟨10849, by decide⟩ ⟨10850, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135439) = [(10848, 2), (10849, 2), (10850, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum031 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum032 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum033 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R054.datum031 (mem054 Elkies28.K28R054.datum031 hm0) ⟨10848, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R054.datum032 (mem054 Elkies28.K28R054.datum032 hm1) ⟨10849, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R054.datum033 (mem054 Elkies28.K28R054.datum033 hm2) ⟨10850, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135439

namespace Row135440
local instance : Fact (Nat.Prime 115127) := ⟨Elkies28.K28R054.datum035.prime⟩
noncomputable def split : SplitData 115127 where
  t0 := Elkies28.K28R054.datum035.translatedRoot
  t1 := Elkies28.K28R054.datum036.translatedRoot
  t2 := Elkies28.K28R054.datum037.translatedRoot
  exponent := Elkies28.K28R054.datum035.exponent
  root0 := Elkies28.K28R054.datum035.root
  root1 := Elkies28.K28R054.datum036.root
  root2 := Elkies28.K28R054.datum037.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135440)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10852, by decide⟩ ⟨10853, by decide⟩ ⟨10854, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135440) = [(10852, 2), (10853, 2), (10854, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum035 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum036 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum037 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R054.datum035 (mem054 Elkies28.K28R054.datum035 hm0) ⟨10852, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R054.datum036 (mem054 Elkies28.K28R054.datum036 hm1) ⟨10853, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R054.datum037 (mem054 Elkies28.K28R054.datum037 hm2) ⟨10854, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135440

namespace Row135441
local instance : Fact (Nat.Prime 115133) := ⟨Elkies28.K28R054.datum038.prime⟩
noncomputable def split : SplitData 115133 where
  t0 := Elkies28.K28R054.datum038.translatedRoot
  t1 := Elkies28.K28R054.datum039.translatedRoot
  t2 := Elkies28.K28R054.datum040.translatedRoot
  exponent := Elkies28.K28R054.datum038.exponent
  root0 := Elkies28.K28R054.datum038.root
  root1 := Elkies28.K28R054.datum039.root
  root2 := Elkies28.K28R054.datum040.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135441)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10855, by decide⟩ ⟨10856, by decide⟩ ⟨10857, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135441) = [(10855, 2), (10856, 2), (10857, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum038 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum039 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum040 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R054.datum038 (mem054 Elkies28.K28R054.datum038 hm0) ⟨10855, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R054.datum039 (mem054 Elkies28.K28R054.datum039 hm1) ⟨10856, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R054.datum040 (mem054 Elkies28.K28R054.datum040 hm2) ⟨10857, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135441

namespace Row135442
local instance : Fact (Nat.Prime 115151) := ⟨Elkies28.K28R054.datum041.prime⟩
noncomputable def split : SplitData 115151 where
  t0 := Elkies28.K28R054.datum041.translatedRoot
  t1 := Elkies28.K28R054.datum042.translatedRoot
  t2 := Elkies28.K28R054.datum043.translatedRoot
  exponent := Elkies28.K28R054.datum041.exponent
  root0 := Elkies28.K28R054.datum041.root
  root1 := Elkies28.K28R054.datum042.root
  root2 := Elkies28.K28R054.datum043.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135442)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10858, by decide⟩ ⟨10859, by decide⟩ ⟨10860, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135442) = [(10858, 2), (10859, 2), (10860, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum041 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum042 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum043 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R054.datum041 (mem054 Elkies28.K28R054.datum041 hm0) ⟨10858, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R054.datum042 (mem054 Elkies28.K28R054.datum042 hm1) ⟨10859, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R054.datum043 (mem054 Elkies28.K28R054.datum043 hm2) ⟨10860, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135442

namespace Row135443
local instance : Fact (Nat.Prime 115153) := ⟨Elkies28.K28R054.datum044.prime⟩
noncomputable def split : SplitData 115153 where
  t0 := Elkies28.K28R054.datum044.translatedRoot
  t1 := Elkies28.K28R054.datum045.translatedRoot
  t2 := Elkies28.K28R054.datum046.translatedRoot
  exponent := Elkies28.K28R054.datum044.exponent
  root0 := Elkies28.K28R054.datum044.root
  root1 := Elkies28.K28R054.datum045.root
  root2 := Elkies28.K28R054.datum046.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135443)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10861, by decide⟩ ⟨10862, by decide⟩ ⟨10863, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135443) = [(10861, 2), (10862, 2), (10863, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum044 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum045 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum046 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R054.datum044 (mem054 Elkies28.K28R054.datum044 hm0) ⟨10861, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R054.datum045 (mem054 Elkies28.K28R054.datum045 hm1) ⟨10862, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R054.datum046 (mem054 Elkies28.K28R054.datum046 hm2) ⟨10863, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135443

namespace Row135444
local instance : Fact (Nat.Prime 115183) := ⟨Elkies28.K28R054.datum048.prime⟩
noncomputable def split : SplitData 115183 where
  t0 := Elkies28.K28R054.datum048.translatedRoot
  t1 := Elkies28.K28R054.datum049.translatedRoot
  t2 := Elkies28.K28R054.datum050.translatedRoot
  exponent := Elkies28.K28R054.datum048.exponent
  root0 := Elkies28.K28R054.datum048.root
  root1 := Elkies28.K28R054.datum049.root
  root2 := Elkies28.K28R054.datum050.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135444)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10865, by decide⟩ ⟨10866, by decide⟩ ⟨10867, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135444) = [(10865, 2), (10866, 2), (10867, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum048 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum049 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum050 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R054.datum048 (mem054 Elkies28.K28R054.datum048 hm0) ⟨10865, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R054.datum049 (mem054 Elkies28.K28R054.datum049 hm1) ⟨10866, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R054.datum050 (mem054 Elkies28.K28R054.datum050 hm2) ⟨10867, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135444

namespace Row135445
local instance : Fact (Nat.Prime 115211) := ⟨Elkies28.K28R054.datum051.prime⟩
noncomputable def split : SplitData 115211 where
  t0 := Elkies28.K28R054.datum051.translatedRoot
  t1 := Elkies28.K28R054.datum052.translatedRoot
  t2 := Elkies28.K28R054.datum053.translatedRoot
  exponent := Elkies28.K28R054.datum051.exponent
  root0 := Elkies28.K28R054.datum051.root
  root1 := Elkies28.K28R054.datum052.root
  root2 := Elkies28.K28R054.datum053.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135445)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10868, by decide⟩ ⟨10869, by decide⟩ ⟨10870, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135445) = [(10868, 2), (10869, 2), (10870, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum051 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum052 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum053 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R054.datum051 (mem054 Elkies28.K28R054.datum051 hm0) ⟨10868, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R054.datum052 (mem054 Elkies28.K28R054.datum052 hm1) ⟨10869, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R054.datum053 (mem054 Elkies28.K28R054.datum053 hm2) ⟨10870, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135445

namespace Row135446
local instance : Fact (Nat.Prime 115321) := ⟨Elkies28.K28R054.datum059.prime⟩
noncomputable def split : SplitData 115321 where
  t0 := Elkies28.K28R054.datum059.translatedRoot
  t1 := Elkies28.K28R054.datum060.translatedRoot
  t2 := Elkies28.K28R054.datum061.translatedRoot
  exponent := Elkies28.K28R054.datum059.exponent
  root0 := Elkies28.K28R054.datum059.root
  root1 := Elkies28.K28R054.datum060.root
  root2 := Elkies28.K28R054.datum061.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135446)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10876, by decide⟩ ⟨10877, by decide⟩ ⟨10878, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135446) = [(10876, 2), (10877, 2), (10878, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum059 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum060 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum061 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R054.datum059 (mem054 Elkies28.K28R054.datum059 hm0) ⟨10876, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R054.datum060 (mem054 Elkies28.K28R054.datum060 hm1) ⟨10877, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R054.datum061 (mem054 Elkies28.K28R054.datum061 hm2) ⟨10878, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135446

namespace Row135447
local instance : Fact (Nat.Prime 115459) := ⟨Elkies28.K28R054.datum068.prime⟩
noncomputable def split : SplitData 115459 where
  t0 := Elkies28.K28R054.datum068.translatedRoot
  t1 := Elkies28.K28R054.datum069.translatedRoot
  t2 := Elkies28.K28R054.datum070.translatedRoot
  exponent := Elkies28.K28R054.datum068.exponent
  root0 := Elkies28.K28R054.datum068.root
  root1 := Elkies28.K28R054.datum069.root
  root2 := Elkies28.K28R054.datum070.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135447)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10885, by decide⟩ ⟨10886, by decide⟩ ⟨10887, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135447) = [(10885, 2), (10886, 2), (10887, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum068 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum069 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum070 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R054.datum068 (mem054 Elkies28.K28R054.datum068 hm0) ⟨10885, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R054.datum069 (mem054 Elkies28.K28R054.datum069 hm1) ⟨10886, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R054.datum070 (mem054 Elkies28.K28R054.datum070 hm2) ⟨10887, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135447

def part000 : List (Fin 149155) := [rowFin 135348, rowFin 135349, rowFin 135350, rowFin 135351, rowFin 135352, rowFin 135353, rowFin 135354, rowFin 135355, rowFin 135356, rowFin 135357]

def part001 : List (Fin 149155) := [rowFin 135358, rowFin 135359, rowFin 135360, rowFin 135361, rowFin 135362, rowFin 135363, rowFin 135364, rowFin 135365, rowFin 135366, rowFin 135367]

def part002 : List (Fin 149155) := [rowFin 135368, rowFin 135369, rowFin 135370, rowFin 135371, rowFin 135372, rowFin 135373, rowFin 135374, rowFin 135375, rowFin 135376, rowFin 135377]

def part003 : List (Fin 149155) := [rowFin 135378, rowFin 135379, rowFin 135380, rowFin 135381, rowFin 135382, rowFin 135383, rowFin 135384, rowFin 135385, rowFin 135386, rowFin 135387]

def part004 : List (Fin 149155) := [rowFin 135388, rowFin 135389, rowFin 135390, rowFin 135391, rowFin 135392, rowFin 135393, rowFin 135394, rowFin 135395, rowFin 135396, rowFin 135397]

def part005 : List (Fin 149155) := [rowFin 135398, rowFin 135399, rowFin 135400, rowFin 135401, rowFin 135402, rowFin 135403, rowFin 135404, rowFin 135405, rowFin 135406, rowFin 135407]

def part006 : List (Fin 149155) := [rowFin 135408, rowFin 135409, rowFin 135410, rowFin 135411, rowFin 135412, rowFin 135413, rowFin 135414, rowFin 135415, rowFin 135416, rowFin 135417]

def part007 : List (Fin 149155) := [rowFin 135418, rowFin 135419, rowFin 135420, rowFin 135421, rowFin 135422, rowFin 135423, rowFin 135424, rowFin 135425, rowFin 135426, rowFin 135427]

def part008 : List (Fin 149155) := [rowFin 135428, rowFin 135429, rowFin 135430, rowFin 135431, rowFin 135432, rowFin 135433, rowFin 135434, rowFin 135435, rowFin 135436, rowFin 135437]

def part009 : List (Fin 149155) := [rowFin 135438, rowFin 135439, rowFin 135440, rowFin 135441, rowFin 135442, rowFin 135443, rowFin 135444, rowFin 135445, rowFin 135446, rowFin 135447]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135348.done (And.intro Row135349.done (And.intro Row135350.done (And.intro Row135351.done (And.intro Row135352.done (And.intro Row135353.done (And.intro Row135354.done (And.intro Row135355.done (And.intro Row135356.done (Row135357.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135358.done (And.intro Row135359.done (And.intro Row135360.done (And.intro Row135361.done (And.intro Row135362.done (And.intro Row135363.done (And.intro Row135364.done (And.intro Row135365.done (And.intro Row135366.done (Row135367.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135368.done (And.intro Row135369.done (And.intro Row135370.done (And.intro Row135371.done (And.intro Row135372.done (And.intro Row135373.done (And.intro Row135374.done (And.intro Row135375.done (And.intro Row135376.done (Row135377.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135378.done (And.intro Row135379.done (And.intro Row135380.done (And.intro Row135381.done (And.intro Row135382.done (And.intro Row135383.done (And.intro Row135384.done (And.intro Row135385.done (And.intro Row135386.done (Row135387.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135388.done (And.intro Row135389.done (And.intro Row135390.done (And.intro Row135391.done (And.intro Row135392.done (And.intro Row135393.done (And.intro Row135394.done (And.intro Row135395.done (And.intro Row135396.done (Row135397.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135398.done (And.intro Row135399.done (And.intro Row135400.done (And.intro Row135401.done (And.intro Row135402.done (And.intro Row135403.done (And.intro Row135404.done (And.intro Row135405.done (And.intro Row135406.done (Row135407.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135408.done (And.intro Row135409.done (And.intro Row135410.done (And.intro Row135411.done (And.intro Row135412.done (And.intro Row135413.done (And.intro Row135414.done (And.intro Row135415.done (And.intro Row135416.done (Row135417.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135418.done (And.intro Row135419.done (And.intro Row135420.done (And.intro Row135421.done (And.intro Row135422.done (And.intro Row135423.done (And.intro Row135424.done (And.intro Row135425.done (And.intro Row135426.done (Row135427.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135428.done (And.intro Row135429.done (And.intro Row135430.done (And.intro Row135431.done (And.intro Row135432.done (And.intro Row135433.done (And.intro Row135434.done (And.intro Row135435.done (And.intro Row135436.done (Row135437.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135438.done (And.intro Row135439.done (And.intro Row135440.done (And.intro Row135441.done (And.intro Row135442.done (And.intro Row135443.done (And.intro Row135444.done (And.intro Row135445.done (And.intro Row135446.done (Row135447.done)))))))))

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
end Elkies28.ScalarShards.G018
