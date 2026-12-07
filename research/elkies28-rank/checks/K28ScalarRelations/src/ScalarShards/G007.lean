import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28R021
import roots.K28R022
import roots.K28R023
import roots.K28R024

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G007
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem021 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C021.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N002.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))

private lemma mem022 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C022.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N002.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr h))))))))))))))))))

private lemma mem023 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C023.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N002.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr h)))))))))))))))))

private lemma mem024 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C024.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N003.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))))))))))))))))))

namespace Row134345
local instance : Fact (Nat.Prime 41149) := ⟨Elkies28.K28R021.datum032.prime⟩
noncomputable def split : SplitData 41149 where
  t0 := Elkies28.K28R021.datum032.translatedRoot
  t1 := Elkies28.K28R021.datum033.translatedRoot
  t2 := Elkies28.K28R021.datum034.translatedRoot
  exponent := Elkies28.K28R021.datum032.exponent
  root0 := Elkies28.K28R021.datum032.root
  root1 := Elkies28.K28R021.datum033.root
  root2 := Elkies28.K28R021.datum034.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134345)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4247, by decide⟩ ⟨4248, by decide⟩ ⟨4249, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134345) = [(4247, 2), (4248, 2), (4249, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum032 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum033 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum034 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R021.datum032 (mem021 Elkies28.K28R021.datum032 hm0) ⟨4247, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R021.datum033 (mem021 Elkies28.K28R021.datum033 hm1) ⟨4248, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R021.datum034 (mem021 Elkies28.K28R021.datum034 hm2) ⟨4249, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134345

namespace Row134346
local instance : Fact (Nat.Prime 41281) := ⟨Elkies28.K28R021.datum042.prime⟩
noncomputable def split : SplitData 41281 where
  t0 := Elkies28.K28R021.datum042.translatedRoot
  t1 := Elkies28.K28R021.datum043.translatedRoot
  t2 := Elkies28.K28R021.datum044.translatedRoot
  exponent := Elkies28.K28R021.datum042.exponent
  root0 := Elkies28.K28R021.datum042.root
  root1 := Elkies28.K28R021.datum043.root
  root2 := Elkies28.K28R021.datum044.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134346)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4257, by decide⟩ ⟨4258, by decide⟩ ⟨4259, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134346) = [(4257, 2), (4258, 2), (4259, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum042 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum043 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum044 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R021.datum042 (mem021 Elkies28.K28R021.datum042 hm0) ⟨4257, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R021.datum043 (mem021 Elkies28.K28R021.datum043 hm1) ⟨4258, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R021.datum044 (mem021 Elkies28.K28R021.datum044 hm2) ⟨4259, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134346

namespace Row134347
local instance : Fact (Nat.Prime 41453) := ⟨Elkies28.K28R021.datum052.prime⟩
noncomputable def split : SplitData 41453 where
  t0 := Elkies28.K28R021.datum052.translatedRoot
  t1 := Elkies28.K28R021.datum053.translatedRoot
  t2 := Elkies28.K28R021.datum054.translatedRoot
  exponent := Elkies28.K28R021.datum052.exponent
  root0 := Elkies28.K28R021.datum052.root
  root1 := Elkies28.K28R021.datum053.root
  root2 := Elkies28.K28R021.datum054.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134347)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4267, by decide⟩ ⟨4268, by decide⟩ ⟨4269, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134347) = [(4267, 2), (4268, 2), (4269, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum052 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum053 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum054 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R021.datum052 (mem021 Elkies28.K28R021.datum052 hm0) ⟨4267, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R021.datum053 (mem021 Elkies28.K28R021.datum053 hm1) ⟨4268, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R021.datum054 (mem021 Elkies28.K28R021.datum054 hm2) ⟨4269, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134347

namespace Row134348
local instance : Fact (Nat.Prime 41579) := ⟨Elkies28.K28R021.datum062.prime⟩
noncomputable def split : SplitData 41579 where
  t0 := Elkies28.K28R021.datum062.translatedRoot
  t1 := Elkies28.K28R021.datum063.translatedRoot
  t2 := Elkies28.K28R021.datum064.translatedRoot
  exponent := Elkies28.K28R021.datum062.exponent
  root0 := Elkies28.K28R021.datum062.root
  root1 := Elkies28.K28R021.datum063.root
  root2 := Elkies28.K28R021.datum064.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134348)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4277, by decide⟩ ⟨4278, by decide⟩ ⟨4279, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134348) = [(4277, 2), (4278, 2), (4279, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum062 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum063 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum064 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R021.datum062 (mem021 Elkies28.K28R021.datum062 hm0) ⟨4277, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R021.datum063 (mem021 Elkies28.K28R021.datum063 hm1) ⟨4278, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R021.datum064 (mem021 Elkies28.K28R021.datum064 hm2) ⟨4279, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134348

namespace Row134349
local instance : Fact (Nat.Prime 41627) := ⟨Elkies28.K28R021.datum071.prime⟩
noncomputable def split : SplitData 41627 where
  t0 := Elkies28.K28R021.datum071.translatedRoot
  t1 := Elkies28.K28R021.datum072.translatedRoot
  t2 := Elkies28.K28R021.datum073.translatedRoot
  exponent := Elkies28.K28R021.datum071.exponent
  root0 := Elkies28.K28R021.datum071.root
  root1 := Elkies28.K28R021.datum072.root
  root2 := Elkies28.K28R021.datum073.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134349)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4286, by decide⟩ ⟨4287, by decide⟩ ⟨4288, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134349) = [(4286, 2), (4287, 2), (4288, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum071 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum072 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum073 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R021.datum071 (mem021 Elkies28.K28R021.datum071 hm0) ⟨4286, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R021.datum072 (mem021 Elkies28.K28R021.datum072 hm1) ⟨4287, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R021.datum073 (mem021 Elkies28.K28R021.datum073 hm2) ⟨4288, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134349

namespace Row134350
local instance : Fact (Nat.Prime 41647) := ⟨Elkies28.K28R021.datum074.prime⟩
noncomputable def split : SplitData 41647 where
  t0 := Elkies28.K28R021.datum074.translatedRoot
  t1 := Elkies28.K28R021.datum075.translatedRoot
  t2 := Elkies28.K28R021.datum076.translatedRoot
  exponent := Elkies28.K28R021.datum074.exponent
  root0 := Elkies28.K28R021.datum074.root
  root1 := Elkies28.K28R021.datum075.root
  root2 := Elkies28.K28R021.datum076.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134350)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4289, by decide⟩ ⟨4290, by decide⟩ ⟨4291, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134350) = [(4289, 2), (4290, 2), (4291, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum074 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum075 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum076 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R021.datum074 (mem021 Elkies28.K28R021.datum074 hm0) ⟨4289, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R021.datum075 (mem021 Elkies28.K28R021.datum075 hm1) ⟨4290, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R021.datum076 (mem021 Elkies28.K28R021.datum076 hm2) ⟨4291, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134350

namespace Row134351
local instance : Fact (Nat.Prime 41903) := ⟨Elkies28.K28R021.datum092.prime⟩
noncomputable def split : SplitData 41903 where
  t0 := Elkies28.K28R021.datum092.translatedRoot
  t1 := Elkies28.K28R021.datum093.translatedRoot
  t2 := Elkies28.K28R021.datum094.translatedRoot
  exponent := Elkies28.K28R021.datum092.exponent
  root0 := Elkies28.K28R021.datum092.root
  root1 := Elkies28.K28R021.datum093.root
  root2 := Elkies28.K28R021.datum094.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134351)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4307, by decide⟩ ⟨4308, by decide⟩ ⟨4309, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134351) = [(4307, 2), (4308, 2), (4309, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum092 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum093 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum094 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R021.datum092 (mem021 Elkies28.K28R021.datum092 hm0) ⟨4307, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R021.datum093 (mem021 Elkies28.K28R021.datum093 hm1) ⟨4308, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R021.datum094 (mem021 Elkies28.K28R021.datum094 hm2) ⟨4309, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134351

namespace Row134352
local instance : Fact (Nat.Prime 41947) := ⟨Elkies28.K28R021.datum097.prime⟩
noncomputable def split : SplitData 41947 where
  t0 := Elkies28.K28R021.datum097.translatedRoot
  t1 := Elkies28.K28R021.datum098.translatedRoot
  t2 := Elkies28.K28R021.datum099.translatedRoot
  exponent := Elkies28.K28R021.datum097.exponent
  root0 := Elkies28.K28R021.datum097.root
  root1 := Elkies28.K28R021.datum098.root
  root2 := Elkies28.K28R021.datum099.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134352)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4312, by decide⟩ ⟨4313, by decide⟩ ⟨4314, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134352) = [(4312, 2), (4313, 2), (4314, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum097 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum098 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum099 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R021.datum097 (mem021 Elkies28.K28R021.datum097 hm0) ⟨4312, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R021.datum098 (mem021 Elkies28.K28R021.datum098 hm1) ⟨4313, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R021.datum099 (mem021 Elkies28.K28R021.datum099 hm2) ⟨4314, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134352

namespace Row134353
local instance : Fact (Nat.Prime 41959) := ⟨Elkies28.K28R021.datum101.prime⟩
noncomputable def split : SplitData 41959 where
  t0 := Elkies28.K28R021.datum101.translatedRoot
  t1 := Elkies28.K28R021.datum102.translatedRoot
  t2 := Elkies28.K28R021.datum103.translatedRoot
  exponent := Elkies28.K28R021.datum101.exponent
  root0 := Elkies28.K28R021.datum101.root
  root1 := Elkies28.K28R021.datum102.root
  root2 := Elkies28.K28R021.datum103.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134353)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4316, by decide⟩ ⟨4317, by decide⟩ ⟨4318, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134353) = [(4316, 2), (4317, 2), (4318, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum101 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum102 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum103 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R021.datum101 (mem021 Elkies28.K28R021.datum101 hm0) ⟨4316, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R021.datum102 (mem021 Elkies28.K28R021.datum102 hm1) ⟨4317, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R021.datum103 (mem021 Elkies28.K28R021.datum103 hm2) ⟨4318, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134353

namespace Row134354
local instance : Fact (Nat.Prime 42131) := ⟨Elkies28.K28R021.datum112.prime⟩
noncomputable def split : SplitData 42131 where
  t0 := Elkies28.K28R021.datum112.translatedRoot
  t1 := Elkies28.K28R021.datum113.translatedRoot
  t2 := Elkies28.K28R021.datum114.translatedRoot
  exponent := Elkies28.K28R021.datum112.exponent
  root0 := Elkies28.K28R021.datum112.root
  root1 := Elkies28.K28R021.datum113.root
  root2 := Elkies28.K28R021.datum114.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134354)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4327, by decide⟩ ⟨4328, by decide⟩ ⟨4329, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134354) = [(4327, 2), (4328, 2), (4329, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum112 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum113 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum114 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R021.datum112 (mem021 Elkies28.K28R021.datum112 hm0) ⟨4327, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R021.datum113 (mem021 Elkies28.K28R021.datum113 hm1) ⟨4328, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R021.datum114 (mem021 Elkies28.K28R021.datum114 hm2) ⟨4329, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134354

namespace Row134355
local instance : Fact (Nat.Prime 42157) := ⟨Elkies28.K28R021.datum115.prime⟩
noncomputable def split : SplitData 42157 where
  t0 := Elkies28.K28R021.datum115.translatedRoot
  t1 := Elkies28.K28R021.datum116.translatedRoot
  t2 := Elkies28.K28R021.datum117.translatedRoot
  exponent := Elkies28.K28R021.datum115.exponent
  root0 := Elkies28.K28R021.datum115.root
  root1 := Elkies28.K28R021.datum116.root
  root2 := Elkies28.K28R021.datum117.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134355)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4330, by decide⟩ ⟨4331, by decide⟩ ⟨4332, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134355) = [(4330, 2), (4331, 2), (4332, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum115 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum116 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum117 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R021.datum115 (mem021 Elkies28.K28R021.datum115 hm0) ⟨4330, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R021.datum116 (mem021 Elkies28.K28R021.datum116 hm1) ⟨4331, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R021.datum117 (mem021 Elkies28.K28R021.datum117 hm2) ⟨4332, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134355

namespace Row134356
local instance : Fact (Nat.Prime 42209) := ⟨Elkies28.K28R021.datum122.prime⟩
noncomputable def split : SplitData 42209 where
  t0 := Elkies28.K28R021.datum122.translatedRoot
  t1 := Elkies28.K28R021.datum123.translatedRoot
  t2 := Elkies28.K28R021.datum124.translatedRoot
  exponent := Elkies28.K28R021.datum122.exponent
  root0 := Elkies28.K28R021.datum122.root
  root1 := Elkies28.K28R021.datum123.root
  root2 := Elkies28.K28R021.datum124.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134356)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4337, by decide⟩ ⟨4338, by decide⟩ ⟨4339, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134356) = [(4337, 2), (4338, 2), (4339, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum122 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum123 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum124 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R021.datum122 (mem021 Elkies28.K28R021.datum122 hm0) ⟨4337, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R021.datum123 (mem021 Elkies28.K28R021.datum123 hm1) ⟨4338, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R021.datum124 (mem021 Elkies28.K28R021.datum124 hm2) ⟨4339, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134356

namespace Row134357
local instance : Fact (Nat.Prime 42227) := ⟨Elkies28.K28R021.datum126.prime⟩
noncomputable def split : SplitData 42227 where
  t0 := Elkies28.K28R021.datum126.translatedRoot
  t1 := Elkies28.K28R021.datum127.translatedRoot
  t2 := Elkies28.K28R021.datum128.translatedRoot
  exponent := Elkies28.K28R021.datum126.exponent
  root0 := Elkies28.K28R021.datum126.root
  root1 := Elkies28.K28R021.datum127.root
  root2 := Elkies28.K28R021.datum128.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134357)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4341, by decide⟩ ⟨4342, by decide⟩ ⟨4343, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134357) = [(4341, 2), (4342, 2), (4343, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum126 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum127 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum128 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R021.datum126 (mem021 Elkies28.K28R021.datum126 hm0) ⟨4341, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R021.datum127 (mem021 Elkies28.K28R021.datum127 hm1) ⟨4342, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R021.datum128 (mem021 Elkies28.K28R021.datum128 hm2) ⟨4343, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134357

namespace Row134358
local instance : Fact (Nat.Prime 42331) := ⟨Elkies28.K28R021.datum132.prime⟩
noncomputable def split : SplitData 42331 where
  t0 := Elkies28.K28R021.datum132.translatedRoot
  t1 := Elkies28.K28R021.datum133.translatedRoot
  t2 := Elkies28.K28R021.datum134.translatedRoot
  exponent := Elkies28.K28R021.datum132.exponent
  root0 := Elkies28.K28R021.datum132.root
  root1 := Elkies28.K28R021.datum133.root
  root2 := Elkies28.K28R021.datum134.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134358)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4347, by decide⟩ ⟨4348, by decide⟩ ⟨4349, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134358) = [(4347, 2), (4348, 2), (4349, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum132 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum133 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum134 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R021.datum132 (mem021 Elkies28.K28R021.datum132 hm0) ⟨4347, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R021.datum133 (mem021 Elkies28.K28R021.datum133 hm1) ⟨4348, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R021.datum134 (mem021 Elkies28.K28R021.datum134 hm2) ⟨4349, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134358

namespace Row134359
local instance : Fact (Nat.Prime 42373) := ⟨Elkies28.K28R021.datum137.prime⟩
noncomputable def split : SplitData 42373 where
  t0 := Elkies28.K28R021.datum137.translatedRoot
  t1 := Elkies28.K28R021.datum138.translatedRoot
  t2 := Elkies28.K28R021.datum139.translatedRoot
  exponent := Elkies28.K28R021.datum137.exponent
  root0 := Elkies28.K28R021.datum137.root
  root1 := Elkies28.K28R021.datum138.root
  root2 := Elkies28.K28R021.datum139.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134359)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4352, by decide⟩ ⟨4353, by decide⟩ ⟨4354, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134359) = [(4352, 2), (4353, 2), (4354, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum137 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum138 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum139 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R021.datum137 (mem021 Elkies28.K28R021.datum137 hm0) ⟨4352, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R021.datum138 (mem021 Elkies28.K28R021.datum138 hm1) ⟨4353, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R021.datum139 (mem021 Elkies28.K28R021.datum139 hm2) ⟨4354, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134359

namespace Row134360
local instance : Fact (Nat.Prime 42437) := ⟨Elkies28.K28R021.datum143.prime⟩
noncomputable def split : SplitData 42437 where
  t0 := Elkies28.K28R021.datum143.translatedRoot
  t1 := Elkies28.K28R021.datum144.translatedRoot
  t2 := Elkies28.K28R021.datum145.translatedRoot
  exponent := Elkies28.K28R021.datum143.exponent
  root0 := Elkies28.K28R021.datum143.root
  root1 := Elkies28.K28R021.datum144.root
  root2 := Elkies28.K28R021.datum145.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134360)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4358, by decide⟩ ⟨4359, by decide⟩ ⟨4360, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134360) = [(4358, 2), (4359, 2), (4360, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum143 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum144 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum145 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R021.datum143 (mem021 Elkies28.K28R021.datum143 hm0) ⟨4358, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R021.datum144 (mem021 Elkies28.K28R021.datum144 hm1) ⟨4359, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R021.datum145 (mem021 Elkies28.K28R021.datum145 hm2) ⟨4360, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134360

namespace Row134361
local instance : Fact (Nat.Prime 42461) := ⟨Elkies28.K28R021.datum147.prime⟩
noncomputable def split : SplitData 42461 where
  t0 := Elkies28.K28R021.datum147.translatedRoot
  t1 := Elkies28.K28R021.datum148.translatedRoot
  t2 := Elkies28.K28R021.datum149.translatedRoot
  exponent := Elkies28.K28R021.datum147.exponent
  root0 := Elkies28.K28R021.datum147.root
  root1 := Elkies28.K28R021.datum148.root
  root2 := Elkies28.K28R021.datum149.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134361)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4362, by decide⟩ ⟨4363, by decide⟩ ⟨4364, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134361) = [(4362, 2), (4363, 2), (4364, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum147 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum148 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum149 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R021.datum147 (mem021 Elkies28.K28R021.datum147 hm0) ⟨4362, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R021.datum148 (mem021 Elkies28.K28R021.datum148 hm1) ⟨4363, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R021.datum149 (mem021 Elkies28.K28R021.datum149 hm2) ⟨4364, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134361

namespace Row134362
local instance : Fact (Nat.Prime 42487) := ⟨Elkies28.K28R021.datum152.prime⟩
noncomputable def split : SplitData 42487 where
  t0 := Elkies28.K28R021.datum152.translatedRoot
  t1 := Elkies28.K28R021.datum153.translatedRoot
  t2 := Elkies28.K28R021.datum154.translatedRoot
  exponent := Elkies28.K28R021.datum152.exponent
  root0 := Elkies28.K28R021.datum152.root
  root1 := Elkies28.K28R021.datum153.root
  root2 := Elkies28.K28R021.datum154.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134362)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4367, by decide⟩ ⟨4368, by decide⟩ ⟨4369, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134362) = [(4367, 2), (4368, 2), (4369, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum152 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum153 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum154 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R021.datum152 (mem021 Elkies28.K28R021.datum152 hm0) ⟨4367, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R021.datum153 (mem021 Elkies28.K28R021.datum153 hm1) ⟨4368, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R021.datum154 (mem021 Elkies28.K28R021.datum154 hm2) ⟨4369, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134362

namespace Row134363
local instance : Fact (Nat.Prime 42577) := ⟨Elkies28.K28R021.datum159.prime⟩
noncomputable def split : SplitData 42577 where
  t0 := Elkies28.K28R021.datum159.translatedRoot
  t1 := Elkies28.K28R021.datum160.translatedRoot
  t2 := Elkies28.K28R021.datum161.translatedRoot
  exponent := Elkies28.K28R021.datum159.exponent
  root0 := Elkies28.K28R021.datum159.root
  root1 := Elkies28.K28R021.datum160.root
  root2 := Elkies28.K28R021.datum161.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134363)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4374, by decide⟩ ⟨4375, by decide⟩ ⟨4376, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134363) = [(4374, 2), (4375, 2), (4376, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum159 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum160 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum161 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R021.datum159 (mem021 Elkies28.K28R021.datum159 hm0) ⟨4374, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R021.datum160 (mem021 Elkies28.K28R021.datum160 hm1) ⟨4375, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R021.datum161 (mem021 Elkies28.K28R021.datum161 hm2) ⟨4376, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134363

namespace Row134364
local instance : Fact (Nat.Prime 42709) := ⟨Elkies28.K28R021.datum170.prime⟩
noncomputable def split : SplitData 42709 where
  t0 := Elkies28.K28R021.datum170.translatedRoot
  t1 := Elkies28.K28R021.datum171.translatedRoot
  t2 := Elkies28.K28R021.datum172.translatedRoot
  exponent := Elkies28.K28R021.datum170.exponent
  root0 := Elkies28.K28R021.datum170.root
  root1 := Elkies28.K28R021.datum171.root
  root2 := Elkies28.K28R021.datum172.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134364)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4385, by decide⟩ ⟨4386, by decide⟩ ⟨4387, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134364) = [(4385, 2), (4386, 2), (4387, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum170 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum171 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum172 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R021.datum170 (mem021 Elkies28.K28R021.datum170 hm0) ⟨4385, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R021.datum171 (mem021 Elkies28.K28R021.datum171 hm1) ⟨4386, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R021.datum172 (mem021 Elkies28.K28R021.datum172 hm2) ⟨4387, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134364

namespace Row134365
local instance : Fact (Nat.Prime 42719) := ⟨Elkies28.K28R021.datum173.prime⟩
noncomputable def split : SplitData 42719 where
  t0 := Elkies28.K28R021.datum173.translatedRoot
  t1 := Elkies28.K28R021.datum174.translatedRoot
  t2 := Elkies28.K28R021.datum175.translatedRoot
  exponent := Elkies28.K28R021.datum173.exponent
  root0 := Elkies28.K28R021.datum173.root
  root1 := Elkies28.K28R021.datum174.root
  root2 := Elkies28.K28R021.datum175.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134365)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4388, by decide⟩ ⟨4389, by decide⟩ ⟨4390, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134365) = [(4388, 2), (4389, 2), (4390, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum173 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum174 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum175 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R021.datum173 (mem021 Elkies28.K28R021.datum173 hm0) ⟨4388, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R021.datum174 (mem021 Elkies28.K28R021.datum174 hm1) ⟨4389, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R021.datum175 (mem021 Elkies28.K28R021.datum175 hm2) ⟨4390, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134365

namespace Row134366
local instance : Fact (Nat.Prime 42743) := ⟨Elkies28.K28R021.datum178.prime⟩
noncomputable def split : SplitData 42743 where
  t0 := Elkies28.K28R021.datum178.translatedRoot
  t1 := Elkies28.K28R021.datum179.translatedRoot
  t2 := Elkies28.K28R021.datum180.translatedRoot
  exponent := Elkies28.K28R021.datum178.exponent
  root0 := Elkies28.K28R021.datum178.root
  root1 := Elkies28.K28R021.datum179.root
  root2 := Elkies28.K28R021.datum180.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134366)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4393, by decide⟩ ⟨4394, by decide⟩ ⟨4395, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134366) = [(4393, 2), (4394, 2), (4395, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum178 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum179 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum180 ∈ Elkies28.K28C021.rawData := by simp [Elkies28.K28C021.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R021.datum178 (mem021 Elkies28.K28R021.datum178 hm0) ⟨4393, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R021.datum179 (mem021 Elkies28.K28R021.datum179 hm1) ⟨4394, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R021.datum180 (mem021 Elkies28.K28R021.datum180 hm2) ⟨4395, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134366

namespace Row134367
local instance : Fact (Nat.Prime 43093) := ⟨Elkies28.K28R022.datum002.prime⟩
noncomputable def split : SplitData 43093 where
  t0 := Elkies28.K28R022.datum002.translatedRoot
  t1 := Elkies28.K28R022.datum003.translatedRoot
  t2 := Elkies28.K28R022.datum004.translatedRoot
  exponent := Elkies28.K28R022.datum002.exponent
  root0 := Elkies28.K28R022.datum002.root
  root1 := Elkies28.K28R022.datum003.root
  root2 := Elkies28.K28R022.datum004.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134367)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4417, by decide⟩ ⟨4418, by decide⟩ ⟨4419, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134367) = [(4417, 2), (4418, 2), (4419, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum002 ∈ Elkies28.K28C022.rawData := by simp [Elkies28.K28C022.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum003 ∈ Elkies28.K28C022.rawData := by simp [Elkies28.K28C022.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum004 ∈ Elkies28.K28C022.rawData := by simp [Elkies28.K28C022.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R022.datum002 (mem022 Elkies28.K28R022.datum002 hm0) ⟨4417, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R022.datum003 (mem022 Elkies28.K28R022.datum003 hm1) ⟨4418, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R022.datum004 (mem022 Elkies28.K28R022.datum004 hm2) ⟨4419, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134367

namespace Row134368
local instance : Fact (Nat.Prime 43103) := ⟨Elkies28.K28R022.datum005.prime⟩
noncomputable def split : SplitData 43103 where
  t0 := Elkies28.K28R022.datum005.translatedRoot
  t1 := Elkies28.K28R022.datum006.translatedRoot
  t2 := Elkies28.K28R022.datum007.translatedRoot
  exponent := Elkies28.K28R022.datum005.exponent
  root0 := Elkies28.K28R022.datum005.root
  root1 := Elkies28.K28R022.datum006.root
  root2 := Elkies28.K28R022.datum007.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134368)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4420, by decide⟩ ⟨4421, by decide⟩ ⟨4422, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134368) = [(4420, 2), (4421, 2), (4422, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum005 ∈ Elkies28.K28C022.rawData := by simp [Elkies28.K28C022.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum006 ∈ Elkies28.K28C022.rawData := by simp [Elkies28.K28C022.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum007 ∈ Elkies28.K28C022.rawData := by simp [Elkies28.K28C022.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R022.datum005 (mem022 Elkies28.K28R022.datum005 hm0) ⟨4420, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R022.datum006 (mem022 Elkies28.K28R022.datum006 hm1) ⟨4421, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R022.datum007 (mem022 Elkies28.K28R022.datum007 hm2) ⟨4422, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134368

namespace Row134369
local instance : Fact (Nat.Prime 43159) := ⟨Elkies28.K28R022.datum011.prime⟩
noncomputable def split : SplitData 43159 where
  t0 := Elkies28.K28R022.datum011.translatedRoot
  t1 := Elkies28.K28R022.datum012.translatedRoot
  t2 := Elkies28.K28R022.datum013.translatedRoot
  exponent := Elkies28.K28R022.datum011.exponent
  root0 := Elkies28.K28R022.datum011.root
  root1 := Elkies28.K28R022.datum012.root
  root2 := Elkies28.K28R022.datum013.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134369)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4426, by decide⟩ ⟨4427, by decide⟩ ⟨4428, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134369) = [(4426, 2), (4427, 2), (4428, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum011 ∈ Elkies28.K28C022.rawData := by simp [Elkies28.K28C022.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum012 ∈ Elkies28.K28C022.rawData := by simp [Elkies28.K28C022.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum013 ∈ Elkies28.K28C022.rawData := by simp [Elkies28.K28C022.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R022.datum011 (mem022 Elkies28.K28R022.datum011 hm0) ⟨4426, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R022.datum012 (mem022 Elkies28.K28R022.datum012 hm1) ⟨4427, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R022.datum013 (mem022 Elkies28.K28R022.datum013 hm2) ⟨4428, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134369

namespace Row134370
local instance : Fact (Nat.Prime 43291) := ⟨Elkies28.K28R022.datum022.prime⟩
noncomputable def split : SplitData 43291 where
  t0 := Elkies28.K28R022.datum022.translatedRoot
  t1 := Elkies28.K28R022.datum023.translatedRoot
  t2 := Elkies28.K28R022.datum024.translatedRoot
  exponent := Elkies28.K28R022.datum022.exponent
  root0 := Elkies28.K28R022.datum022.root
  root1 := Elkies28.K28R022.datum023.root
  root2 := Elkies28.K28R022.datum024.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134370)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4437, by decide⟩ ⟨4438, by decide⟩ ⟨4439, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134370) = [(4437, 2), (4438, 2), (4439, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum022 ∈ Elkies28.K28C022.rawData := by simp [Elkies28.K28C022.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum023 ∈ Elkies28.K28C022.rawData := by simp [Elkies28.K28C022.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum024 ∈ Elkies28.K28C022.rawData := by simp [Elkies28.K28C022.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R022.datum022 (mem022 Elkies28.K28R022.datum022 hm0) ⟨4437, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R022.datum023 (mem022 Elkies28.K28R022.datum023 hm1) ⟨4438, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R022.datum024 (mem022 Elkies28.K28R022.datum024 hm2) ⟨4439, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134370

namespace Row134371
local instance : Fact (Nat.Prime 43403) := ⟨Elkies28.K28R022.datum029.prime⟩
noncomputable def split : SplitData 43403 where
  t0 := Elkies28.K28R022.datum029.translatedRoot
  t1 := Elkies28.K28R022.datum030.translatedRoot
  t2 := Elkies28.K28R022.datum031.translatedRoot
  exponent := Elkies28.K28R022.datum029.exponent
  root0 := Elkies28.K28R022.datum029.root
  root1 := Elkies28.K28R022.datum030.root
  root2 := Elkies28.K28R022.datum031.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134371)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4444, by decide⟩ ⟨4445, by decide⟩ ⟨4446, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134371) = [(4444, 2), (4445, 2), (4446, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum029 ∈ Elkies28.K28C022.rawData := by simp [Elkies28.K28C022.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum030 ∈ Elkies28.K28C022.rawData := by simp [Elkies28.K28C022.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum031 ∈ Elkies28.K28C022.rawData := by simp [Elkies28.K28C022.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R022.datum029 (mem022 Elkies28.K28R022.datum029 hm0) ⟨4444, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R022.datum030 (mem022 Elkies28.K28R022.datum030 hm1) ⟨4445, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R022.datum031 (mem022 Elkies28.K28R022.datum031 hm2) ⟨4446, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134371

namespace Row134372
local instance : Fact (Nat.Prime 43451) := ⟨Elkies28.K28R022.datum035.prime⟩
noncomputable def split : SplitData 43451 where
  t0 := Elkies28.K28R022.datum035.translatedRoot
  t1 := Elkies28.K28R022.datum036.translatedRoot
  t2 := Elkies28.K28R022.datum037.translatedRoot
  exponent := Elkies28.K28R022.datum035.exponent
  root0 := Elkies28.K28R022.datum035.root
  root1 := Elkies28.K28R022.datum036.root
  root2 := Elkies28.K28R022.datum037.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134372)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4450, by decide⟩ ⟨4451, by decide⟩ ⟨4452, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134372) = [(4450, 2), (4451, 2), (4452, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum035 ∈ Elkies28.K28C022.rawData := by simp [Elkies28.K28C022.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum036 ∈ Elkies28.K28C022.rawData := by simp [Elkies28.K28C022.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum037 ∈ Elkies28.K28C022.rawData := by simp [Elkies28.K28C022.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R022.datum035 (mem022 Elkies28.K28R022.datum035 hm0) ⟨4450, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R022.datum036 (mem022 Elkies28.K28R022.datum036 hm1) ⟨4451, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R022.datum037 (mem022 Elkies28.K28R022.datum037 hm2) ⟨4452, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134372

namespace Row134373
local instance : Fact (Nat.Prime 43633) := ⟨Elkies28.K28R022.datum045.prime⟩
noncomputable def split : SplitData 43633 where
  t0 := Elkies28.K28R022.datum045.translatedRoot
  t1 := Elkies28.K28R022.datum046.translatedRoot
  t2 := Elkies28.K28R022.datum047.translatedRoot
  exponent := Elkies28.K28R022.datum045.exponent
  root0 := Elkies28.K28R022.datum045.root
  root1 := Elkies28.K28R022.datum046.root
  root2 := Elkies28.K28R022.datum047.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134373)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4460, by decide⟩ ⟨4461, by decide⟩ ⟨4462, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134373) = [(4460, 2), (4461, 2), (4462, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum045 ∈ Elkies28.K28C022.rawData := by simp [Elkies28.K28C022.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum046 ∈ Elkies28.K28C022.rawData := by simp [Elkies28.K28C022.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum047 ∈ Elkies28.K28C022.rawData := by simp [Elkies28.K28C022.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R022.datum045 (mem022 Elkies28.K28R022.datum045 hm0) ⟨4460, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R022.datum046 (mem022 Elkies28.K28R022.datum046 hm1) ⟨4461, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R022.datum047 (mem022 Elkies28.K28R022.datum047 hm2) ⟨4462, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134373

namespace Row134374
local instance : Fact (Nat.Prime 43649) := ⟨Elkies28.K28R022.datum048.prime⟩
noncomputable def split : SplitData 43649 where
  t0 := Elkies28.K28R022.datum048.translatedRoot
  t1 := Elkies28.K28R022.datum049.translatedRoot
  t2 := Elkies28.K28R022.datum050.translatedRoot
  exponent := Elkies28.K28R022.datum048.exponent
  root0 := Elkies28.K28R022.datum048.root
  root1 := Elkies28.K28R022.datum049.root
  root2 := Elkies28.K28R022.datum050.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134374)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4463, by decide⟩ ⟨4464, by decide⟩ ⟨4465, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134374) = [(4463, 2), (4464, 2), (4465, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum048 ∈ Elkies28.K28C022.rawData := by simp [Elkies28.K28C022.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum049 ∈ Elkies28.K28C022.rawData := by simp [Elkies28.K28C022.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum050 ∈ Elkies28.K28C022.rawData := by simp [Elkies28.K28C022.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R022.datum048 (mem022 Elkies28.K28R022.datum048 hm0) ⟨4463, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R022.datum049 (mem022 Elkies28.K28R022.datum049 hm1) ⟨4464, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R022.datum050 (mem022 Elkies28.K28R022.datum050 hm2) ⟨4465, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134374

namespace Row134375
local instance : Fact (Nat.Prime 43789) := ⟨Elkies28.K28R022.datum057.prime⟩
noncomputable def split : SplitData 43789 where
  t0 := Elkies28.K28R022.datum057.translatedRoot
  t1 := Elkies28.K28R022.datum058.translatedRoot
  t2 := Elkies28.K28R022.datum059.translatedRoot
  exponent := Elkies28.K28R022.datum057.exponent
  root0 := Elkies28.K28R022.datum057.root
  root1 := Elkies28.K28R022.datum058.root
  root2 := Elkies28.K28R022.datum059.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134375)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4472, by decide⟩ ⟨4473, by decide⟩ ⟨4474, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134375) = [(4472, 2), (4473, 2), (4474, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum057 ∈ Elkies28.K28C022.rawData := by simp [Elkies28.K28C022.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum058 ∈ Elkies28.K28C022.rawData := by simp [Elkies28.K28C022.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum059 ∈ Elkies28.K28C022.rawData := by simp [Elkies28.K28C022.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R022.datum057 (mem022 Elkies28.K28R022.datum057 hm0) ⟨4472, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R022.datum058 (mem022 Elkies28.K28R022.datum058 hm1) ⟨4473, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R022.datum059 (mem022 Elkies28.K28R022.datum059 hm2) ⟨4474, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134375

namespace Row134376
local instance : Fact (Nat.Prime 43943) := ⟨Elkies28.K28R022.datum068.prime⟩
noncomputable def split : SplitData 43943 where
  t0 := Elkies28.K28R022.datum068.translatedRoot
  t1 := Elkies28.K28R022.datum069.translatedRoot
  t2 := Elkies28.K28R022.datum070.translatedRoot
  exponent := Elkies28.K28R022.datum068.exponent
  root0 := Elkies28.K28R022.datum068.root
  root1 := Elkies28.K28R022.datum069.root
  root2 := Elkies28.K28R022.datum070.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134376)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4483, by decide⟩ ⟨4484, by decide⟩ ⟨4485, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134376) = [(4483, 2), (4484, 2), (4485, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum068 ∈ Elkies28.K28C022.rawData := by simp [Elkies28.K28C022.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum069 ∈ Elkies28.K28C022.rawData := by simp [Elkies28.K28C022.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum070 ∈ Elkies28.K28C022.rawData := by simp [Elkies28.K28C022.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R022.datum068 (mem022 Elkies28.K28R022.datum068 hm0) ⟨4483, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R022.datum069 (mem022 Elkies28.K28R022.datum069 hm1) ⟨4484, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R022.datum070 (mem022 Elkies28.K28R022.datum070 hm2) ⟨4485, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134376

namespace Row134377
local instance : Fact (Nat.Prime 43991) := ⟨Elkies28.K28R022.datum076.prime⟩
noncomputable def split : SplitData 43991 where
  t0 := Elkies28.K28R022.datum076.translatedRoot
  t1 := Elkies28.K28R022.datum077.translatedRoot
  t2 := Elkies28.K28R022.datum078.translatedRoot
  exponent := Elkies28.K28R022.datum076.exponent
  root0 := Elkies28.K28R022.datum076.root
  root1 := Elkies28.K28R022.datum077.root
  root2 := Elkies28.K28R022.datum078.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134377)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4491, by decide⟩ ⟨4492, by decide⟩ ⟨4493, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134377) = [(4491, 2), (4492, 2), (4493, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum076 ∈ Elkies28.K28C022.rawData := by simp [Elkies28.K28C022.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum077 ∈ Elkies28.K28C022.rawData := by simp [Elkies28.K28C022.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum078 ∈ Elkies28.K28C022.rawData := by simp [Elkies28.K28C022.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R022.datum076 (mem022 Elkies28.K28R022.datum076 hm0) ⟨4491, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R022.datum077 (mem022 Elkies28.K28R022.datum077 hm1) ⟨4492, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R022.datum078 (mem022 Elkies28.K28R022.datum078 hm2) ⟨4493, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134377

namespace Row134378
local instance : Fact (Nat.Prime 43997) := ⟨Elkies28.K28R022.datum079.prime⟩
noncomputable def split : SplitData 43997 where
  t0 := Elkies28.K28R022.datum079.translatedRoot
  t1 := Elkies28.K28R022.datum080.translatedRoot
  t2 := Elkies28.K28R022.datum081.translatedRoot
  exponent := Elkies28.K28R022.datum079.exponent
  root0 := Elkies28.K28R022.datum079.root
  root1 := Elkies28.K28R022.datum080.root
  root2 := Elkies28.K28R022.datum081.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134378)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4494, by decide⟩ ⟨4495, by decide⟩ ⟨4496, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134378) = [(4494, 2), (4495, 2), (4496, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum079 ∈ Elkies28.K28C022.rawData := by simp [Elkies28.K28C022.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum080 ∈ Elkies28.K28C022.rawData := by simp [Elkies28.K28C022.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum081 ∈ Elkies28.K28C022.rawData := by simp [Elkies28.K28C022.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R022.datum079 (mem022 Elkies28.K28R022.datum079 hm0) ⟨4494, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R022.datum080 (mem022 Elkies28.K28R022.datum080 hm1) ⟨4495, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R022.datum081 (mem022 Elkies28.K28R022.datum081 hm2) ⟨4496, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134378

namespace Row134379
local instance : Fact (Nat.Prime 44041) := ⟨Elkies28.K28R022.datum085.prime⟩
noncomputable def split : SplitData 44041 where
  t0 := Elkies28.K28R022.datum085.translatedRoot
  t1 := Elkies28.K28R022.datum086.translatedRoot
  t2 := Elkies28.K28R022.datum087.translatedRoot
  exponent := Elkies28.K28R022.datum085.exponent
  root0 := Elkies28.K28R022.datum085.root
  root1 := Elkies28.K28R022.datum086.root
  root2 := Elkies28.K28R022.datum087.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134379)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4500, by decide⟩ ⟨4501, by decide⟩ ⟨4502, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134379) = [(4500, 2), (4501, 2), (4502, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum085 ∈ Elkies28.K28C022.rawData := by simp [Elkies28.K28C022.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum086 ∈ Elkies28.K28C022.rawData := by simp [Elkies28.K28C022.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum087 ∈ Elkies28.K28C022.rawData := by simp [Elkies28.K28C022.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R022.datum085 (mem022 Elkies28.K28R022.datum085 hm0) ⟨4500, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R022.datum086 (mem022 Elkies28.K28R022.datum086 hm1) ⟨4501, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R022.datum087 (mem022 Elkies28.K28R022.datum087 hm2) ⟨4502, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134379

namespace Row134380
local instance : Fact (Nat.Prime 44059) := ⟨Elkies28.K28R022.datum088.prime⟩
noncomputable def split : SplitData 44059 where
  t0 := Elkies28.K28R022.datum088.translatedRoot
  t1 := Elkies28.K28R022.datum089.translatedRoot
  t2 := Elkies28.K28R022.datum090.translatedRoot
  exponent := Elkies28.K28R022.datum088.exponent
  root0 := Elkies28.K28R022.datum088.root
  root1 := Elkies28.K28R022.datum089.root
  root2 := Elkies28.K28R022.datum090.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134380)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4503, by decide⟩ ⟨4504, by decide⟩ ⟨4505, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134380) = [(4503, 2), (4504, 2), (4505, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum088 ∈ Elkies28.K28C022.rawData := by simp [Elkies28.K28C022.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum089 ∈ Elkies28.K28C022.rawData := by simp [Elkies28.K28C022.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum090 ∈ Elkies28.K28C022.rawData := by simp [Elkies28.K28C022.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R022.datum088 (mem022 Elkies28.K28R022.datum088 hm0) ⟨4503, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R022.datum089 (mem022 Elkies28.K28R022.datum089 hm1) ⟨4504, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R022.datum090 (mem022 Elkies28.K28R022.datum090 hm2) ⟨4505, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134380

namespace Row134381
local instance : Fact (Nat.Prime 44087) := ⟨Elkies28.K28R022.datum091.prime⟩
noncomputable def split : SplitData 44087 where
  t0 := Elkies28.K28R022.datum091.translatedRoot
  t1 := Elkies28.K28R022.datum092.translatedRoot
  t2 := Elkies28.K28R022.datum093.translatedRoot
  exponent := Elkies28.K28R022.datum091.exponent
  root0 := Elkies28.K28R022.datum091.root
  root1 := Elkies28.K28R022.datum092.root
  root2 := Elkies28.K28R022.datum093.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134381)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4506, by decide⟩ ⟨4507, by decide⟩ ⟨4508, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134381) = [(4506, 2), (4507, 2), (4508, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum091 ∈ Elkies28.K28C022.rawData := by simp [Elkies28.K28C022.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum092 ∈ Elkies28.K28C022.rawData := by simp [Elkies28.K28C022.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum093 ∈ Elkies28.K28C022.rawData := by simp [Elkies28.K28C022.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R022.datum091 (mem022 Elkies28.K28R022.datum091 hm0) ⟨4506, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R022.datum092 (mem022 Elkies28.K28R022.datum092 hm1) ⟨4507, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R022.datum093 (mem022 Elkies28.K28R022.datum093 hm2) ⟨4508, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134381

namespace Row134382
local instance : Fact (Nat.Prime 44089) := ⟨Elkies28.K28R022.datum094.prime⟩
noncomputable def split : SplitData 44089 where
  t0 := Elkies28.K28R022.datum094.translatedRoot
  t1 := Elkies28.K28R022.datum095.translatedRoot
  t2 := Elkies28.K28R022.datum096.translatedRoot
  exponent := Elkies28.K28R022.datum094.exponent
  root0 := Elkies28.K28R022.datum094.root
  root1 := Elkies28.K28R022.datum095.root
  root2 := Elkies28.K28R022.datum096.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134382)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4509, by decide⟩ ⟨4510, by decide⟩ ⟨4511, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134382) = [(4509, 2), (4510, 2), (4511, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum094 ∈ Elkies28.K28C022.rawData := by simp [Elkies28.K28C022.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum095 ∈ Elkies28.K28C022.rawData := by simp [Elkies28.K28C022.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum096 ∈ Elkies28.K28C022.rawData := by simp [Elkies28.K28C022.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R022.datum094 (mem022 Elkies28.K28R022.datum094 hm0) ⟨4509, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R022.datum095 (mem022 Elkies28.K28R022.datum095 hm1) ⟨4510, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R022.datum096 (mem022 Elkies28.K28R022.datum096 hm2) ⟨4511, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134382

namespace Row134383
local instance : Fact (Nat.Prime 44123) := ⟨Elkies28.K28R022.datum098.prime⟩
noncomputable def split : SplitData 44123 where
  t0 := Elkies28.K28R022.datum098.translatedRoot
  t1 := Elkies28.K28R022.datum099.translatedRoot
  t2 := Elkies28.K28R022.datum100.translatedRoot
  exponent := Elkies28.K28R022.datum098.exponent
  root0 := Elkies28.K28R022.datum098.root
  root1 := Elkies28.K28R022.datum099.root
  root2 := Elkies28.K28R022.datum100.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134383)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4513, by decide⟩ ⟨4514, by decide⟩ ⟨4515, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134383) = [(4513, 2), (4514, 2), (4515, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum098 ∈ Elkies28.K28C022.rawData := by simp [Elkies28.K28C022.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum099 ∈ Elkies28.K28C022.rawData := by simp [Elkies28.K28C022.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum100 ∈ Elkies28.K28C022.rawData := by simp [Elkies28.K28C022.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R022.datum098 (mem022 Elkies28.K28R022.datum098 hm0) ⟨4513, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R022.datum099 (mem022 Elkies28.K28R022.datum099 hm1) ⟨4514, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R022.datum100 (mem022 Elkies28.K28R022.datum100 hm2) ⟨4515, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134383

namespace Row134384
local instance : Fact (Nat.Prime 44159) := ⟨Elkies28.K28R022.datum103.prime⟩
noncomputable def split : SplitData 44159 where
  t0 := Elkies28.K28R022.datum103.translatedRoot
  t1 := Elkies28.K28R022.datum104.translatedRoot
  t2 := Elkies28.K28R022.datum105.translatedRoot
  exponent := Elkies28.K28R022.datum103.exponent
  root0 := Elkies28.K28R022.datum103.root
  root1 := Elkies28.K28R022.datum104.root
  root2 := Elkies28.K28R022.datum105.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134384)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4518, by decide⟩ ⟨4519, by decide⟩ ⟨4520, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134384) = [(4518, 2), (4519, 2), (4520, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum103 ∈ Elkies28.K28C022.rawData := by simp [Elkies28.K28C022.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum104 ∈ Elkies28.K28C022.rawData := by simp [Elkies28.K28C022.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum105 ∈ Elkies28.K28C022.rawData := by simp [Elkies28.K28C022.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R022.datum103 (mem022 Elkies28.K28R022.datum103 hm0) ⟨4518, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R022.datum104 (mem022 Elkies28.K28R022.datum104 hm1) ⟨4519, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R022.datum105 (mem022 Elkies28.K28R022.datum105 hm2) ⟨4520, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134384

namespace Row134385
local instance : Fact (Nat.Prime 44533) := ⟨Elkies28.K28R022.datum126.prime⟩
noncomputable def split : SplitData 44533 where
  t0 := Elkies28.K28R022.datum126.translatedRoot
  t1 := Elkies28.K28R022.datum127.translatedRoot
  t2 := Elkies28.K28R022.datum128.translatedRoot
  exponent := Elkies28.K28R022.datum126.exponent
  root0 := Elkies28.K28R022.datum126.root
  root1 := Elkies28.K28R022.datum127.root
  root2 := Elkies28.K28R022.datum128.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134385)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4541, by decide⟩ ⟨4542, by decide⟩ ⟨4543, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134385) = [(4541, 2), (4542, 2), (4543, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum126 ∈ Elkies28.K28C022.rawData := by simp [Elkies28.K28C022.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum127 ∈ Elkies28.K28C022.rawData := by simp [Elkies28.K28C022.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum128 ∈ Elkies28.K28C022.rawData := by simp [Elkies28.K28C022.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R022.datum126 (mem022 Elkies28.K28R022.datum126 hm0) ⟨4541, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R022.datum127 (mem022 Elkies28.K28R022.datum127 hm1) ⟨4542, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R022.datum128 (mem022 Elkies28.K28R022.datum128 hm2) ⟨4543, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134385

namespace Row134386
local instance : Fact (Nat.Prime 44621) := ⟨Elkies28.K28R022.datum132.prime⟩
noncomputable def split : SplitData 44621 where
  t0 := Elkies28.K28R022.datum132.translatedRoot
  t1 := Elkies28.K28R022.datum133.translatedRoot
  t2 := Elkies28.K28R022.datum134.translatedRoot
  exponent := Elkies28.K28R022.datum132.exponent
  root0 := Elkies28.K28R022.datum132.root
  root1 := Elkies28.K28R022.datum133.root
  root2 := Elkies28.K28R022.datum134.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134386)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4547, by decide⟩ ⟨4548, by decide⟩ ⟨4549, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134386) = [(4547, 2), (4548, 2), (4549, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum132 ∈ Elkies28.K28C022.rawData := by simp [Elkies28.K28C022.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum133 ∈ Elkies28.K28C022.rawData := by simp [Elkies28.K28C022.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum134 ∈ Elkies28.K28C022.rawData := by simp [Elkies28.K28C022.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R022.datum132 (mem022 Elkies28.K28R022.datum132 hm0) ⟨4547, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R022.datum133 (mem022 Elkies28.K28R022.datum133 hm1) ⟨4548, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R022.datum134 (mem022 Elkies28.K28R022.datum134 hm2) ⟨4549, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134386

namespace Row134387
local instance : Fact (Nat.Prime 44651) := ⟨Elkies28.K28R022.datum136.prime⟩
noncomputable def split : SplitData 44651 where
  t0 := Elkies28.K28R022.datum136.translatedRoot
  t1 := Elkies28.K28R022.datum137.translatedRoot
  t2 := Elkies28.K28R022.datum138.translatedRoot
  exponent := Elkies28.K28R022.datum136.exponent
  root0 := Elkies28.K28R022.datum136.root
  root1 := Elkies28.K28R022.datum137.root
  root2 := Elkies28.K28R022.datum138.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134387)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4551, by decide⟩ ⟨4552, by decide⟩ ⟨4553, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134387) = [(4551, 2), (4552, 2), (4553, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum136 ∈ Elkies28.K28C022.rawData := by simp [Elkies28.K28C022.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum137 ∈ Elkies28.K28C022.rawData := by simp [Elkies28.K28C022.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum138 ∈ Elkies28.K28C022.rawData := by simp [Elkies28.K28C022.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R022.datum136 (mem022 Elkies28.K28R022.datum136 hm0) ⟨4551, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R022.datum137 (mem022 Elkies28.K28R022.datum137 hm1) ⟨4552, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R022.datum138 (mem022 Elkies28.K28R022.datum138 hm2) ⟨4553, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134387

namespace Row134388
local instance : Fact (Nat.Prime 44789) := ⟨Elkies28.K28R022.datum146.prime⟩
noncomputable def split : SplitData 44789 where
  t0 := Elkies28.K28R022.datum146.translatedRoot
  t1 := Elkies28.K28R022.datum147.translatedRoot
  t2 := Elkies28.K28R022.datum148.translatedRoot
  exponent := Elkies28.K28R022.datum146.exponent
  root0 := Elkies28.K28R022.datum146.root
  root1 := Elkies28.K28R022.datum147.root
  root2 := Elkies28.K28R022.datum148.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134388)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4561, by decide⟩ ⟨4562, by decide⟩ ⟨4563, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134388) = [(4561, 2), (4562, 2), (4563, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum146 ∈ Elkies28.K28C022.rawData := by simp [Elkies28.K28C022.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum147 ∈ Elkies28.K28C022.rawData := by simp [Elkies28.K28C022.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum148 ∈ Elkies28.K28C022.rawData := by simp [Elkies28.K28C022.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R022.datum146 (mem022 Elkies28.K28R022.datum146 hm0) ⟨4561, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R022.datum147 (mem022 Elkies28.K28R022.datum147 hm1) ⟨4562, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R022.datum148 (mem022 Elkies28.K28R022.datum148 hm2) ⟨4563, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134388

namespace Row134389
local instance : Fact (Nat.Prime 44879) := ⟨Elkies28.K28R022.datum152.prime⟩
noncomputable def split : SplitData 44879 where
  t0 := Elkies28.K28R022.datum152.translatedRoot
  t1 := Elkies28.K28R022.datum153.translatedRoot
  t2 := Elkies28.K28R022.datum154.translatedRoot
  exponent := Elkies28.K28R022.datum152.exponent
  root0 := Elkies28.K28R022.datum152.root
  root1 := Elkies28.K28R022.datum153.root
  root2 := Elkies28.K28R022.datum154.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134389)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4567, by decide⟩ ⟨4568, by decide⟩ ⟨4569, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134389) = [(4567, 2), (4568, 2), (4569, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum152 ∈ Elkies28.K28C022.rawData := by simp [Elkies28.K28C022.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum153 ∈ Elkies28.K28C022.rawData := by simp [Elkies28.K28C022.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum154 ∈ Elkies28.K28C022.rawData := by simp [Elkies28.K28C022.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R022.datum152 (mem022 Elkies28.K28R022.datum152 hm0) ⟨4567, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R022.datum153 (mem022 Elkies28.K28R022.datum153 hm1) ⟨4568, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R022.datum154 (mem022 Elkies28.K28R022.datum154 hm2) ⟨4569, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134389

namespace Row134390
local instance : Fact (Nat.Prime 44917) := ⟨Elkies28.K28R022.datum158.prime⟩
noncomputable def split : SplitData 44917 where
  t0 := Elkies28.K28R022.datum158.translatedRoot
  t1 := Elkies28.K28R022.datum159.translatedRoot
  t2 := Elkies28.K28R022.datum160.translatedRoot
  exponent := Elkies28.K28R022.datum158.exponent
  root0 := Elkies28.K28R022.datum158.root
  root1 := Elkies28.K28R022.datum159.root
  root2 := Elkies28.K28R022.datum160.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134390)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4573, by decide⟩ ⟨4574, by decide⟩ ⟨4575, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134390) = [(4573, 2), (4574, 2), (4575, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum158 ∈ Elkies28.K28C022.rawData := by simp [Elkies28.K28C022.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum159 ∈ Elkies28.K28C022.rawData := by simp [Elkies28.K28C022.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum160 ∈ Elkies28.K28C022.rawData := by simp [Elkies28.K28C022.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R022.datum158 (mem022 Elkies28.K28R022.datum158 hm0) ⟨4573, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R022.datum159 (mem022 Elkies28.K28R022.datum159 hm1) ⟨4574, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R022.datum160 (mem022 Elkies28.K28R022.datum160 hm2) ⟨4575, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134390

namespace Row134391
local instance : Fact (Nat.Prime 45083) := ⟨Elkies28.K28R022.datum173.prime⟩
noncomputable def split : SplitData 45083 where
  t0 := Elkies28.K28R022.datum173.translatedRoot
  t1 := Elkies28.K28R022.datum174.translatedRoot
  t2 := Elkies28.K28R022.datum175.translatedRoot
  exponent := Elkies28.K28R022.datum173.exponent
  root0 := Elkies28.K28R022.datum173.root
  root1 := Elkies28.K28R022.datum174.root
  root2 := Elkies28.K28R022.datum175.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134391)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4588, by decide⟩ ⟨4589, by decide⟩ ⟨4590, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134391) = [(4588, 2), (4589, 2), (4590, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum173 ∈ Elkies28.K28C022.rawData := by simp [Elkies28.K28C022.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum174 ∈ Elkies28.K28C022.rawData := by simp [Elkies28.K28C022.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum175 ∈ Elkies28.K28C022.rawData := by simp [Elkies28.K28C022.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R022.datum173 (mem022 Elkies28.K28R022.datum173 hm0) ⟨4588, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R022.datum174 (mem022 Elkies28.K28R022.datum174 hm1) ⟨4589, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R022.datum175 (mem022 Elkies28.K28R022.datum175 hm2) ⟨4590, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134391

namespace Row134392
local instance : Fact (Nat.Prime 45121) := ⟨Elkies28.K28R022.datum177.prime⟩
noncomputable def split : SplitData 45121 where
  t0 := Elkies28.K28R022.datum177.translatedRoot
  t1 := Elkies28.K28R022.datum178.translatedRoot
  t2 := Elkies28.K28R022.datum179.translatedRoot
  exponent := Elkies28.K28R022.datum177.exponent
  root0 := Elkies28.K28R022.datum177.root
  root1 := Elkies28.K28R022.datum178.root
  root2 := Elkies28.K28R022.datum179.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134392)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4592, by decide⟩ ⟨4593, by decide⟩ ⟨4594, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134392) = [(4592, 2), (4593, 2), (4594, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum177 ∈ Elkies28.K28C022.rawData := by simp [Elkies28.K28C022.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum178 ∈ Elkies28.K28C022.rawData := by simp [Elkies28.K28C022.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum179 ∈ Elkies28.K28C022.rawData := by simp [Elkies28.K28C022.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R022.datum177 (mem022 Elkies28.K28R022.datum177 hm0) ⟨4592, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R022.datum178 (mem022 Elkies28.K28R022.datum178 hm1) ⟨4593, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R022.datum179 (mem022 Elkies28.K28R022.datum179 hm2) ⟨4594, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134392

namespace Row134393
local instance : Fact (Nat.Prime 45289) := ⟨Elkies28.K28R022.datum191.prime⟩
noncomputable def split : SplitData 45289 where
  t0 := Elkies28.K28R022.datum191.translatedRoot
  t1 := Elkies28.K28R022.datum192.translatedRoot
  t2 := Elkies28.K28R022.datum193.translatedRoot
  exponent := Elkies28.K28R022.datum191.exponent
  root0 := Elkies28.K28R022.datum191.root
  root1 := Elkies28.K28R022.datum192.root
  root2 := Elkies28.K28R022.datum193.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134393)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4606, by decide⟩ ⟨4607, by decide⟩ ⟨4608, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134393) = [(4606, 2), (4607, 2), (4608, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum191 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum192 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum193 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R022.datum191 (mem023 Elkies28.K28R022.datum191 hm0) ⟨4606, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R022.datum192 (mem023 Elkies28.K28R022.datum192 hm1) ⟨4607, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R022.datum193 (mem023 Elkies28.K28R022.datum193 hm2) ⟨4608, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134393

namespace Row134394
local instance : Fact (Nat.Prime 45413) := ⟨Elkies28.K28R022.datum199.prime⟩
noncomputable def split : SplitData 45413 where
  t0 := Elkies28.K28R022.datum199.translatedRoot
  t1 := Elkies28.K28R023.datum000.translatedRoot
  t2 := Elkies28.K28R023.datum001.translatedRoot
  exponent := Elkies28.K28R022.datum199.exponent
  root0 := Elkies28.K28R022.datum199.root
  root1 := Elkies28.K28R023.datum000.root
  root2 := Elkies28.K28R023.datum001.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134394)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4614, by decide⟩ ⟨4615, by decide⟩ ⟨4616, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134394) = [(4614, 2), (4615, 2), (4616, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum199 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum000 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum001 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R022.datum199 (mem023 Elkies28.K28R022.datum199 hm0) ⟨4614, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R023.datum000 (mem023 Elkies28.K28R023.datum000 hm1) ⟨4615, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R023.datum001 (mem023 Elkies28.K28R023.datum001 hm2) ⟨4616, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134394

namespace Row134395
local instance : Fact (Nat.Prime 45631) := ⟨Elkies28.K28R023.datum010.prime⟩
noncomputable def split : SplitData 45631 where
  t0 := Elkies28.K28R023.datum010.translatedRoot
  t1 := Elkies28.K28R023.datum011.translatedRoot
  t2 := Elkies28.K28R023.datum012.translatedRoot
  exponent := Elkies28.K28R023.datum010.exponent
  root0 := Elkies28.K28R023.datum010.root
  root1 := Elkies28.K28R023.datum011.root
  root2 := Elkies28.K28R023.datum012.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134395)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4625, by decide⟩ ⟨4626, by decide⟩ ⟨4627, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134395) = [(4625, 2), (4626, 2), (4627, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum010 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum011 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum012 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R023.datum010 (mem023 Elkies28.K28R023.datum010 hm0) ⟨4625, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R023.datum011 (mem023 Elkies28.K28R023.datum011 hm1) ⟨4626, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R023.datum012 (mem023 Elkies28.K28R023.datum012 hm2) ⟨4627, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134395

namespace Row134396
local instance : Fact (Nat.Prime 45763) := ⟨Elkies28.K28R023.datum019.prime⟩
noncomputable def split : SplitData 45763 where
  t0 := Elkies28.K28R023.datum019.translatedRoot
  t1 := Elkies28.K28R023.datum020.translatedRoot
  t2 := Elkies28.K28R023.datum021.translatedRoot
  exponent := Elkies28.K28R023.datum019.exponent
  root0 := Elkies28.K28R023.datum019.root
  root1 := Elkies28.K28R023.datum020.root
  root2 := Elkies28.K28R023.datum021.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134396)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4634, by decide⟩ ⟨4635, by decide⟩ ⟨4636, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134396) = [(4634, 2), (4635, 2), (4636, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum019 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum020 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum021 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R023.datum019 (mem023 Elkies28.K28R023.datum019 hm0) ⟨4634, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R023.datum020 (mem023 Elkies28.K28R023.datum020 hm1) ⟨4635, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R023.datum021 (mem023 Elkies28.K28R023.datum021 hm2) ⟨4636, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134396

namespace Row134397
local instance : Fact (Nat.Prime 45821) := ⟨Elkies28.K28R023.datum025.prime⟩
noncomputable def split : SplitData 45821 where
  t0 := Elkies28.K28R023.datum025.translatedRoot
  t1 := Elkies28.K28R023.datum026.translatedRoot
  t2 := Elkies28.K28R023.datum027.translatedRoot
  exponent := Elkies28.K28R023.datum025.exponent
  root0 := Elkies28.K28R023.datum025.root
  root1 := Elkies28.K28R023.datum026.root
  root2 := Elkies28.K28R023.datum027.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134397)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4640, by decide⟩ ⟨4641, by decide⟩ ⟨4642, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134397) = [(4640, 2), (4641, 2), (4642, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum025 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum026 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum027 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R023.datum025 (mem023 Elkies28.K28R023.datum025 hm0) ⟨4640, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R023.datum026 (mem023 Elkies28.K28R023.datum026 hm1) ⟨4641, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R023.datum027 (mem023 Elkies28.K28R023.datum027 hm2) ⟨4642, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134397

namespace Row134398
local instance : Fact (Nat.Prime 45863) := ⟨Elkies28.K28R023.datum033.prime⟩
noncomputable def split : SplitData 45863 where
  t0 := Elkies28.K28R023.datum033.translatedRoot
  t1 := Elkies28.K28R023.datum034.translatedRoot
  t2 := Elkies28.K28R023.datum035.translatedRoot
  exponent := Elkies28.K28R023.datum033.exponent
  root0 := Elkies28.K28R023.datum033.root
  root1 := Elkies28.K28R023.datum034.root
  root2 := Elkies28.K28R023.datum035.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134398)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4648, by decide⟩ ⟨4649, by decide⟩ ⟨4650, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134398) = [(4648, 2), (4649, 2), (4650, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum033 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum034 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum035 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R023.datum033 (mem023 Elkies28.K28R023.datum033 hm0) ⟨4648, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R023.datum034 (mem023 Elkies28.K28R023.datum034 hm1) ⟨4649, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R023.datum035 (mem023 Elkies28.K28R023.datum035 hm2) ⟨4650, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134398

namespace Row134399
local instance : Fact (Nat.Prime 45893) := ⟨Elkies28.K28R023.datum038.prime⟩
noncomputable def split : SplitData 45893 where
  t0 := Elkies28.K28R023.datum038.translatedRoot
  t1 := Elkies28.K28R023.datum039.translatedRoot
  t2 := Elkies28.K28R023.datum040.translatedRoot
  exponent := Elkies28.K28R023.datum038.exponent
  root0 := Elkies28.K28R023.datum038.root
  root1 := Elkies28.K28R023.datum039.root
  root2 := Elkies28.K28R023.datum040.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134399)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4653, by decide⟩ ⟨4654, by decide⟩ ⟨4655, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134399) = [(4653, 2), (4654, 2), (4655, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum038 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum039 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum040 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R023.datum038 (mem023 Elkies28.K28R023.datum038 hm0) ⟨4653, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R023.datum039 (mem023 Elkies28.K28R023.datum039 hm1) ⟨4654, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R023.datum040 (mem023 Elkies28.K28R023.datum040 hm2) ⟨4655, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134399

namespace Row134400
local instance : Fact (Nat.Prime 45943) := ⟨Elkies28.K28R023.datum041.prime⟩
noncomputable def split : SplitData 45943 where
  t0 := Elkies28.K28R023.datum041.translatedRoot
  t1 := Elkies28.K28R023.datum042.translatedRoot
  t2 := Elkies28.K28R023.datum043.translatedRoot
  exponent := Elkies28.K28R023.datum041.exponent
  root0 := Elkies28.K28R023.datum041.root
  root1 := Elkies28.K28R023.datum042.root
  root2 := Elkies28.K28R023.datum043.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134400)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4656, by decide⟩ ⟨4657, by decide⟩ ⟨4658, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134400) = [(4656, 2), (4657, 2), (4658, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum041 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum042 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum043 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R023.datum041 (mem023 Elkies28.K28R023.datum041 hm0) ⟨4656, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R023.datum042 (mem023 Elkies28.K28R023.datum042 hm1) ⟨4657, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R023.datum043 (mem023 Elkies28.K28R023.datum043 hm2) ⟨4658, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134400

namespace Row134401
local instance : Fact (Nat.Prime 45949) := ⟨Elkies28.K28R023.datum044.prime⟩
noncomputable def split : SplitData 45949 where
  t0 := Elkies28.K28R023.datum044.translatedRoot
  t1 := Elkies28.K28R023.datum045.translatedRoot
  t2 := Elkies28.K28R023.datum046.translatedRoot
  exponent := Elkies28.K28R023.datum044.exponent
  root0 := Elkies28.K28R023.datum044.root
  root1 := Elkies28.K28R023.datum045.root
  root2 := Elkies28.K28R023.datum046.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134401)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4659, by decide⟩ ⟨4660, by decide⟩ ⟨4661, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134401) = [(4659, 2), (4660, 2), (4661, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum044 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum045 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum046 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R023.datum044 (mem023 Elkies28.K28R023.datum044 hm0) ⟨4659, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R023.datum045 (mem023 Elkies28.K28R023.datum045 hm1) ⟨4660, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R023.datum046 (mem023 Elkies28.K28R023.datum046 hm2) ⟨4661, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134401

namespace Row134402
local instance : Fact (Nat.Prime 45953) := ⟨Elkies28.K28R023.datum047.prime⟩
noncomputable def split : SplitData 45953 where
  t0 := Elkies28.K28R023.datum047.translatedRoot
  t1 := Elkies28.K28R023.datum048.translatedRoot
  t2 := Elkies28.K28R023.datum049.translatedRoot
  exponent := Elkies28.K28R023.datum047.exponent
  root0 := Elkies28.K28R023.datum047.root
  root1 := Elkies28.K28R023.datum048.root
  root2 := Elkies28.K28R023.datum049.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134402)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4662, by decide⟩ ⟨4663, by decide⟩ ⟨4664, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134402) = [(4662, 2), (4663, 2), (4664, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum047 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum048 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum049 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R023.datum047 (mem023 Elkies28.K28R023.datum047 hm0) ⟨4662, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R023.datum048 (mem023 Elkies28.K28R023.datum048 hm1) ⟨4663, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R023.datum049 (mem023 Elkies28.K28R023.datum049 hm2) ⟨4664, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134402

namespace Row134403
local instance : Fact (Nat.Prime 45959) := ⟨Elkies28.K28R023.datum050.prime⟩
noncomputable def split : SplitData 45959 where
  t0 := Elkies28.K28R023.datum050.translatedRoot
  t1 := Elkies28.K28R023.datum051.translatedRoot
  t2 := Elkies28.K28R023.datum052.translatedRoot
  exponent := Elkies28.K28R023.datum050.exponent
  root0 := Elkies28.K28R023.datum050.root
  root1 := Elkies28.K28R023.datum051.root
  root2 := Elkies28.K28R023.datum052.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134403)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4665, by decide⟩ ⟨4666, by decide⟩ ⟨4667, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134403) = [(4665, 2), (4666, 2), (4667, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum050 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum051 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum052 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R023.datum050 (mem023 Elkies28.K28R023.datum050 hm0) ⟨4665, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R023.datum051 (mem023 Elkies28.K28R023.datum051 hm1) ⟨4666, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R023.datum052 (mem023 Elkies28.K28R023.datum052 hm2) ⟨4667, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134403

namespace Row134404
local instance : Fact (Nat.Prime 46021) := ⟨Elkies28.K28R023.datum056.prime⟩
noncomputable def split : SplitData 46021 where
  t0 := Elkies28.K28R023.datum056.translatedRoot
  t1 := Elkies28.K28R023.datum057.translatedRoot
  t2 := Elkies28.K28R023.datum058.translatedRoot
  exponent := Elkies28.K28R023.datum056.exponent
  root0 := Elkies28.K28R023.datum056.root
  root1 := Elkies28.K28R023.datum057.root
  root2 := Elkies28.K28R023.datum058.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134404)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4671, by decide⟩ ⟨4672, by decide⟩ ⟨4673, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134404) = [(4671, 2), (4672, 2), (4673, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum056 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum057 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum058 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R023.datum056 (mem023 Elkies28.K28R023.datum056 hm0) ⟨4671, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R023.datum057 (mem023 Elkies28.K28R023.datum057 hm1) ⟨4672, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R023.datum058 (mem023 Elkies28.K28R023.datum058 hm2) ⟨4673, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134404

namespace Row134405
local instance : Fact (Nat.Prime 46073) := ⟨Elkies28.K28R023.datum062.prime⟩
noncomputable def split : SplitData 46073 where
  t0 := Elkies28.K28R023.datum062.translatedRoot
  t1 := Elkies28.K28R023.datum063.translatedRoot
  t2 := Elkies28.K28R023.datum064.translatedRoot
  exponent := Elkies28.K28R023.datum062.exponent
  root0 := Elkies28.K28R023.datum062.root
  root1 := Elkies28.K28R023.datum063.root
  root2 := Elkies28.K28R023.datum064.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134405)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4677, by decide⟩ ⟨4678, by decide⟩ ⟨4679, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134405) = [(4677, 2), (4678, 2), (4679, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum062 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum063 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum064 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R023.datum062 (mem023 Elkies28.K28R023.datum062 hm0) ⟨4677, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R023.datum063 (mem023 Elkies28.K28R023.datum063 hm1) ⟨4678, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R023.datum064 (mem023 Elkies28.K28R023.datum064 hm2) ⟨4679, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134405

namespace Row134406
local instance : Fact (Nat.Prime 46327) := ⟨Elkies28.K28R023.datum076.prime⟩
noncomputable def split : SplitData 46327 where
  t0 := Elkies28.K28R023.datum076.translatedRoot
  t1 := Elkies28.K28R023.datum077.translatedRoot
  t2 := Elkies28.K28R023.datum078.translatedRoot
  exponent := Elkies28.K28R023.datum076.exponent
  root0 := Elkies28.K28R023.datum076.root
  root1 := Elkies28.K28R023.datum077.root
  root2 := Elkies28.K28R023.datum078.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134406)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4691, by decide⟩ ⟨4692, by decide⟩ ⟨4693, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134406) = [(4691, 2), (4692, 2), (4693, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum076 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum077 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum078 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R023.datum076 (mem023 Elkies28.K28R023.datum076 hm0) ⟨4691, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R023.datum077 (mem023 Elkies28.K28R023.datum077 hm1) ⟨4692, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R023.datum078 (mem023 Elkies28.K28R023.datum078 hm2) ⟨4693, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134406

namespace Row134407
local instance : Fact (Nat.Prime 46337) := ⟨Elkies28.K28R023.datum079.prime⟩
noncomputable def split : SplitData 46337 where
  t0 := Elkies28.K28R023.datum079.translatedRoot
  t1 := Elkies28.K28R023.datum080.translatedRoot
  t2 := Elkies28.K28R023.datum081.translatedRoot
  exponent := Elkies28.K28R023.datum079.exponent
  root0 := Elkies28.K28R023.datum079.root
  root1 := Elkies28.K28R023.datum080.root
  root2 := Elkies28.K28R023.datum081.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134407)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4694, by decide⟩ ⟨4695, by decide⟩ ⟨4696, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134407) = [(4694, 2), (4695, 2), (4696, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum079 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum080 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum081 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R023.datum079 (mem023 Elkies28.K28R023.datum079 hm0) ⟨4694, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R023.datum080 (mem023 Elkies28.K28R023.datum080 hm1) ⟨4695, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R023.datum081 (mem023 Elkies28.K28R023.datum081 hm2) ⟨4696, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134407

namespace Row134408
local instance : Fact (Nat.Prime 46441) := ⟨Elkies28.K28R023.datum084.prime⟩
noncomputable def split : SplitData 46441 where
  t0 := Elkies28.K28R023.datum084.translatedRoot
  t1 := Elkies28.K28R023.datum085.translatedRoot
  t2 := Elkies28.K28R023.datum086.translatedRoot
  exponent := Elkies28.K28R023.datum084.exponent
  root0 := Elkies28.K28R023.datum084.root
  root1 := Elkies28.K28R023.datum085.root
  root2 := Elkies28.K28R023.datum086.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134408)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4699, by decide⟩ ⟨4700, by decide⟩ ⟨4701, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134408) = [(4699, 2), (4700, 2), (4701, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum084 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum085 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum086 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R023.datum084 (mem023 Elkies28.K28R023.datum084 hm0) ⟨4699, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R023.datum085 (mem023 Elkies28.K28R023.datum085 hm1) ⟨4700, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R023.datum086 (mem023 Elkies28.K28R023.datum086 hm2) ⟨4701, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134408

namespace Row134409
local instance : Fact (Nat.Prime 46489) := ⟨Elkies28.K28R023.datum089.prime⟩
noncomputable def split : SplitData 46489 where
  t0 := Elkies28.K28R023.datum089.translatedRoot
  t1 := Elkies28.K28R023.datum090.translatedRoot
  t2 := Elkies28.K28R023.datum091.translatedRoot
  exponent := Elkies28.K28R023.datum089.exponent
  root0 := Elkies28.K28R023.datum089.root
  root1 := Elkies28.K28R023.datum090.root
  root2 := Elkies28.K28R023.datum091.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134409)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4704, by decide⟩ ⟨4705, by decide⟩ ⟨4706, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134409) = [(4704, 2), (4705, 2), (4706, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum089 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum090 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum091 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R023.datum089 (mem023 Elkies28.K28R023.datum089 hm0) ⟨4704, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R023.datum090 (mem023 Elkies28.K28R023.datum090 hm1) ⟨4705, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R023.datum091 (mem023 Elkies28.K28R023.datum091 hm2) ⟨4706, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134409

namespace Row134410
local instance : Fact (Nat.Prime 46499) := ⟨Elkies28.K28R023.datum092.prime⟩
noncomputable def split : SplitData 46499 where
  t0 := Elkies28.K28R023.datum092.translatedRoot
  t1 := Elkies28.K28R023.datum093.translatedRoot
  t2 := Elkies28.K28R023.datum094.translatedRoot
  exponent := Elkies28.K28R023.datum092.exponent
  root0 := Elkies28.K28R023.datum092.root
  root1 := Elkies28.K28R023.datum093.root
  root2 := Elkies28.K28R023.datum094.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134410)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4707, by decide⟩ ⟨4708, by decide⟩ ⟨4709, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134410) = [(4707, 2), (4708, 2), (4709, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum092 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum093 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum094 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R023.datum092 (mem023 Elkies28.K28R023.datum092 hm0) ⟨4707, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R023.datum093 (mem023 Elkies28.K28R023.datum093 hm1) ⟨4708, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R023.datum094 (mem023 Elkies28.K28R023.datum094 hm2) ⟨4709, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134410

namespace Row134411
local instance : Fact (Nat.Prime 46507) := ⟨Elkies28.K28R023.datum095.prime⟩
noncomputable def split : SplitData 46507 where
  t0 := Elkies28.K28R023.datum095.translatedRoot
  t1 := Elkies28.K28R023.datum096.translatedRoot
  t2 := Elkies28.K28R023.datum097.translatedRoot
  exponent := Elkies28.K28R023.datum095.exponent
  root0 := Elkies28.K28R023.datum095.root
  root1 := Elkies28.K28R023.datum096.root
  root2 := Elkies28.K28R023.datum097.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134411)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4710, by decide⟩ ⟨4711, by decide⟩ ⟨4712, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134411) = [(4710, 2), (4711, 2), (4712, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum095 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum096 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum097 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R023.datum095 (mem023 Elkies28.K28R023.datum095 hm0) ⟨4710, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R023.datum096 (mem023 Elkies28.K28R023.datum096 hm1) ⟨4711, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R023.datum097 (mem023 Elkies28.K28R023.datum097 hm2) ⟨4712, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134411

namespace Row134412
local instance : Fact (Nat.Prime 46559) := ⟨Elkies28.K28R023.datum100.prime⟩
noncomputable def split : SplitData 46559 where
  t0 := Elkies28.K28R023.datum100.translatedRoot
  t1 := Elkies28.K28R023.datum101.translatedRoot
  t2 := Elkies28.K28R023.datum102.translatedRoot
  exponent := Elkies28.K28R023.datum100.exponent
  root0 := Elkies28.K28R023.datum100.root
  root1 := Elkies28.K28R023.datum101.root
  root2 := Elkies28.K28R023.datum102.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134412)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4715, by decide⟩ ⟨4716, by decide⟩ ⟨4717, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134412) = [(4715, 2), (4716, 2), (4717, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum100 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum101 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum102 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R023.datum100 (mem023 Elkies28.K28R023.datum100 hm0) ⟨4715, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R023.datum101 (mem023 Elkies28.K28R023.datum101 hm1) ⟨4716, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R023.datum102 (mem023 Elkies28.K28R023.datum102 hm2) ⟨4717, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134412

namespace Row134413
local instance : Fact (Nat.Prime 46649) := ⟨Elkies28.K28R023.datum107.prime⟩
noncomputable def split : SplitData 46649 where
  t0 := Elkies28.K28R023.datum107.translatedRoot
  t1 := Elkies28.K28R023.datum108.translatedRoot
  t2 := Elkies28.K28R023.datum109.translatedRoot
  exponent := Elkies28.K28R023.datum107.exponent
  root0 := Elkies28.K28R023.datum107.root
  root1 := Elkies28.K28R023.datum108.root
  root2 := Elkies28.K28R023.datum109.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134413)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4722, by decide⟩ ⟨4723, by decide⟩ ⟨4724, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134413) = [(4722, 2), (4723, 2), (4724, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum107 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum108 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum109 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R023.datum107 (mem023 Elkies28.K28R023.datum107 hm0) ⟨4722, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R023.datum108 (mem023 Elkies28.K28R023.datum108 hm1) ⟨4723, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R023.datum109 (mem023 Elkies28.K28R023.datum109 hm2) ⟨4724, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134413

namespace Row134414
local instance : Fact (Nat.Prime 46679) := ⟨Elkies28.K28R023.datum111.prime⟩
noncomputable def split : SplitData 46679 where
  t0 := Elkies28.K28R023.datum111.translatedRoot
  t1 := Elkies28.K28R023.datum112.translatedRoot
  t2 := Elkies28.K28R023.datum113.translatedRoot
  exponent := Elkies28.K28R023.datum111.exponent
  root0 := Elkies28.K28R023.datum111.root
  root1 := Elkies28.K28R023.datum112.root
  root2 := Elkies28.K28R023.datum113.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134414)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4726, by decide⟩ ⟨4727, by decide⟩ ⟨4728, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134414) = [(4726, 2), (4727, 2), (4728, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum111 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum112 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum113 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R023.datum111 (mem023 Elkies28.K28R023.datum111 hm0) ⟨4726, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R023.datum112 (mem023 Elkies28.K28R023.datum112 hm1) ⟨4727, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R023.datum113 (mem023 Elkies28.K28R023.datum113 hm2) ⟨4728, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134414

namespace Row134415
local instance : Fact (Nat.Prime 46703) := ⟨Elkies28.K28R023.datum117.prime⟩
noncomputable def split : SplitData 46703 where
  t0 := Elkies28.K28R023.datum117.translatedRoot
  t1 := Elkies28.K28R023.datum118.translatedRoot
  t2 := Elkies28.K28R023.datum119.translatedRoot
  exponent := Elkies28.K28R023.datum117.exponent
  root0 := Elkies28.K28R023.datum117.root
  root1 := Elkies28.K28R023.datum118.root
  root2 := Elkies28.K28R023.datum119.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134415)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4732, by decide⟩ ⟨4733, by decide⟩ ⟨4734, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134415) = [(4732, 2), (4733, 2), (4734, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum117 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum118 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum119 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R023.datum117 (mem023 Elkies28.K28R023.datum117 hm0) ⟨4732, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R023.datum118 (mem023 Elkies28.K28R023.datum118 hm1) ⟨4733, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R023.datum119 (mem023 Elkies28.K28R023.datum119 hm2) ⟨4734, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134415

namespace Row134416
local instance : Fact (Nat.Prime 46723) := ⟨Elkies28.K28R023.datum120.prime⟩
noncomputable def split : SplitData 46723 where
  t0 := Elkies28.K28R023.datum120.translatedRoot
  t1 := Elkies28.K28R023.datum121.translatedRoot
  t2 := Elkies28.K28R023.datum122.translatedRoot
  exponent := Elkies28.K28R023.datum120.exponent
  root0 := Elkies28.K28R023.datum120.root
  root1 := Elkies28.K28R023.datum121.root
  root2 := Elkies28.K28R023.datum122.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134416)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4735, by decide⟩ ⟨4736, by decide⟩ ⟨4737, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134416) = [(4735, 2), (4736, 2), (4737, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum120 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum121 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum122 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R023.datum120 (mem023 Elkies28.K28R023.datum120 hm0) ⟨4735, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R023.datum121 (mem023 Elkies28.K28R023.datum121 hm1) ⟨4736, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R023.datum122 (mem023 Elkies28.K28R023.datum122 hm2) ⟨4737, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134416

namespace Row134417
local instance : Fact (Nat.Prime 46771) := ⟨Elkies28.K28R023.datum126.prime⟩
noncomputable def split : SplitData 46771 where
  t0 := Elkies28.K28R023.datum126.translatedRoot
  t1 := Elkies28.K28R023.datum127.translatedRoot
  t2 := Elkies28.K28R023.datum128.translatedRoot
  exponent := Elkies28.K28R023.datum126.exponent
  root0 := Elkies28.K28R023.datum126.root
  root1 := Elkies28.K28R023.datum127.root
  root2 := Elkies28.K28R023.datum128.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134417)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4741, by decide⟩ ⟨4742, by decide⟩ ⟨4743, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134417) = [(4741, 2), (4742, 2), (4743, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum126 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum127 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum128 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R023.datum126 (mem023 Elkies28.K28R023.datum126 hm0) ⟨4741, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R023.datum127 (mem023 Elkies28.K28R023.datum127 hm1) ⟨4742, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R023.datum128 (mem023 Elkies28.K28R023.datum128 hm2) ⟨4743, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134417

namespace Row134418
local instance : Fact (Nat.Prime 46831) := ⟨Elkies28.K28R023.datum133.prime⟩
noncomputable def split : SplitData 46831 where
  t0 := Elkies28.K28R023.datum133.translatedRoot
  t1 := Elkies28.K28R023.datum134.translatedRoot
  t2 := Elkies28.K28R023.datum135.translatedRoot
  exponent := Elkies28.K28R023.datum133.exponent
  root0 := Elkies28.K28R023.datum133.root
  root1 := Elkies28.K28R023.datum134.root
  root2 := Elkies28.K28R023.datum135.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134418)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4748, by decide⟩ ⟨4749, by decide⟩ ⟨4750, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134418) = [(4748, 2), (4749, 2), (4750, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum133 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum134 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum135 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R023.datum133 (mem023 Elkies28.K28R023.datum133 hm0) ⟨4748, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R023.datum134 (mem023 Elkies28.K28R023.datum134 hm1) ⟨4749, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R023.datum135 (mem023 Elkies28.K28R023.datum135 hm2) ⟨4750, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134418

namespace Row134419
local instance : Fact (Nat.Prime 46867) := ⟨Elkies28.K28R023.datum137.prime⟩
noncomputable def split : SplitData 46867 where
  t0 := Elkies28.K28R023.datum137.translatedRoot
  t1 := Elkies28.K28R023.datum138.translatedRoot
  t2 := Elkies28.K28R023.datum139.translatedRoot
  exponent := Elkies28.K28R023.datum137.exponent
  root0 := Elkies28.K28R023.datum137.root
  root1 := Elkies28.K28R023.datum138.root
  root2 := Elkies28.K28R023.datum139.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134419)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4752, by decide⟩ ⟨4753, by decide⟩ ⟨4754, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134419) = [(4752, 2), (4753, 2), (4754, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum137 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum138 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum139 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R023.datum137 (mem023 Elkies28.K28R023.datum137 hm0) ⟨4752, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R023.datum138 (mem023 Elkies28.K28R023.datum138 hm1) ⟨4753, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R023.datum139 (mem023 Elkies28.K28R023.datum139 hm2) ⟨4754, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134419

namespace Row134420
local instance : Fact (Nat.Prime 46919) := ⟨Elkies28.K28R023.datum141.prime⟩
noncomputable def split : SplitData 46919 where
  t0 := Elkies28.K28R023.datum141.translatedRoot
  t1 := Elkies28.K28R023.datum142.translatedRoot
  t2 := Elkies28.K28R023.datum143.translatedRoot
  exponent := Elkies28.K28R023.datum141.exponent
  root0 := Elkies28.K28R023.datum141.root
  root1 := Elkies28.K28R023.datum142.root
  root2 := Elkies28.K28R023.datum143.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134420)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4756, by decide⟩ ⟨4757, by decide⟩ ⟨4758, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134420) = [(4756, 2), (4757, 2), (4758, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum141 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum142 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum143 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R023.datum141 (mem023 Elkies28.K28R023.datum141 hm0) ⟨4756, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R023.datum142 (mem023 Elkies28.K28R023.datum142 hm1) ⟨4757, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R023.datum143 (mem023 Elkies28.K28R023.datum143 hm2) ⟨4758, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134420

namespace Row134421
local instance : Fact (Nat.Prime 46957) := ⟨Elkies28.K28R023.datum145.prime⟩
noncomputable def split : SplitData 46957 where
  t0 := Elkies28.K28R023.datum145.translatedRoot
  t1 := Elkies28.K28R023.datum146.translatedRoot
  t2 := Elkies28.K28R023.datum147.translatedRoot
  exponent := Elkies28.K28R023.datum145.exponent
  root0 := Elkies28.K28R023.datum145.root
  root1 := Elkies28.K28R023.datum146.root
  root2 := Elkies28.K28R023.datum147.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134421)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4760, by decide⟩ ⟨4761, by decide⟩ ⟨4762, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134421) = [(4760, 2), (4761, 2), (4762, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum145 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum146 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum147 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R023.datum145 (mem023 Elkies28.K28R023.datum145 hm0) ⟨4760, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R023.datum146 (mem023 Elkies28.K28R023.datum146 hm1) ⟨4761, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R023.datum147 (mem023 Elkies28.K28R023.datum147 hm2) ⟨4762, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134421

namespace Row134422
local instance : Fact (Nat.Prime 47017) := ⟨Elkies28.K28R023.datum149.prime⟩
noncomputable def split : SplitData 47017 where
  t0 := Elkies28.K28R023.datum149.translatedRoot
  t1 := Elkies28.K28R023.datum150.translatedRoot
  t2 := Elkies28.K28R023.datum151.translatedRoot
  exponent := Elkies28.K28R023.datum149.exponent
  root0 := Elkies28.K28R023.datum149.root
  root1 := Elkies28.K28R023.datum150.root
  root2 := Elkies28.K28R023.datum151.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134422)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4764, by decide⟩ ⟨4765, by decide⟩ ⟨4766, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134422) = [(4764, 2), (4765, 2), (4766, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum149 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum150 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum151 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R023.datum149 (mem023 Elkies28.K28R023.datum149 hm0) ⟨4764, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R023.datum150 (mem023 Elkies28.K28R023.datum150 hm1) ⟨4765, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R023.datum151 (mem023 Elkies28.K28R023.datum151 hm2) ⟨4766, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134422

namespace Row134423
local instance : Fact (Nat.Prime 47059) := ⟨Elkies28.K28R023.datum154.prime⟩
noncomputable def split : SplitData 47059 where
  t0 := Elkies28.K28R023.datum154.translatedRoot
  t1 := Elkies28.K28R023.datum155.translatedRoot
  t2 := Elkies28.K28R023.datum156.translatedRoot
  exponent := Elkies28.K28R023.datum154.exponent
  root0 := Elkies28.K28R023.datum154.root
  root1 := Elkies28.K28R023.datum155.root
  root2 := Elkies28.K28R023.datum156.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134423)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4769, by decide⟩ ⟨4770, by decide⟩ ⟨4771, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134423) = [(4769, 2), (4770, 2), (4771, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum154 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum155 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum156 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R023.datum154 (mem023 Elkies28.K28R023.datum154 hm0) ⟨4769, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R023.datum155 (mem023 Elkies28.K28R023.datum155 hm1) ⟨4770, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R023.datum156 (mem023 Elkies28.K28R023.datum156 hm2) ⟨4771, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134423

namespace Row134424
local instance : Fact (Nat.Prime 47093) := ⟨Elkies28.K28R023.datum158.prime⟩
noncomputable def split : SplitData 47093 where
  t0 := Elkies28.K28R023.datum158.translatedRoot
  t1 := Elkies28.K28R023.datum159.translatedRoot
  t2 := Elkies28.K28R023.datum160.translatedRoot
  exponent := Elkies28.K28R023.datum158.exponent
  root0 := Elkies28.K28R023.datum158.root
  root1 := Elkies28.K28R023.datum159.root
  root2 := Elkies28.K28R023.datum160.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134424)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4773, by decide⟩ ⟨4774, by decide⟩ ⟨4775, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134424) = [(4773, 2), (4774, 2), (4775, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum158 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum159 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum160 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R023.datum158 (mem023 Elkies28.K28R023.datum158 hm0) ⟨4773, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R023.datum159 (mem023 Elkies28.K28R023.datum159 hm1) ⟨4774, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R023.datum160 (mem023 Elkies28.K28R023.datum160 hm2) ⟨4775, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134424

namespace Row134425
local instance : Fact (Nat.Prime 47221) := ⟨Elkies28.K28R023.datum166.prime⟩
noncomputable def split : SplitData 47221 where
  t0 := Elkies28.K28R023.datum166.translatedRoot
  t1 := Elkies28.K28R023.datum167.translatedRoot
  t2 := Elkies28.K28R023.datum168.translatedRoot
  exponent := Elkies28.K28R023.datum166.exponent
  root0 := Elkies28.K28R023.datum166.root
  root1 := Elkies28.K28R023.datum167.root
  root2 := Elkies28.K28R023.datum168.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134425)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4781, by decide⟩ ⟨4782, by decide⟩ ⟨4783, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134425) = [(4781, 2), (4782, 2), (4783, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum166 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum167 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum168 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R023.datum166 (mem023 Elkies28.K28R023.datum166 hm0) ⟨4781, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R023.datum167 (mem023 Elkies28.K28R023.datum167 hm1) ⟨4782, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R023.datum168 (mem023 Elkies28.K28R023.datum168 hm2) ⟨4783, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134425

namespace Row134426
local instance : Fact (Nat.Prime 47279) := ⟨Elkies28.K28R023.datum172.prime⟩
noncomputable def split : SplitData 47279 where
  t0 := Elkies28.K28R023.datum172.translatedRoot
  t1 := Elkies28.K28R023.datum173.translatedRoot
  t2 := Elkies28.K28R023.datum174.translatedRoot
  exponent := Elkies28.K28R023.datum172.exponent
  root0 := Elkies28.K28R023.datum172.root
  root1 := Elkies28.K28R023.datum173.root
  root2 := Elkies28.K28R023.datum174.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134426)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4787, by decide⟩ ⟨4788, by decide⟩ ⟨4789, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134426) = [(4787, 2), (4788, 2), (4789, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum172 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum173 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum174 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R023.datum172 (mem023 Elkies28.K28R023.datum172 hm0) ⟨4787, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R023.datum173 (mem023 Elkies28.K28R023.datum173 hm1) ⟨4788, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R023.datum174 (mem023 Elkies28.K28R023.datum174 hm2) ⟨4789, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134426

namespace Row134427
local instance : Fact (Nat.Prime 47303) := ⟨Elkies28.K28R023.datum176.prime⟩
noncomputable def split : SplitData 47303 where
  t0 := Elkies28.K28R023.datum176.translatedRoot
  t1 := Elkies28.K28R023.datum177.translatedRoot
  t2 := Elkies28.K28R023.datum178.translatedRoot
  exponent := Elkies28.K28R023.datum176.exponent
  root0 := Elkies28.K28R023.datum176.root
  root1 := Elkies28.K28R023.datum177.root
  root2 := Elkies28.K28R023.datum178.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134427)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4791, by decide⟩ ⟨4792, by decide⟩ ⟨4793, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134427) = [(4791, 2), (4792, 2), (4793, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum176 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum177 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum178 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R023.datum176 (mem023 Elkies28.K28R023.datum176 hm0) ⟨4791, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R023.datum177 (mem023 Elkies28.K28R023.datum177 hm1) ⟨4792, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R023.datum178 (mem023 Elkies28.K28R023.datum178 hm2) ⟨4793, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134427

namespace Row134428
local instance : Fact (Nat.Prime 47387) := ⟨Elkies28.K28R023.datum182.prime⟩
noncomputable def split : SplitData 47387 where
  t0 := Elkies28.K28R023.datum182.translatedRoot
  t1 := Elkies28.K28R023.datum183.translatedRoot
  t2 := Elkies28.K28R023.datum184.translatedRoot
  exponent := Elkies28.K28R023.datum182.exponent
  root0 := Elkies28.K28R023.datum182.root
  root1 := Elkies28.K28R023.datum183.root
  root2 := Elkies28.K28R023.datum184.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134428)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4797, by decide⟩ ⟨4798, by decide⟩ ⟨4799, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134428) = [(4797, 2), (4798, 2), (4799, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum182 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum183 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum184 ∈ Elkies28.K28C023.rawData := by simp [Elkies28.K28C023.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R023.datum182 (mem023 Elkies28.K28R023.datum182 hm0) ⟨4797, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R023.datum183 (mem023 Elkies28.K28R023.datum183 hm1) ⟨4798, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R023.datum184 (mem023 Elkies28.K28R023.datum184 hm2) ⟨4799, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134428

namespace Row134429
local instance : Fact (Nat.Prime 47497) := ⟨Elkies28.K28R023.datum188.prime⟩
noncomputable def split : SplitData 47497 where
  t0 := Elkies28.K28R023.datum188.translatedRoot
  t1 := Elkies28.K28R023.datum189.translatedRoot
  t2 := Elkies28.K28R023.datum190.translatedRoot
  exponent := Elkies28.K28R023.datum188.exponent
  root0 := Elkies28.K28R023.datum188.root
  root1 := Elkies28.K28R023.datum189.root
  root2 := Elkies28.K28R023.datum190.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134429)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4803, by decide⟩ ⟨4804, by decide⟩ ⟨4805, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134429) = [(4803, 2), (4804, 2), (4805, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum188 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum189 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum190 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R023.datum188 (mem024 Elkies28.K28R023.datum188 hm0) ⟨4803, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R023.datum189 (mem024 Elkies28.K28R023.datum189 hm1) ⟨4804, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R023.datum190 (mem024 Elkies28.K28R023.datum190 hm2) ⟨4805, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134429

namespace Row134430
local instance : Fact (Nat.Prime 47581) := ⟨Elkies28.K28R023.datum195.prime⟩
noncomputable def split : SplitData 47581 where
  t0 := Elkies28.K28R023.datum195.translatedRoot
  t1 := Elkies28.K28R023.datum196.translatedRoot
  t2 := Elkies28.K28R023.datum197.translatedRoot
  exponent := Elkies28.K28R023.datum195.exponent
  root0 := Elkies28.K28R023.datum195.root
  root1 := Elkies28.K28R023.datum196.root
  root2 := Elkies28.K28R023.datum197.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134430)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4810, by decide⟩ ⟨4811, by decide⟩ ⟨4812, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134430) = [(4810, 2), (4811, 2), (4812, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum195 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum196 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum197 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R023.datum195 (mem024 Elkies28.K28R023.datum195 hm0) ⟨4810, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R023.datum196 (mem024 Elkies28.K28R023.datum196 hm1) ⟨4811, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R023.datum197 (mem024 Elkies28.K28R023.datum197 hm2) ⟨4812, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134430

namespace Row134431
local instance : Fact (Nat.Prime 47591) := ⟨Elkies28.K28R023.datum198.prime⟩
noncomputable def split : SplitData 47591 where
  t0 := Elkies28.K28R023.datum198.translatedRoot
  t1 := Elkies28.K28R023.datum199.translatedRoot
  t2 := Elkies28.K28R024.datum000.translatedRoot
  exponent := Elkies28.K28R023.datum198.exponent
  root0 := Elkies28.K28R023.datum198.root
  root1 := Elkies28.K28R023.datum199.root
  root2 := Elkies28.K28R024.datum000.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134431)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4813, by decide⟩ ⟨4814, by decide⟩ ⟨4815, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134431) = [(4813, 2), (4814, 2), (4815, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum198 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum199 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum000 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R023.datum198 (mem024 Elkies28.K28R023.datum198 hm0) ⟨4813, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R023.datum199 (mem024 Elkies28.K28R023.datum199 hm1) ⟨4814, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R024.datum000 (mem024 Elkies28.K28R024.datum000 hm2) ⟨4815, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134431

namespace Row134432
local instance : Fact (Nat.Prime 47609) := ⟨Elkies28.K28R024.datum001.prime⟩
noncomputable def split : SplitData 47609 where
  t0 := Elkies28.K28R024.datum001.translatedRoot
  t1 := Elkies28.K28R024.datum002.translatedRoot
  t2 := Elkies28.K28R024.datum003.translatedRoot
  exponent := Elkies28.K28R024.datum001.exponent
  root0 := Elkies28.K28R024.datum001.root
  root1 := Elkies28.K28R024.datum002.root
  root2 := Elkies28.K28R024.datum003.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134432)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4816, by decide⟩ ⟨4817, by decide⟩ ⟨4818, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134432) = [(4816, 2), (4817, 2), (4818, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum001 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum002 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum003 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R024.datum001 (mem024 Elkies28.K28R024.datum001 hm0) ⟨4816, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R024.datum002 (mem024 Elkies28.K28R024.datum002 hm1) ⟨4817, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R024.datum003 (mem024 Elkies28.K28R024.datum003 hm2) ⟨4818, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134432

namespace Row134433
local instance : Fact (Nat.Prime 47653) := ⟨Elkies28.K28R024.datum006.prime⟩
noncomputable def split : SplitData 47653 where
  t0 := Elkies28.K28R024.datum006.translatedRoot
  t1 := Elkies28.K28R024.datum007.translatedRoot
  t2 := Elkies28.K28R024.datum008.translatedRoot
  exponent := Elkies28.K28R024.datum006.exponent
  root0 := Elkies28.K28R024.datum006.root
  root1 := Elkies28.K28R024.datum007.root
  root2 := Elkies28.K28R024.datum008.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134433)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4821, by decide⟩ ⟨4822, by decide⟩ ⟨4823, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134433) = [(4821, 2), (4822, 2), (4823, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum006 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum007 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum008 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R024.datum006 (mem024 Elkies28.K28R024.datum006 hm0) ⟨4821, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R024.datum007 (mem024 Elkies28.K28R024.datum007 hm1) ⟨4822, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R024.datum008 (mem024 Elkies28.K28R024.datum008 hm2) ⟨4823, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134433

namespace Row134434
local instance : Fact (Nat.Prime 47701) := ⟨Elkies28.K28R024.datum013.prime⟩
noncomputable def split : SplitData 47701 where
  t0 := Elkies28.K28R024.datum013.translatedRoot
  t1 := Elkies28.K28R024.datum014.translatedRoot
  t2 := Elkies28.K28R024.datum015.translatedRoot
  exponent := Elkies28.K28R024.datum013.exponent
  root0 := Elkies28.K28R024.datum013.root
  root1 := Elkies28.K28R024.datum014.root
  root2 := Elkies28.K28R024.datum015.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134434)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4828, by decide⟩ ⟨4829, by decide⟩ ⟨4830, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134434) = [(4828, 2), (4829, 2), (4830, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum013 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum014 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum015 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R024.datum013 (mem024 Elkies28.K28R024.datum013 hm0) ⟨4828, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R024.datum014 (mem024 Elkies28.K28R024.datum014 hm1) ⟨4829, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R024.datum015 (mem024 Elkies28.K28R024.datum015 hm2) ⟨4830, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134434

namespace Row134435
local instance : Fact (Nat.Prime 47741) := ⟨Elkies28.K28R024.datum018.prime⟩
noncomputable def split : SplitData 47741 where
  t0 := Elkies28.K28R024.datum018.translatedRoot
  t1 := Elkies28.K28R024.datum019.translatedRoot
  t2 := Elkies28.K28R024.datum020.translatedRoot
  exponent := Elkies28.K28R024.datum018.exponent
  root0 := Elkies28.K28R024.datum018.root
  root1 := Elkies28.K28R024.datum019.root
  root2 := Elkies28.K28R024.datum020.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134435)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4833, by decide⟩ ⟨4834, by decide⟩ ⟨4835, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134435) = [(4833, 2), (4834, 2), (4835, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum018 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum019 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum020 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R024.datum018 (mem024 Elkies28.K28R024.datum018 hm0) ⟨4833, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R024.datum019 (mem024 Elkies28.K28R024.datum019 hm1) ⟨4834, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R024.datum020 (mem024 Elkies28.K28R024.datum020 hm2) ⟨4835, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134435

namespace Row134436
local instance : Fact (Nat.Prime 47777) := ⟨Elkies28.K28R024.datum021.prime⟩
noncomputable def split : SplitData 47777 where
  t0 := Elkies28.K28R024.datum021.translatedRoot
  t1 := Elkies28.K28R024.datum022.translatedRoot
  t2 := Elkies28.K28R024.datum023.translatedRoot
  exponent := Elkies28.K28R024.datum021.exponent
  root0 := Elkies28.K28R024.datum021.root
  root1 := Elkies28.K28R024.datum022.root
  root2 := Elkies28.K28R024.datum023.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134436)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4836, by decide⟩ ⟨4837, by decide⟩ ⟨4838, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134436) = [(4836, 2), (4837, 2), (4838, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum021 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum022 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum023 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R024.datum021 (mem024 Elkies28.K28R024.datum021 hm0) ⟨4836, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R024.datum022 (mem024 Elkies28.K28R024.datum022 hm1) ⟨4837, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R024.datum023 (mem024 Elkies28.K28R024.datum023 hm2) ⟨4838, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134436

namespace Row134437
local instance : Fact (Nat.Prime 47791) := ⟨Elkies28.K28R024.datum024.prime⟩
noncomputable def split : SplitData 47791 where
  t0 := Elkies28.K28R024.datum024.translatedRoot
  t1 := Elkies28.K28R024.datum025.translatedRoot
  t2 := Elkies28.K28R024.datum026.translatedRoot
  exponent := Elkies28.K28R024.datum024.exponent
  root0 := Elkies28.K28R024.datum024.root
  root1 := Elkies28.K28R024.datum025.root
  root2 := Elkies28.K28R024.datum026.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134437)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4839, by decide⟩ ⟨4840, by decide⟩ ⟨4841, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134437) = [(4839, 2), (4840, 2), (4841, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum024 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum025 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum026 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R024.datum024 (mem024 Elkies28.K28R024.datum024 hm0) ⟨4839, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R024.datum025 (mem024 Elkies28.K28R024.datum025 hm1) ⟨4840, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R024.datum026 (mem024 Elkies28.K28R024.datum026 hm2) ⟨4841, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134437

namespace Row134438
local instance : Fact (Nat.Prime 47797) := ⟨Elkies28.K28R024.datum027.prime⟩
noncomputable def split : SplitData 47797 where
  t0 := Elkies28.K28R024.datum027.translatedRoot
  t1 := Elkies28.K28R024.datum028.translatedRoot
  t2 := Elkies28.K28R024.datum029.translatedRoot
  exponent := Elkies28.K28R024.datum027.exponent
  root0 := Elkies28.K28R024.datum027.root
  root1 := Elkies28.K28R024.datum028.root
  root2 := Elkies28.K28R024.datum029.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134438)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4842, by decide⟩ ⟨4843, by decide⟩ ⟨4844, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134438) = [(4842, 2), (4843, 2), (4844, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum027 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum028 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum029 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R024.datum027 (mem024 Elkies28.K28R024.datum027 hm0) ⟨4842, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R024.datum028 (mem024 Elkies28.K28R024.datum028 hm1) ⟨4843, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R024.datum029 (mem024 Elkies28.K28R024.datum029 hm2) ⟨4844, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134438

namespace Row134439
local instance : Fact (Nat.Prime 47933) := ⟨Elkies28.K28R024.datum039.prime⟩
noncomputable def split : SplitData 47933 where
  t0 := Elkies28.K28R024.datum039.translatedRoot
  t1 := Elkies28.K28R024.datum040.translatedRoot
  t2 := Elkies28.K28R024.datum041.translatedRoot
  exponent := Elkies28.K28R024.datum039.exponent
  root0 := Elkies28.K28R024.datum039.root
  root1 := Elkies28.K28R024.datum040.root
  root2 := Elkies28.K28R024.datum041.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134439)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4854, by decide⟩ ⟨4855, by decide⟩ ⟨4856, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134439) = [(4854, 2), (4855, 2), (4856, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum039 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum040 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum041 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R024.datum039 (mem024 Elkies28.K28R024.datum039 hm0) ⟨4854, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R024.datum040 (mem024 Elkies28.K28R024.datum040 hm1) ⟨4855, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R024.datum041 (mem024 Elkies28.K28R024.datum041 hm2) ⟨4856, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134439

namespace Row134440
local instance : Fact (Nat.Prime 47951) := ⟨Elkies28.K28R024.datum043.prime⟩
noncomputable def split : SplitData 47951 where
  t0 := Elkies28.K28R024.datum043.translatedRoot
  t1 := Elkies28.K28R024.datum044.translatedRoot
  t2 := Elkies28.K28R024.datum045.translatedRoot
  exponent := Elkies28.K28R024.datum043.exponent
  root0 := Elkies28.K28R024.datum043.root
  root1 := Elkies28.K28R024.datum044.root
  root2 := Elkies28.K28R024.datum045.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134440)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4858, by decide⟩ ⟨4859, by decide⟩ ⟨4860, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134440) = [(4858, 2), (4859, 2), (4860, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum043 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum044 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum045 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R024.datum043 (mem024 Elkies28.K28R024.datum043 hm0) ⟨4858, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R024.datum044 (mem024 Elkies28.K28R024.datum044 hm1) ⟨4859, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R024.datum045 (mem024 Elkies28.K28R024.datum045 hm2) ⟨4860, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134440

namespace Row134441
local instance : Fact (Nat.Prime 47977) := ⟨Elkies28.K28R024.datum048.prime⟩
noncomputable def split : SplitData 47977 where
  t0 := Elkies28.K28R024.datum048.translatedRoot
  t1 := Elkies28.K28R024.datum049.translatedRoot
  t2 := Elkies28.K28R024.datum050.translatedRoot
  exponent := Elkies28.K28R024.datum048.exponent
  root0 := Elkies28.K28R024.datum048.root
  root1 := Elkies28.K28R024.datum049.root
  root2 := Elkies28.K28R024.datum050.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134441)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4863, by decide⟩ ⟨4864, by decide⟩ ⟨4865, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134441) = [(4863, 2), (4864, 2), (4865, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum048 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum049 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum050 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R024.datum048 (mem024 Elkies28.K28R024.datum048 hm0) ⟨4863, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R024.datum049 (mem024 Elkies28.K28R024.datum049 hm1) ⟨4864, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R024.datum050 (mem024 Elkies28.K28R024.datum050 hm2) ⟨4865, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134441

namespace Row134442
local instance : Fact (Nat.Prime 48023) := ⟨Elkies28.K28R024.datum053.prime⟩
noncomputable def split : SplitData 48023 where
  t0 := Elkies28.K28R024.datum053.translatedRoot
  t1 := Elkies28.K28R024.datum054.translatedRoot
  t2 := Elkies28.K28R024.datum055.translatedRoot
  exponent := Elkies28.K28R024.datum053.exponent
  root0 := Elkies28.K28R024.datum053.root
  root1 := Elkies28.K28R024.datum054.root
  root2 := Elkies28.K28R024.datum055.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134442)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4868, by decide⟩ ⟨4869, by decide⟩ ⟨4870, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134442) = [(4868, 2), (4869, 2), (4870, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum053 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum054 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum055 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R024.datum053 (mem024 Elkies28.K28R024.datum053 hm0) ⟨4868, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R024.datum054 (mem024 Elkies28.K28R024.datum054 hm1) ⟨4869, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R024.datum055 (mem024 Elkies28.K28R024.datum055 hm2) ⟨4870, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134442

namespace Row134443
local instance : Fact (Nat.Prime 48197) := ⟨Elkies28.K28R024.datum065.prime⟩
noncomputable def split : SplitData 48197 where
  t0 := Elkies28.K28R024.datum065.translatedRoot
  t1 := Elkies28.K28R024.datum066.translatedRoot
  t2 := Elkies28.K28R024.datum067.translatedRoot
  exponent := Elkies28.K28R024.datum065.exponent
  root0 := Elkies28.K28R024.datum065.root
  root1 := Elkies28.K28R024.datum066.root
  root2 := Elkies28.K28R024.datum067.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134443)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4880, by decide⟩ ⟨4881, by decide⟩ ⟨4882, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134443) = [(4880, 2), (4881, 2), (4882, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum065 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum066 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum067 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R024.datum065 (mem024 Elkies28.K28R024.datum065 hm0) ⟨4880, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R024.datum066 (mem024 Elkies28.K28R024.datum066 hm1) ⟨4881, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R024.datum067 (mem024 Elkies28.K28R024.datum067 hm2) ⟨4882, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134443

namespace Row134444
local instance : Fact (Nat.Prime 48239) := ⟨Elkies28.K28R024.datum069.prime⟩
noncomputable def split : SplitData 48239 where
  t0 := Elkies28.K28R024.datum069.translatedRoot
  t1 := Elkies28.K28R024.datum070.translatedRoot
  t2 := Elkies28.K28R024.datum071.translatedRoot
  exponent := Elkies28.K28R024.datum069.exponent
  root0 := Elkies28.K28R024.datum069.root
  root1 := Elkies28.K28R024.datum070.root
  root2 := Elkies28.K28R024.datum071.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134444)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4884, by decide⟩ ⟨4885, by decide⟩ ⟨4886, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134444) = [(4884, 2), (4885, 2), (4886, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum069 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum070 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum071 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R024.datum069 (mem024 Elkies28.K28R024.datum069 hm0) ⟨4884, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R024.datum070 (mem024 Elkies28.K28R024.datum070 hm1) ⟨4885, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R024.datum071 (mem024 Elkies28.K28R024.datum071 hm2) ⟨4886, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134444

def part000 : List (Fin 149155) := [rowFin 134345, rowFin 134346, rowFin 134347, rowFin 134348, rowFin 134349, rowFin 134350, rowFin 134351, rowFin 134352, rowFin 134353, rowFin 134354]

def part001 : List (Fin 149155) := [rowFin 134355, rowFin 134356, rowFin 134357, rowFin 134358, rowFin 134359, rowFin 134360, rowFin 134361, rowFin 134362, rowFin 134363, rowFin 134364]

def part002 : List (Fin 149155) := [rowFin 134365, rowFin 134366, rowFin 134367, rowFin 134368, rowFin 134369, rowFin 134370, rowFin 134371, rowFin 134372, rowFin 134373, rowFin 134374]

def part003 : List (Fin 149155) := [rowFin 134375, rowFin 134376, rowFin 134377, rowFin 134378, rowFin 134379, rowFin 134380, rowFin 134381, rowFin 134382, rowFin 134383, rowFin 134384]

def part004 : List (Fin 149155) := [rowFin 134385, rowFin 134386, rowFin 134387, rowFin 134388, rowFin 134389, rowFin 134390, rowFin 134391, rowFin 134392, rowFin 134393, rowFin 134394]

def part005 : List (Fin 149155) := [rowFin 134395, rowFin 134396, rowFin 134397, rowFin 134398, rowFin 134399, rowFin 134400, rowFin 134401, rowFin 134402, rowFin 134403, rowFin 134404]

def part006 : List (Fin 149155) := [rowFin 134405, rowFin 134406, rowFin 134407, rowFin 134408, rowFin 134409, rowFin 134410, rowFin 134411, rowFin 134412, rowFin 134413, rowFin 134414]

def part007 : List (Fin 149155) := [rowFin 134415, rowFin 134416, rowFin 134417, rowFin 134418, rowFin 134419, rowFin 134420, rowFin 134421, rowFin 134422, rowFin 134423, rowFin 134424]

def part008 : List (Fin 149155) := [rowFin 134425, rowFin 134426, rowFin 134427, rowFin 134428, rowFin 134429, rowFin 134430, rowFin 134431, rowFin 134432, rowFin 134433, rowFin 134434]

def part009 : List (Fin 149155) := [rowFin 134435, rowFin 134436, rowFin 134437, rowFin 134438, rowFin 134439, rowFin 134440, rowFin 134441, rowFin 134442, rowFin 134443, rowFin 134444]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134345.done (And.intro Row134346.done (And.intro Row134347.done (And.intro Row134348.done (And.intro Row134349.done (And.intro Row134350.done (And.intro Row134351.done (And.intro Row134352.done (And.intro Row134353.done (Row134354.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134355.done (And.intro Row134356.done (And.intro Row134357.done (And.intro Row134358.done (And.intro Row134359.done (And.intro Row134360.done (And.intro Row134361.done (And.intro Row134362.done (And.intro Row134363.done (Row134364.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134365.done (And.intro Row134366.done (And.intro Row134367.done (And.intro Row134368.done (And.intro Row134369.done (And.intro Row134370.done (And.intro Row134371.done (And.intro Row134372.done (And.intro Row134373.done (Row134374.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134375.done (And.intro Row134376.done (And.intro Row134377.done (And.intro Row134378.done (And.intro Row134379.done (And.intro Row134380.done (And.intro Row134381.done (And.intro Row134382.done (And.intro Row134383.done (Row134384.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134385.done (And.intro Row134386.done (And.intro Row134387.done (And.intro Row134388.done (And.intro Row134389.done (And.intro Row134390.done (And.intro Row134391.done (And.intro Row134392.done (And.intro Row134393.done (Row134394.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134395.done (And.intro Row134396.done (And.intro Row134397.done (And.intro Row134398.done (And.intro Row134399.done (And.intro Row134400.done (And.intro Row134401.done (And.intro Row134402.done (And.intro Row134403.done (Row134404.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134405.done (And.intro Row134406.done (And.intro Row134407.done (And.intro Row134408.done (And.intro Row134409.done (And.intro Row134410.done (And.intro Row134411.done (And.intro Row134412.done (And.intro Row134413.done (Row134414.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134415.done (And.intro Row134416.done (And.intro Row134417.done (And.intro Row134418.done (And.intro Row134419.done (And.intro Row134420.done (And.intro Row134421.done (And.intro Row134422.done (And.intro Row134423.done (Row134424.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134425.done (And.intro Row134426.done (And.intro Row134427.done (And.intro Row134428.done (And.intro Row134429.done (And.intro Row134430.done (And.intro Row134431.done (And.intro Row134432.done (And.intro Row134433.done (Row134434.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134435.done (And.intro Row134436.done (And.intro Row134437.done (And.intro Row134438.done (And.intro Row134439.done (And.intro Row134440.done (And.intro Row134441.done (And.intro Row134442.done (And.intro Row134443.done (Row134444.done)))))))))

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
end Elkies28.ScalarShards.G007
