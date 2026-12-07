import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28R054
import roots.K28R055
import roots.K28R056
import roots.K28R057

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G019
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem054 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C054.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N006.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr h))))))))))))))

private lemma mem055 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C055.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N006.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr h)))))))))))))

private lemma mem056 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C056.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N007.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))))))))))))))

private lemma mem057 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C057.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N007.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))

namespace Row135448
local instance : Fact (Nat.Prime 115471) := ⟨Elkies28.K28R054.datum071.prime⟩
noncomputable def split : SplitData 115471 where
  t0 := Elkies28.K28R054.datum071.translatedRoot
  t1 := Elkies28.K28R054.datum072.translatedRoot
  t2 := Elkies28.K28R054.datum073.translatedRoot
  exponent := Elkies28.K28R054.datum071.exponent
  root0 := Elkies28.K28R054.datum071.root
  root1 := Elkies28.K28R054.datum072.root
  root2 := Elkies28.K28R054.datum073.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135448)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10888, by decide⟩ ⟨10889, by decide⟩ ⟨10890, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135448) = [(10888, 2), (10889, 2), (10890, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum071 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum072 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum073 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R054.datum071 (mem054 Elkies28.K28R054.datum071 hm0) ⟨10888, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R054.datum072 (mem054 Elkies28.K28R054.datum072 hm1) ⟨10889, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R054.datum073 (mem054 Elkies28.K28R054.datum073 hm2) ⟨10890, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135448

namespace Row135449
local instance : Fact (Nat.Prime 115547) := ⟨Elkies28.K28R054.datum076.prime⟩
noncomputable def split : SplitData 115547 where
  t0 := Elkies28.K28R054.datum076.translatedRoot
  t1 := Elkies28.K28R054.datum077.translatedRoot
  t2 := Elkies28.K28R054.datum078.translatedRoot
  exponent := Elkies28.K28R054.datum076.exponent
  root0 := Elkies28.K28R054.datum076.root
  root1 := Elkies28.K28R054.datum077.root
  root2 := Elkies28.K28R054.datum078.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135449)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10893, by decide⟩ ⟨10894, by decide⟩ ⟨10895, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135449) = [(10893, 2), (10894, 2), (10895, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum076 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum077 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum078 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R054.datum076 (mem054 Elkies28.K28R054.datum076 hm0) ⟨10893, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R054.datum077 (mem054 Elkies28.K28R054.datum077 hm1) ⟨10894, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R054.datum078 (mem054 Elkies28.K28R054.datum078 hm2) ⟨10895, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135449

namespace Row135450
local instance : Fact (Nat.Prime 115561) := ⟨Elkies28.K28R054.datum079.prime⟩
noncomputable def split : SplitData 115561 where
  t0 := Elkies28.K28R054.datum079.translatedRoot
  t1 := Elkies28.K28R054.datum080.translatedRoot
  t2 := Elkies28.K28R054.datum081.translatedRoot
  exponent := Elkies28.K28R054.datum079.exponent
  root0 := Elkies28.K28R054.datum079.root
  root1 := Elkies28.K28R054.datum080.root
  root2 := Elkies28.K28R054.datum081.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135450)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10896, by decide⟩ ⟨10897, by decide⟩ ⟨10898, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135450) = [(10896, 2), (10897, 2), (10898, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum079 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum080 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum081 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R054.datum079 (mem054 Elkies28.K28R054.datum079 hm0) ⟨10896, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R054.datum080 (mem054 Elkies28.K28R054.datum080 hm1) ⟨10897, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R054.datum081 (mem054 Elkies28.K28R054.datum081 hm2) ⟨10898, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135450

namespace Row135451
local instance : Fact (Nat.Prime 115589) := ⟨Elkies28.K28R054.datum082.prime⟩
noncomputable def split : SplitData 115589 where
  t0 := Elkies28.K28R054.datum082.translatedRoot
  t1 := Elkies28.K28R054.datum083.translatedRoot
  t2 := Elkies28.K28R054.datum084.translatedRoot
  exponent := Elkies28.K28R054.datum082.exponent
  root0 := Elkies28.K28R054.datum082.root
  root1 := Elkies28.K28R054.datum083.root
  root2 := Elkies28.K28R054.datum084.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135451)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10899, by decide⟩ ⟨10900, by decide⟩ ⟨10901, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135451) = [(10899, 2), (10900, 2), (10901, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum082 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum083 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum084 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R054.datum082 (mem054 Elkies28.K28R054.datum082 hm0) ⟨10899, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R054.datum083 (mem054 Elkies28.K28R054.datum083 hm1) ⟨10900, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R054.datum084 (mem054 Elkies28.K28R054.datum084 hm2) ⟨10901, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135451

namespace Row135452
local instance : Fact (Nat.Prime 115601) := ⟨Elkies28.K28R054.datum086.prime⟩
noncomputable def split : SplitData 115601 where
  t0 := Elkies28.K28R054.datum086.translatedRoot
  t1 := Elkies28.K28R054.datum087.translatedRoot
  t2 := Elkies28.K28R054.datum088.translatedRoot
  exponent := Elkies28.K28R054.datum086.exponent
  root0 := Elkies28.K28R054.datum086.root
  root1 := Elkies28.K28R054.datum087.root
  root2 := Elkies28.K28R054.datum088.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135452)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10903, by decide⟩ ⟨10904, by decide⟩ ⟨10905, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135452) = [(10903, 2), (10904, 2), (10905, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum086 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum087 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum088 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R054.datum086 (mem054 Elkies28.K28R054.datum086 hm0) ⟨10903, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R054.datum087 (mem054 Elkies28.K28R054.datum087 hm1) ⟨10904, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R054.datum088 (mem054 Elkies28.K28R054.datum088 hm2) ⟨10905, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135452

namespace Row135453
local instance : Fact (Nat.Prime 115613) := ⟨Elkies28.K28R054.datum090.prime⟩
noncomputable def split : SplitData 115613 where
  t0 := Elkies28.K28R054.datum090.translatedRoot
  t1 := Elkies28.K28R054.datum091.translatedRoot
  t2 := Elkies28.K28R054.datum092.translatedRoot
  exponent := Elkies28.K28R054.datum090.exponent
  root0 := Elkies28.K28R054.datum090.root
  root1 := Elkies28.K28R054.datum091.root
  root2 := Elkies28.K28R054.datum092.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135453)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10907, by decide⟩ ⟨10908, by decide⟩ ⟨10909, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135453) = [(10907, 2), (10908, 2), (10909, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum090 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum091 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum092 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R054.datum090 (mem054 Elkies28.K28R054.datum090 hm0) ⟨10907, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R054.datum091 (mem054 Elkies28.K28R054.datum091 hm1) ⟨10908, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R054.datum092 (mem054 Elkies28.K28R054.datum092 hm2) ⟨10909, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135453

namespace Row135454
local instance : Fact (Nat.Prime 115733) := ⟨Elkies28.K28R054.datum097.prime⟩
noncomputable def split : SplitData 115733 where
  t0 := Elkies28.K28R054.datum097.translatedRoot
  t1 := Elkies28.K28R054.datum098.translatedRoot
  t2 := Elkies28.K28R054.datum099.translatedRoot
  exponent := Elkies28.K28R054.datum097.exponent
  root0 := Elkies28.K28R054.datum097.root
  root1 := Elkies28.K28R054.datum098.root
  root2 := Elkies28.K28R054.datum099.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135454)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10914, by decide⟩ ⟨10915, by decide⟩ ⟨10916, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135454) = [(10914, 2), (10915, 2), (10916, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum097 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum098 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum099 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R054.datum097 (mem054 Elkies28.K28R054.datum097 hm0) ⟨10914, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R054.datum098 (mem054 Elkies28.K28R054.datum098 hm1) ⟨10915, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R054.datum099 (mem054 Elkies28.K28R054.datum099 hm2) ⟨10916, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135454

namespace Row135455
local instance : Fact (Nat.Prime 115751) := ⟨Elkies28.K28R054.datum100.prime⟩
noncomputable def split : SplitData 115751 where
  t0 := Elkies28.K28R054.datum100.translatedRoot
  t1 := Elkies28.K28R054.datum101.translatedRoot
  t2 := Elkies28.K28R054.datum102.translatedRoot
  exponent := Elkies28.K28R054.datum100.exponent
  root0 := Elkies28.K28R054.datum100.root
  root1 := Elkies28.K28R054.datum101.root
  root2 := Elkies28.K28R054.datum102.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135455)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10917, by decide⟩ ⟨10918, by decide⟩ ⟨10919, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135455) = [(10917, 2), (10918, 2), (10919, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum100 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum101 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum102 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R054.datum100 (mem054 Elkies28.K28R054.datum100 hm0) ⟨10917, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R054.datum101 (mem054 Elkies28.K28R054.datum101 hm1) ⟨10918, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R054.datum102 (mem054 Elkies28.K28R054.datum102 hm2) ⟨10919, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135455

namespace Row135456
local instance : Fact (Nat.Prime 115807) := ⟨Elkies28.K28R054.datum109.prime⟩
noncomputable def split : SplitData 115807 where
  t0 := Elkies28.K28R054.datum109.translatedRoot
  t1 := Elkies28.K28R054.datum110.translatedRoot
  t2 := Elkies28.K28R054.datum111.translatedRoot
  exponent := Elkies28.K28R054.datum109.exponent
  root0 := Elkies28.K28R054.datum109.root
  root1 := Elkies28.K28R054.datum110.root
  root2 := Elkies28.K28R054.datum111.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135456)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10926, by decide⟩ ⟨10927, by decide⟩ ⟨10928, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135456) = [(10926, 2), (10927, 2), (10928, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum109 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum110 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum111 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R054.datum109 (mem054 Elkies28.K28R054.datum109 hm0) ⟨10926, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R054.datum110 (mem054 Elkies28.K28R054.datum110 hm1) ⟨10927, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R054.datum111 (mem054 Elkies28.K28R054.datum111 hm2) ⟨10928, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135456

namespace Row135457
local instance : Fact (Nat.Prime 115879) := ⟨Elkies28.K28R054.datum120.prime⟩
noncomputable def split : SplitData 115879 where
  t0 := Elkies28.K28R054.datum120.translatedRoot
  t1 := Elkies28.K28R054.datum121.translatedRoot
  t2 := Elkies28.K28R054.datum122.translatedRoot
  exponent := Elkies28.K28R054.datum120.exponent
  root0 := Elkies28.K28R054.datum120.root
  root1 := Elkies28.K28R054.datum121.root
  root2 := Elkies28.K28R054.datum122.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135457)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10937, by decide⟩ ⟨10938, by decide⟩ ⟨10939, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135457) = [(10937, 2), (10938, 2), (10939, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum120 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum121 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum122 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R054.datum120 (mem054 Elkies28.K28R054.datum120 hm0) ⟨10937, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R054.datum121 (mem054 Elkies28.K28R054.datum121 hm1) ⟨10938, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R054.datum122 (mem054 Elkies28.K28R054.datum122 hm2) ⟨10939, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135457

namespace Row135458
local instance : Fact (Nat.Prime 115981) := ⟨Elkies28.K28R054.datum127.prime⟩
noncomputable def split : SplitData 115981 where
  t0 := Elkies28.K28R054.datum127.translatedRoot
  t1 := Elkies28.K28R054.datum128.translatedRoot
  t2 := Elkies28.K28R054.datum129.translatedRoot
  exponent := Elkies28.K28R054.datum127.exponent
  root0 := Elkies28.K28R054.datum127.root
  root1 := Elkies28.K28R054.datum128.root
  root2 := Elkies28.K28R054.datum129.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135458)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10944, by decide⟩ ⟨10945, by decide⟩ ⟨10946, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135458) = [(10944, 2), (10945, 2), (10946, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum127 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum128 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum129 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R054.datum127 (mem054 Elkies28.K28R054.datum127 hm0) ⟨10944, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R054.datum128 (mem054 Elkies28.K28R054.datum128 hm1) ⟨10945, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R054.datum129 (mem054 Elkies28.K28R054.datum129 hm2) ⟨10946, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135458

namespace Row135459
local instance : Fact (Nat.Prime 115987) := ⟨Elkies28.K28R054.datum130.prime⟩
noncomputable def split : SplitData 115987 where
  t0 := Elkies28.K28R054.datum130.translatedRoot
  t1 := Elkies28.K28R054.datum131.translatedRoot
  t2 := Elkies28.K28R054.datum132.translatedRoot
  exponent := Elkies28.K28R054.datum130.exponent
  root0 := Elkies28.K28R054.datum130.root
  root1 := Elkies28.K28R054.datum131.root
  root2 := Elkies28.K28R054.datum132.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135459)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10947, by decide⟩ ⟨10948, by decide⟩ ⟨10949, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135459) = [(10947, 2), (10948, 2), (10949, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum130 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum131 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum132 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R054.datum130 (mem054 Elkies28.K28R054.datum130 hm0) ⟨10947, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R054.datum131 (mem054 Elkies28.K28R054.datum131 hm1) ⟨10948, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R054.datum132 (mem054 Elkies28.K28R054.datum132 hm2) ⟨10949, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135459

namespace Row135460
local instance : Fact (Nat.Prime 116009) := ⟨Elkies28.K28R054.datum133.prime⟩
noncomputable def split : SplitData 116009 where
  t0 := Elkies28.K28R054.datum133.translatedRoot
  t1 := Elkies28.K28R054.datum134.translatedRoot
  t2 := Elkies28.K28R054.datum135.translatedRoot
  exponent := Elkies28.K28R054.datum133.exponent
  root0 := Elkies28.K28R054.datum133.root
  root1 := Elkies28.K28R054.datum134.root
  root2 := Elkies28.K28R054.datum135.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135460)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10950, by decide⟩ ⟨10951, by decide⟩ ⟨10952, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135460) = [(10950, 2), (10951, 2), (10952, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum133 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum134 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum135 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R054.datum133 (mem054 Elkies28.K28R054.datum133 hm0) ⟨10950, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R054.datum134 (mem054 Elkies28.K28R054.datum134 hm1) ⟨10951, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R054.datum135 (mem054 Elkies28.K28R054.datum135 hm2) ⟨10952, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135460

namespace Row135461
local instance : Fact (Nat.Prime 116041) := ⟨Elkies28.K28R054.datum136.prime⟩
noncomputable def split : SplitData 116041 where
  t0 := Elkies28.K28R054.datum136.translatedRoot
  t1 := Elkies28.K28R054.datum137.translatedRoot
  t2 := Elkies28.K28R054.datum138.translatedRoot
  exponent := Elkies28.K28R054.datum136.exponent
  root0 := Elkies28.K28R054.datum136.root
  root1 := Elkies28.K28R054.datum137.root
  root2 := Elkies28.K28R054.datum138.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135461)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10953, by decide⟩ ⟨10954, by decide⟩ ⟨10955, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135461) = [(10953, 2), (10954, 2), (10955, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum136 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum137 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum138 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R054.datum136 (mem054 Elkies28.K28R054.datum136 hm0) ⟨10953, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R054.datum137 (mem054 Elkies28.K28R054.datum137 hm1) ⟨10954, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R054.datum138 (mem054 Elkies28.K28R054.datum138 hm2) ⟨10955, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135461

namespace Row135462
local instance : Fact (Nat.Prime 116177) := ⟨Elkies28.K28R054.datum146.prime⟩
noncomputable def split : SplitData 116177 where
  t0 := Elkies28.K28R054.datum146.translatedRoot
  t1 := Elkies28.K28R054.datum147.translatedRoot
  t2 := Elkies28.K28R054.datum148.translatedRoot
  exponent := Elkies28.K28R054.datum146.exponent
  root0 := Elkies28.K28R054.datum146.root
  root1 := Elkies28.K28R054.datum147.root
  root2 := Elkies28.K28R054.datum148.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135462)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10963, by decide⟩ ⟨10964, by decide⟩ ⟨10965, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135462) = [(10963, 2), (10964, 2), (10965, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum146 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum147 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum148 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R054.datum146 (mem054 Elkies28.K28R054.datum146 hm0) ⟨10963, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R054.datum147 (mem054 Elkies28.K28R054.datum147 hm1) ⟨10964, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R054.datum148 (mem054 Elkies28.K28R054.datum148 hm2) ⟨10965, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135462

namespace Row135463
local instance : Fact (Nat.Prime 116257) := ⟨Elkies28.K28R054.datum152.prime⟩
noncomputable def split : SplitData 116257 where
  t0 := Elkies28.K28R054.datum152.translatedRoot
  t1 := Elkies28.K28R054.datum153.translatedRoot
  t2 := Elkies28.K28R054.datum154.translatedRoot
  exponent := Elkies28.K28R054.datum152.exponent
  root0 := Elkies28.K28R054.datum152.root
  root1 := Elkies28.K28R054.datum153.root
  root2 := Elkies28.K28R054.datum154.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135463)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10969, by decide⟩ ⟨10970, by decide⟩ ⟨10971, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135463) = [(10969, 2), (10970, 2), (10971, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum152 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum153 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum154 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R054.datum152 (mem054 Elkies28.K28R054.datum152 hm0) ⟨10969, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R054.datum153 (mem054 Elkies28.K28R054.datum153 hm1) ⟨10970, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R054.datum154 (mem054 Elkies28.K28R054.datum154 hm2) ⟨10971, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135463

namespace Row135464
local instance : Fact (Nat.Prime 116279) := ⟨Elkies28.K28R054.datum155.prime⟩
noncomputable def split : SplitData 116279 where
  t0 := Elkies28.K28R054.datum155.translatedRoot
  t1 := Elkies28.K28R054.datum156.translatedRoot
  t2 := Elkies28.K28R054.datum157.translatedRoot
  exponent := Elkies28.K28R054.datum155.exponent
  root0 := Elkies28.K28R054.datum155.root
  root1 := Elkies28.K28R054.datum156.root
  root2 := Elkies28.K28R054.datum157.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135464)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10972, by decide⟩ ⟨10973, by decide⟩ ⟨10974, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135464) = [(10972, 2), (10973, 2), (10974, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum155 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum156 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum157 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R054.datum155 (mem054 Elkies28.K28R054.datum155 hm0) ⟨10972, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R054.datum156 (mem054 Elkies28.K28R054.datum156 hm1) ⟨10973, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R054.datum157 (mem054 Elkies28.K28R054.datum157 hm2) ⟨10974, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135464

namespace Row135465
local instance : Fact (Nat.Prime 116351) := ⟨Elkies28.K28R054.datum159.prime⟩
noncomputable def split : SplitData 116351 where
  t0 := Elkies28.K28R054.datum159.translatedRoot
  t1 := Elkies28.K28R054.datum160.translatedRoot
  t2 := Elkies28.K28R054.datum161.translatedRoot
  exponent := Elkies28.K28R054.datum159.exponent
  root0 := Elkies28.K28R054.datum159.root
  root1 := Elkies28.K28R054.datum160.root
  root2 := Elkies28.K28R054.datum161.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135465)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10976, by decide⟩ ⟨10977, by decide⟩ ⟨10978, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135465) = [(10976, 2), (10977, 2), (10978, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum159 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum160 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum161 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R054.datum159 (mem054 Elkies28.K28R054.datum159 hm0) ⟨10976, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R054.datum160 (mem054 Elkies28.K28R054.datum160 hm1) ⟨10977, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R054.datum161 (mem054 Elkies28.K28R054.datum161 hm2) ⟨10978, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135465

namespace Row135466
local instance : Fact (Nat.Prime 116579) := ⟨Elkies28.K28R054.datum175.prime⟩
noncomputable def split : SplitData 116579 where
  t0 := Elkies28.K28R054.datum175.translatedRoot
  t1 := Elkies28.K28R054.datum176.translatedRoot
  t2 := Elkies28.K28R054.datum177.translatedRoot
  exponent := Elkies28.K28R054.datum175.exponent
  root0 := Elkies28.K28R054.datum175.root
  root1 := Elkies28.K28R054.datum176.root
  root2 := Elkies28.K28R054.datum177.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135466)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10992, by decide⟩ ⟨10993, by decide⟩ ⟨10994, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135466) = [(10992, 2), (10993, 2), (10994, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum175 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum176 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum177 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R054.datum175 (mem054 Elkies28.K28R054.datum175 hm0) ⟨10992, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R054.datum176 (mem054 Elkies28.K28R054.datum176 hm1) ⟨10993, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R054.datum177 (mem054 Elkies28.K28R054.datum177 hm2) ⟨10994, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135466

namespace Row135467
local instance : Fact (Nat.Prime 116593) := ⟨Elkies28.K28R054.datum178.prime⟩
noncomputable def split : SplitData 116593 where
  t0 := Elkies28.K28R054.datum178.translatedRoot
  t1 := Elkies28.K28R054.datum179.translatedRoot
  t2 := Elkies28.K28R054.datum180.translatedRoot
  exponent := Elkies28.K28R054.datum178.exponent
  root0 := Elkies28.K28R054.datum178.root
  root1 := Elkies28.K28R054.datum179.root
  root2 := Elkies28.K28R054.datum180.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135467)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10995, by decide⟩ ⟨10996, by decide⟩ ⟨10997, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135467) = [(10995, 2), (10996, 2), (10997, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum178 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum179 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum180 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R054.datum178 (mem054 Elkies28.K28R054.datum178 hm0) ⟨10995, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R054.datum179 (mem054 Elkies28.K28R054.datum179 hm1) ⟨10996, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R054.datum180 (mem054 Elkies28.K28R054.datum180 hm2) ⟨10997, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135467

namespace Row135468
local instance : Fact (Nat.Prime 116663) := ⟨Elkies28.K28R054.datum182.prime⟩
noncomputable def split : SplitData 116663 where
  t0 := Elkies28.K28R054.datum182.translatedRoot
  t1 := Elkies28.K28R054.datum183.translatedRoot
  t2 := Elkies28.K28R054.datum184.translatedRoot
  exponent := Elkies28.K28R054.datum182.exponent
  root0 := Elkies28.K28R054.datum182.root
  root1 := Elkies28.K28R054.datum183.root
  root2 := Elkies28.K28R054.datum184.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135468)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10999, by decide⟩ ⟨11000, by decide⟩ ⟨11001, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135468) = [(10999, 2), (11000, 2), (11001, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum182 ∈ Elkies28.K28C054.rawData := by simp [Elkies28.K28C054.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum183 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum184 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R054.datum182 (mem054 Elkies28.K28R054.datum182 hm0) ⟨10999, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R054.datum183 (mem055 Elkies28.K28R054.datum183 hm1) ⟨11000, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R054.datum184 (mem055 Elkies28.K28R054.datum184 hm2) ⟨11001, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135468

namespace Row135469
local instance : Fact (Nat.Prime 116731) := ⟨Elkies28.K28R054.datum186.prime⟩
noncomputable def split : SplitData 116731 where
  t0 := Elkies28.K28R054.datum186.translatedRoot
  t1 := Elkies28.K28R054.datum187.translatedRoot
  t2 := Elkies28.K28R054.datum188.translatedRoot
  exponent := Elkies28.K28R054.datum186.exponent
  root0 := Elkies28.K28R054.datum186.root
  root1 := Elkies28.K28R054.datum187.root
  root2 := Elkies28.K28R054.datum188.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135469)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11003, by decide⟩ ⟨11004, by decide⟩ ⟨11005, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135469) = [(11003, 2), (11004, 2), (11005, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum186 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum187 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum188 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R054.datum186 (mem055 Elkies28.K28R054.datum186 hm0) ⟨11003, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R054.datum187 (mem055 Elkies28.K28R054.datum187 hm1) ⟨11004, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R054.datum188 (mem055 Elkies28.K28R054.datum188 hm2) ⟨11005, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135469

namespace Row135470
local instance : Fact (Nat.Prime 116791) := ⟨Elkies28.K28R054.datum190.prime⟩
noncomputable def split : SplitData 116791 where
  t0 := Elkies28.K28R054.datum190.translatedRoot
  t1 := Elkies28.K28R054.datum191.translatedRoot
  t2 := Elkies28.K28R054.datum192.translatedRoot
  exponent := Elkies28.K28R054.datum190.exponent
  root0 := Elkies28.K28R054.datum190.root
  root1 := Elkies28.K28R054.datum191.root
  root2 := Elkies28.K28R054.datum192.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135470)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11007, by decide⟩ ⟨11008, by decide⟩ ⟨11009, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135470) = [(11007, 2), (11008, 2), (11009, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum190 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum191 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum192 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R054.datum190 (mem055 Elkies28.K28R054.datum190 hm0) ⟨11007, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R054.datum191 (mem055 Elkies28.K28R054.datum191 hm1) ⟨11008, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R054.datum192 (mem055 Elkies28.K28R054.datum192 hm2) ⟨11009, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135470

namespace Row135471
local instance : Fact (Nat.Prime 116881) := ⟨Elkies28.K28R054.datum198.prime⟩
noncomputable def split : SplitData 116881 where
  t0 := Elkies28.K28R054.datum198.translatedRoot
  t1 := Elkies28.K28R054.datum199.translatedRoot
  t2 := Elkies28.K28R055.datum000.translatedRoot
  exponent := Elkies28.K28R054.datum198.exponent
  root0 := Elkies28.K28R054.datum198.root
  root1 := Elkies28.K28R054.datum199.root
  root2 := Elkies28.K28R055.datum000.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135471)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11015, by decide⟩ ⟨11016, by decide⟩ ⟨11017, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135471) = [(11015, 2), (11016, 2), (11017, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum198 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum199 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum000 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R054.datum198 (mem055 Elkies28.K28R054.datum198 hm0) ⟨11015, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R054.datum199 (mem055 Elkies28.K28R054.datum199 hm1) ⟨11016, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R055.datum000 (mem055 Elkies28.K28R055.datum000 hm2) ⟨11017, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135471

namespace Row135472
local instance : Fact (Nat.Prime 116903) := ⟨Elkies28.K28R055.datum001.prime⟩
noncomputable def split : SplitData 116903 where
  t0 := Elkies28.K28R055.datum001.translatedRoot
  t1 := Elkies28.K28R055.datum002.translatedRoot
  t2 := Elkies28.K28R055.datum003.translatedRoot
  exponent := Elkies28.K28R055.datum001.exponent
  root0 := Elkies28.K28R055.datum001.root
  root1 := Elkies28.K28R055.datum002.root
  root2 := Elkies28.K28R055.datum003.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135472)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11018, by decide⟩ ⟨11019, by decide⟩ ⟨11020, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135472) = [(11018, 2), (11019, 2), (11020, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum001 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum002 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum003 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R055.datum001 (mem055 Elkies28.K28R055.datum001 hm0) ⟨11018, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R055.datum002 (mem055 Elkies28.K28R055.datum002 hm1) ⟨11019, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R055.datum003 (mem055 Elkies28.K28R055.datum003 hm2) ⟨11020, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135472

namespace Row135473
local instance : Fact (Nat.Prime 116923) := ⟨Elkies28.K28R055.datum005.prime⟩
noncomputable def split : SplitData 116923 where
  t0 := Elkies28.K28R055.datum005.translatedRoot
  t1 := Elkies28.K28R055.datum006.translatedRoot
  t2 := Elkies28.K28R055.datum007.translatedRoot
  exponent := Elkies28.K28R055.datum005.exponent
  root0 := Elkies28.K28R055.datum005.root
  root1 := Elkies28.K28R055.datum006.root
  root2 := Elkies28.K28R055.datum007.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135473)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11022, by decide⟩ ⟨11023, by decide⟩ ⟨11024, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135473) = [(11022, 2), (11023, 2), (11024, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum005 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum006 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum007 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R055.datum005 (mem055 Elkies28.K28R055.datum005 hm0) ⟨11022, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R055.datum006 (mem055 Elkies28.K28R055.datum006 hm1) ⟨11023, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R055.datum007 (mem055 Elkies28.K28R055.datum007 hm2) ⟨11024, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135473

namespace Row135474
local instance : Fact (Nat.Prime 116933) := ⟨Elkies28.K28R055.datum010.prime⟩
noncomputable def split : SplitData 116933 where
  t0 := Elkies28.K28R055.datum010.translatedRoot
  t1 := Elkies28.K28R055.datum011.translatedRoot
  t2 := Elkies28.K28R055.datum012.translatedRoot
  exponent := Elkies28.K28R055.datum010.exponent
  root0 := Elkies28.K28R055.datum010.root
  root1 := Elkies28.K28R055.datum011.root
  root2 := Elkies28.K28R055.datum012.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135474)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11027, by decide⟩ ⟨11028, by decide⟩ ⟨11029, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135474) = [(11027, 2), (11028, 2), (11029, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum010 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum011 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum012 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R055.datum010 (mem055 Elkies28.K28R055.datum010 hm0) ⟨11027, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R055.datum011 (mem055 Elkies28.K28R055.datum011 hm1) ⟨11028, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R055.datum012 (mem055 Elkies28.K28R055.datum012 hm2) ⟨11029, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135474

namespace Row135475
local instance : Fact (Nat.Prime 117023) := ⟨Elkies28.K28R055.datum020.prime⟩
noncomputable def split : SplitData 117023 where
  t0 := Elkies28.K28R055.datum020.translatedRoot
  t1 := Elkies28.K28R055.datum021.translatedRoot
  t2 := Elkies28.K28R055.datum022.translatedRoot
  exponent := Elkies28.K28R055.datum020.exponent
  root0 := Elkies28.K28R055.datum020.root
  root1 := Elkies28.K28R055.datum021.root
  root2 := Elkies28.K28R055.datum022.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135475)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11037, by decide⟩ ⟨11038, by decide⟩ ⟨11039, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135475) = [(11037, 2), (11038, 2), (11039, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum020 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum021 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum022 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R055.datum020 (mem055 Elkies28.K28R055.datum020 hm0) ⟨11037, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R055.datum021 (mem055 Elkies28.K28R055.datum021 hm1) ⟨11038, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R055.datum022 (mem055 Elkies28.K28R055.datum022 hm2) ⟨11039, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135475

namespace Row135476
local instance : Fact (Nat.Prime 117101) := ⟨Elkies28.K28R055.datum026.prime⟩
noncomputable def split : SplitData 117101 where
  t0 := Elkies28.K28R055.datum026.translatedRoot
  t1 := Elkies28.K28R055.datum027.translatedRoot
  t2 := Elkies28.K28R055.datum028.translatedRoot
  exponent := Elkies28.K28R055.datum026.exponent
  root0 := Elkies28.K28R055.datum026.root
  root1 := Elkies28.K28R055.datum027.root
  root2 := Elkies28.K28R055.datum028.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135476)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11043, by decide⟩ ⟨11044, by decide⟩ ⟨11045, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135476) = [(11043, 2), (11044, 2), (11045, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum026 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum027 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum028 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R055.datum026 (mem055 Elkies28.K28R055.datum026 hm0) ⟨11043, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R055.datum027 (mem055 Elkies28.K28R055.datum027 hm1) ⟨11044, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R055.datum028 (mem055 Elkies28.K28R055.datum028 hm2) ⟨11045, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135476

namespace Row135477
local instance : Fact (Nat.Prime 117209) := ⟨Elkies28.K28R055.datum035.prime⟩
noncomputable def split : SplitData 117209 where
  t0 := Elkies28.K28R055.datum035.translatedRoot
  t1 := Elkies28.K28R055.datum036.translatedRoot
  t2 := Elkies28.K28R055.datum037.translatedRoot
  exponent := Elkies28.K28R055.datum035.exponent
  root0 := Elkies28.K28R055.datum035.root
  root1 := Elkies28.K28R055.datum036.root
  root2 := Elkies28.K28R055.datum037.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135477)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11052, by decide⟩ ⟨11053, by decide⟩ ⟨11054, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135477) = [(11052, 2), (11053, 2), (11054, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum035 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum036 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum037 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R055.datum035 (mem055 Elkies28.K28R055.datum035 hm0) ⟨11052, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R055.datum036 (mem055 Elkies28.K28R055.datum036 hm1) ⟨11053, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R055.datum037 (mem055 Elkies28.K28R055.datum037 hm2) ⟨11054, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135477

namespace Row135478
local instance : Fact (Nat.Prime 117241) := ⟨Elkies28.K28R055.datum040.prime⟩
noncomputable def split : SplitData 117241 where
  t0 := Elkies28.K28R055.datum040.translatedRoot
  t1 := Elkies28.K28R055.datum041.translatedRoot
  t2 := Elkies28.K28R055.datum042.translatedRoot
  exponent := Elkies28.K28R055.datum040.exponent
  root0 := Elkies28.K28R055.datum040.root
  root1 := Elkies28.K28R055.datum041.root
  root2 := Elkies28.K28R055.datum042.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135478)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11057, by decide⟩ ⟨11058, by decide⟩ ⟨11059, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135478) = [(11057, 2), (11058, 2), (11059, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum040 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum041 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum042 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R055.datum040 (mem055 Elkies28.K28R055.datum040 hm0) ⟨11057, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R055.datum041 (mem055 Elkies28.K28R055.datum041 hm1) ⟨11058, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R055.datum042 (mem055 Elkies28.K28R055.datum042 hm2) ⟨11059, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135478

namespace Row135479
local instance : Fact (Nat.Prime 117251) := ⟨Elkies28.K28R055.datum043.prime⟩
noncomputable def split : SplitData 117251 where
  t0 := Elkies28.K28R055.datum043.translatedRoot
  t1 := Elkies28.K28R055.datum044.translatedRoot
  t2 := Elkies28.K28R055.datum045.translatedRoot
  exponent := Elkies28.K28R055.datum043.exponent
  root0 := Elkies28.K28R055.datum043.root
  root1 := Elkies28.K28R055.datum044.root
  root2 := Elkies28.K28R055.datum045.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135479)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11060, by decide⟩ ⟨11061, by decide⟩ ⟨11062, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135479) = [(11060, 2), (11061, 2), (11062, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum043 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum044 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum045 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R055.datum043 (mem055 Elkies28.K28R055.datum043 hm0) ⟨11060, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R055.datum044 (mem055 Elkies28.K28R055.datum044 hm1) ⟨11061, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R055.datum045 (mem055 Elkies28.K28R055.datum045 hm2) ⟨11062, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135479

namespace Row135480
local instance : Fact (Nat.Prime 117353) := ⟨Elkies28.K28R055.datum051.prime⟩
noncomputable def split : SplitData 117353 where
  t0 := Elkies28.K28R055.datum051.translatedRoot
  t1 := Elkies28.K28R055.datum052.translatedRoot
  t2 := Elkies28.K28R055.datum053.translatedRoot
  exponent := Elkies28.K28R055.datum051.exponent
  root0 := Elkies28.K28R055.datum051.root
  root1 := Elkies28.K28R055.datum052.root
  root2 := Elkies28.K28R055.datum053.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135480)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11068, by decide⟩ ⟨11069, by decide⟩ ⟨11070, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135480) = [(11068, 2), (11069, 2), (11070, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum051 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum052 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum053 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R055.datum051 (mem055 Elkies28.K28R055.datum051 hm0) ⟨11068, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R055.datum052 (mem055 Elkies28.K28R055.datum052 hm1) ⟨11069, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R055.datum053 (mem055 Elkies28.K28R055.datum053 hm2) ⟨11070, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135480

namespace Row135481
local instance : Fact (Nat.Prime 117431) := ⟨Elkies28.K28R055.datum059.prime⟩
noncomputable def split : SplitData 117431 where
  t0 := Elkies28.K28R055.datum059.translatedRoot
  t1 := Elkies28.K28R055.datum060.translatedRoot
  t2 := Elkies28.K28R055.datum061.translatedRoot
  exponent := Elkies28.K28R055.datum059.exponent
  root0 := Elkies28.K28R055.datum059.root
  root1 := Elkies28.K28R055.datum060.root
  root2 := Elkies28.K28R055.datum061.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135481)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11076, by decide⟩ ⟨11077, by decide⟩ ⟨11078, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135481) = [(11076, 2), (11077, 2), (11078, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum059 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum060 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum061 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R055.datum059 (mem055 Elkies28.K28R055.datum059 hm0) ⟨11076, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R055.datum060 (mem055 Elkies28.K28R055.datum060 hm1) ⟨11077, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R055.datum061 (mem055 Elkies28.K28R055.datum061 hm2) ⟨11078, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135481

namespace Row135482
local instance : Fact (Nat.Prime 117437) := ⟨Elkies28.K28R055.datum062.prime⟩
noncomputable def split : SplitData 117437 where
  t0 := Elkies28.K28R055.datum062.translatedRoot
  t1 := Elkies28.K28R055.datum063.translatedRoot
  t2 := Elkies28.K28R055.datum064.translatedRoot
  exponent := Elkies28.K28R055.datum062.exponent
  root0 := Elkies28.K28R055.datum062.root
  root1 := Elkies28.K28R055.datum063.root
  root2 := Elkies28.K28R055.datum064.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135482)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11079, by decide⟩ ⟨11080, by decide⟩ ⟨11081, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135482) = [(11079, 2), (11080, 2), (11081, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum062 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum063 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum064 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R055.datum062 (mem055 Elkies28.K28R055.datum062 hm0) ⟨11079, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R055.datum063 (mem055 Elkies28.K28R055.datum063 hm1) ⟨11080, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R055.datum064 (mem055 Elkies28.K28R055.datum064 hm2) ⟨11081, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135482

namespace Row135483
local instance : Fact (Nat.Prime 117497) := ⟨Elkies28.K28R055.datum066.prime⟩
noncomputable def split : SplitData 117497 where
  t0 := Elkies28.K28R055.datum066.translatedRoot
  t1 := Elkies28.K28R055.datum067.translatedRoot
  t2 := Elkies28.K28R055.datum068.translatedRoot
  exponent := Elkies28.K28R055.datum066.exponent
  root0 := Elkies28.K28R055.datum066.root
  root1 := Elkies28.K28R055.datum067.root
  root2 := Elkies28.K28R055.datum068.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135483)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11083, by decide⟩ ⟨11084, by decide⟩ ⟨11085, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135483) = [(11083, 2), (11084, 2), (11085, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum066 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum067 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum068 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R055.datum066 (mem055 Elkies28.K28R055.datum066 hm0) ⟨11083, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R055.datum067 (mem055 Elkies28.K28R055.datum067 hm1) ⟨11084, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R055.datum068 (mem055 Elkies28.K28R055.datum068 hm2) ⟨11085, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135483

namespace Row135484
local instance : Fact (Nat.Prime 117503) := ⟨Elkies28.K28R055.datum069.prime⟩
noncomputable def split : SplitData 117503 where
  t0 := Elkies28.K28R055.datum069.translatedRoot
  t1 := Elkies28.K28R055.datum070.translatedRoot
  t2 := Elkies28.K28R055.datum071.translatedRoot
  exponent := Elkies28.K28R055.datum069.exponent
  root0 := Elkies28.K28R055.datum069.root
  root1 := Elkies28.K28R055.datum070.root
  root2 := Elkies28.K28R055.datum071.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135484)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11086, by decide⟩ ⟨11087, by decide⟩ ⟨11088, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135484) = [(11086, 2), (11087, 2), (11088, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum069 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum070 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum071 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R055.datum069 (mem055 Elkies28.K28R055.datum069 hm0) ⟨11086, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R055.datum070 (mem055 Elkies28.K28R055.datum070 hm1) ⟨11087, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R055.datum071 (mem055 Elkies28.K28R055.datum071 hm2) ⟨11088, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135484

namespace Row135485
local instance : Fact (Nat.Prime 117517) := ⟨Elkies28.K28R055.datum073.prime⟩
noncomputable def split : SplitData 117517 where
  t0 := Elkies28.K28R055.datum073.translatedRoot
  t1 := Elkies28.K28R055.datum074.translatedRoot
  t2 := Elkies28.K28R055.datum075.translatedRoot
  exponent := Elkies28.K28R055.datum073.exponent
  root0 := Elkies28.K28R055.datum073.root
  root1 := Elkies28.K28R055.datum074.root
  root2 := Elkies28.K28R055.datum075.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135485)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11090, by decide⟩ ⟨11091, by decide⟩ ⟨11092, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135485) = [(11090, 2), (11091, 2), (11092, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum073 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum074 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum075 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R055.datum073 (mem055 Elkies28.K28R055.datum073 hm0) ⟨11090, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R055.datum074 (mem055 Elkies28.K28R055.datum074 hm1) ⟨11091, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R055.datum075 (mem055 Elkies28.K28R055.datum075 hm2) ⟨11092, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135485

namespace Row135486
local instance : Fact (Nat.Prime 117659) := ⟨Elkies28.K28R055.datum083.prime⟩
noncomputable def split : SplitData 117659 where
  t0 := Elkies28.K28R055.datum083.translatedRoot
  t1 := Elkies28.K28R055.datum084.translatedRoot
  t2 := Elkies28.K28R055.datum085.translatedRoot
  exponent := Elkies28.K28R055.datum083.exponent
  root0 := Elkies28.K28R055.datum083.root
  root1 := Elkies28.K28R055.datum084.root
  root2 := Elkies28.K28R055.datum085.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135486)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11100, by decide⟩ ⟨11101, by decide⟩ ⟨11102, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135486) = [(11100, 2), (11101, 2), (11102, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum083 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum084 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum085 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R055.datum083 (mem055 Elkies28.K28R055.datum083 hm0) ⟨11100, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R055.datum084 (mem055 Elkies28.K28R055.datum084 hm1) ⟨11101, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R055.datum085 (mem055 Elkies28.K28R055.datum085 hm2) ⟨11102, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135486

namespace Row135487
local instance : Fact (Nat.Prime 117701) := ⟨Elkies28.K28R055.datum089.prime⟩
noncomputable def split : SplitData 117701 where
  t0 := Elkies28.K28R055.datum089.translatedRoot
  t1 := Elkies28.K28R055.datum090.translatedRoot
  t2 := Elkies28.K28R055.datum091.translatedRoot
  exponent := Elkies28.K28R055.datum089.exponent
  root0 := Elkies28.K28R055.datum089.root
  root1 := Elkies28.K28R055.datum090.root
  root2 := Elkies28.K28R055.datum091.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135487)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11106, by decide⟩ ⟨11107, by decide⟩ ⟨11108, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135487) = [(11106, 2), (11107, 2), (11108, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum089 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum090 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum091 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R055.datum089 (mem055 Elkies28.K28R055.datum089 hm0) ⟨11106, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R055.datum090 (mem055 Elkies28.K28R055.datum090 hm1) ⟨11107, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R055.datum091 (mem055 Elkies28.K28R055.datum091 hm2) ⟨11108, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135487

namespace Row135488
local instance : Fact (Nat.Prime 117703) := ⟨Elkies28.K28R055.datum092.prime⟩
noncomputable def split : SplitData 117703 where
  t0 := Elkies28.K28R055.datum092.translatedRoot
  t1 := Elkies28.K28R055.datum093.translatedRoot
  t2 := Elkies28.K28R055.datum094.translatedRoot
  exponent := Elkies28.K28R055.datum092.exponent
  root0 := Elkies28.K28R055.datum092.root
  root1 := Elkies28.K28R055.datum093.root
  root2 := Elkies28.K28R055.datum094.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135488)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11109, by decide⟩ ⟨11110, by decide⟩ ⟨11111, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135488) = [(11109, 2), (11110, 2), (11111, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum092 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum093 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum094 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R055.datum092 (mem055 Elkies28.K28R055.datum092 hm0) ⟨11109, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R055.datum093 (mem055 Elkies28.K28R055.datum093 hm1) ⟨11110, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R055.datum094 (mem055 Elkies28.K28R055.datum094 hm2) ⟨11111, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135488

namespace Row135489
local instance : Fact (Nat.Prime 117709) := ⟨Elkies28.K28R055.datum095.prime⟩
noncomputable def split : SplitData 117709 where
  t0 := Elkies28.K28R055.datum095.translatedRoot
  t1 := Elkies28.K28R055.datum096.translatedRoot
  t2 := Elkies28.K28R055.datum097.translatedRoot
  exponent := Elkies28.K28R055.datum095.exponent
  root0 := Elkies28.K28R055.datum095.root
  root1 := Elkies28.K28R055.datum096.root
  root2 := Elkies28.K28R055.datum097.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135489)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11112, by decide⟩ ⟨11113, by decide⟩ ⟨11114, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135489) = [(11112, 2), (11113, 2), (11114, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum095 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum096 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum097 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R055.datum095 (mem055 Elkies28.K28R055.datum095 hm0) ⟨11112, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R055.datum096 (mem055 Elkies28.K28R055.datum096 hm1) ⟨11113, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R055.datum097 (mem055 Elkies28.K28R055.datum097 hm2) ⟨11114, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135489

namespace Row135490
local instance : Fact (Nat.Prime 117721) := ⟨Elkies28.K28R055.datum098.prime⟩
noncomputable def split : SplitData 117721 where
  t0 := Elkies28.K28R055.datum098.translatedRoot
  t1 := Elkies28.K28R055.datum099.translatedRoot
  t2 := Elkies28.K28R055.datum100.translatedRoot
  exponent := Elkies28.K28R055.datum098.exponent
  root0 := Elkies28.K28R055.datum098.root
  root1 := Elkies28.K28R055.datum099.root
  root2 := Elkies28.K28R055.datum100.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135490)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11115, by decide⟩ ⟨11116, by decide⟩ ⟨11117, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135490) = [(11115, 2), (11116, 2), (11117, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum098 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum099 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum100 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R055.datum098 (mem055 Elkies28.K28R055.datum098 hm0) ⟨11115, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R055.datum099 (mem055 Elkies28.K28R055.datum099 hm1) ⟨11116, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R055.datum100 (mem055 Elkies28.K28R055.datum100 hm2) ⟨11117, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135490

namespace Row135491
local instance : Fact (Nat.Prime 117727) := ⟨Elkies28.K28R055.datum101.prime⟩
noncomputable def split : SplitData 117727 where
  t0 := Elkies28.K28R055.datum101.translatedRoot
  t1 := Elkies28.K28R055.datum102.translatedRoot
  t2 := Elkies28.K28R055.datum103.translatedRoot
  exponent := Elkies28.K28R055.datum101.exponent
  root0 := Elkies28.K28R055.datum101.root
  root1 := Elkies28.K28R055.datum102.root
  root2 := Elkies28.K28R055.datum103.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135491)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11118, by decide⟩ ⟨11119, by decide⟩ ⟨11120, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135491) = [(11118, 2), (11119, 2), (11120, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum101 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum102 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum103 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R055.datum101 (mem055 Elkies28.K28R055.datum101 hm0) ⟨11118, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R055.datum102 (mem055 Elkies28.K28R055.datum102 hm1) ⟨11119, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R055.datum103 (mem055 Elkies28.K28R055.datum103 hm2) ⟨11120, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135491

namespace Row135492
local instance : Fact (Nat.Prime 117757) := ⟨Elkies28.K28R055.datum105.prime⟩
noncomputable def split : SplitData 117757 where
  t0 := Elkies28.K28R055.datum105.translatedRoot
  t1 := Elkies28.K28R055.datum106.translatedRoot
  t2 := Elkies28.K28R055.datum107.translatedRoot
  exponent := Elkies28.K28R055.datum105.exponent
  root0 := Elkies28.K28R055.datum105.root
  root1 := Elkies28.K28R055.datum106.root
  root2 := Elkies28.K28R055.datum107.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135492)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11122, by decide⟩ ⟨11123, by decide⟩ ⟨11124, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135492) = [(11122, 2), (11123, 2), (11124, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum105 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum106 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum107 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R055.datum105 (mem055 Elkies28.K28R055.datum105 hm0) ⟨11122, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R055.datum106 (mem055 Elkies28.K28R055.datum106 hm1) ⟨11123, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R055.datum107 (mem055 Elkies28.K28R055.datum107 hm2) ⟨11124, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135492

namespace Row135493
local instance : Fact (Nat.Prime 117773) := ⟨Elkies28.K28R055.datum109.prime⟩
noncomputable def split : SplitData 117773 where
  t0 := Elkies28.K28R055.datum109.translatedRoot
  t1 := Elkies28.K28R055.datum110.translatedRoot
  t2 := Elkies28.K28R055.datum111.translatedRoot
  exponent := Elkies28.K28R055.datum109.exponent
  root0 := Elkies28.K28R055.datum109.root
  root1 := Elkies28.K28R055.datum110.root
  root2 := Elkies28.K28R055.datum111.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135493)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11126, by decide⟩ ⟨11127, by decide⟩ ⟨11128, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135493) = [(11126, 2), (11127, 2), (11128, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum109 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum110 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum111 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R055.datum109 (mem055 Elkies28.K28R055.datum109 hm0) ⟨11126, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R055.datum110 (mem055 Elkies28.K28R055.datum110 hm1) ⟨11127, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R055.datum111 (mem055 Elkies28.K28R055.datum111 hm2) ⟨11128, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135493

namespace Row135494
local instance : Fact (Nat.Prime 117877) := ⟨Elkies28.K28R055.datum119.prime⟩
noncomputable def split : SplitData 117877 where
  t0 := Elkies28.K28R055.datum119.translatedRoot
  t1 := Elkies28.K28R055.datum120.translatedRoot
  t2 := Elkies28.K28R055.datum121.translatedRoot
  exponent := Elkies28.K28R055.datum119.exponent
  root0 := Elkies28.K28R055.datum119.root
  root1 := Elkies28.K28R055.datum120.root
  root2 := Elkies28.K28R055.datum121.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135494)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11136, by decide⟩ ⟨11137, by decide⟩ ⟨11138, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135494) = [(11136, 2), (11137, 2), (11138, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum119 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum120 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum121 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R055.datum119 (mem055 Elkies28.K28R055.datum119 hm0) ⟨11136, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R055.datum120 (mem055 Elkies28.K28R055.datum120 hm1) ⟨11137, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R055.datum121 (mem055 Elkies28.K28R055.datum121 hm2) ⟨11138, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135494

namespace Row135495
local instance : Fact (Nat.Prime 117899) := ⟨Elkies28.K28R055.datum124.prime⟩
noncomputable def split : SplitData 117899 where
  t0 := Elkies28.K28R055.datum124.translatedRoot
  t1 := Elkies28.K28R055.datum125.translatedRoot
  t2 := Elkies28.K28R055.datum126.translatedRoot
  exponent := Elkies28.K28R055.datum124.exponent
  root0 := Elkies28.K28R055.datum124.root
  root1 := Elkies28.K28R055.datum125.root
  root2 := Elkies28.K28R055.datum126.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135495)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11141, by decide⟩ ⟨11142, by decide⟩ ⟨11143, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135495) = [(11141, 2), (11142, 2), (11143, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum124 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum125 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum126 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R055.datum124 (mem055 Elkies28.K28R055.datum124 hm0) ⟨11141, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R055.datum125 (mem055 Elkies28.K28R055.datum125 hm1) ⟨11142, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R055.datum126 (mem055 Elkies28.K28R055.datum126 hm2) ⟨11143, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135495

namespace Row135496
local instance : Fact (Nat.Prime 117937) := ⟨Elkies28.K28R055.datum129.prime⟩
noncomputable def split : SplitData 117937 where
  t0 := Elkies28.K28R055.datum129.translatedRoot
  t1 := Elkies28.K28R055.datum130.translatedRoot
  t2 := Elkies28.K28R055.datum131.translatedRoot
  exponent := Elkies28.K28R055.datum129.exponent
  root0 := Elkies28.K28R055.datum129.root
  root1 := Elkies28.K28R055.datum130.root
  root2 := Elkies28.K28R055.datum131.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135496)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11146, by decide⟩ ⟨11147, by decide⟩ ⟨11148, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135496) = [(11146, 2), (11147, 2), (11148, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum129 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum130 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum131 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R055.datum129 (mem055 Elkies28.K28R055.datum129 hm0) ⟨11146, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R055.datum130 (mem055 Elkies28.K28R055.datum130 hm1) ⟨11147, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R055.datum131 (mem055 Elkies28.K28R055.datum131 hm2) ⟨11148, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135496

namespace Row135497
local instance : Fact (Nat.Prime 117991) := ⟨Elkies28.K28R055.datum135.prime⟩
noncomputable def split : SplitData 117991 where
  t0 := Elkies28.K28R055.datum135.translatedRoot
  t1 := Elkies28.K28R055.datum136.translatedRoot
  t2 := Elkies28.K28R055.datum137.translatedRoot
  exponent := Elkies28.K28R055.datum135.exponent
  root0 := Elkies28.K28R055.datum135.root
  root1 := Elkies28.K28R055.datum136.root
  root2 := Elkies28.K28R055.datum137.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135497)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11152, by decide⟩ ⟨11153, by decide⟩ ⟨11154, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135497) = [(11152, 2), (11153, 2), (11154, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum135 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum136 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum137 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R055.datum135 (mem055 Elkies28.K28R055.datum135 hm0) ⟨11152, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R055.datum136 (mem055 Elkies28.K28R055.datum136 hm1) ⟨11153, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R055.datum137 (mem055 Elkies28.K28R055.datum137 hm2) ⟨11154, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135497

namespace Row135498
local instance : Fact (Nat.Prime 118037) := ⟨Elkies28.K28R055.datum139.prime⟩
noncomputable def split : SplitData 118037 where
  t0 := Elkies28.K28R055.datum139.translatedRoot
  t1 := Elkies28.K28R055.datum140.translatedRoot
  t2 := Elkies28.K28R055.datum141.translatedRoot
  exponent := Elkies28.K28R055.datum139.exponent
  root0 := Elkies28.K28R055.datum139.root
  root1 := Elkies28.K28R055.datum140.root
  root2 := Elkies28.K28R055.datum141.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135498)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11156, by decide⟩ ⟨11157, by decide⟩ ⟨11158, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135498) = [(11156, 2), (11157, 2), (11158, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum139 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum140 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum141 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R055.datum139 (mem055 Elkies28.K28R055.datum139 hm0) ⟨11156, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R055.datum140 (mem055 Elkies28.K28R055.datum140 hm1) ⟨11157, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R055.datum141 (mem055 Elkies28.K28R055.datum141 hm2) ⟨11158, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135498

namespace Row135499
local instance : Fact (Nat.Prime 118127) := ⟨Elkies28.K28R055.datum144.prime⟩
noncomputable def split : SplitData 118127 where
  t0 := Elkies28.K28R055.datum144.translatedRoot
  t1 := Elkies28.K28R055.datum145.translatedRoot
  t2 := Elkies28.K28R055.datum146.translatedRoot
  exponent := Elkies28.K28R055.datum144.exponent
  root0 := Elkies28.K28R055.datum144.root
  root1 := Elkies28.K28R055.datum145.root
  root2 := Elkies28.K28R055.datum146.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135499)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11161, by decide⟩ ⟨11162, by decide⟩ ⟨11163, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135499) = [(11161, 2), (11162, 2), (11163, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum144 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum145 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum146 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R055.datum144 (mem055 Elkies28.K28R055.datum144 hm0) ⟨11161, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R055.datum145 (mem055 Elkies28.K28R055.datum145 hm1) ⟨11162, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R055.datum146 (mem055 Elkies28.K28R055.datum146 hm2) ⟨11163, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135499

namespace Row135500
local instance : Fact (Nat.Prime 118249) := ⟨Elkies28.K28R055.datum153.prime⟩
noncomputable def split : SplitData 118249 where
  t0 := Elkies28.K28R055.datum153.translatedRoot
  t1 := Elkies28.K28R055.datum154.translatedRoot
  t2 := Elkies28.K28R055.datum155.translatedRoot
  exponent := Elkies28.K28R055.datum153.exponent
  root0 := Elkies28.K28R055.datum153.root
  root1 := Elkies28.K28R055.datum154.root
  root2 := Elkies28.K28R055.datum155.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135500)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11170, by decide⟩ ⟨11171, by decide⟩ ⟨11172, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135500) = [(11170, 2), (11171, 2), (11172, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum153 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum154 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum155 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R055.datum153 (mem055 Elkies28.K28R055.datum153 hm0) ⟨11170, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R055.datum154 (mem055 Elkies28.K28R055.datum154 hm1) ⟨11171, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R055.datum155 (mem055 Elkies28.K28R055.datum155 hm2) ⟨11172, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135500

namespace Row135501
local instance : Fact (Nat.Prime 118277) := ⟨Elkies28.K28R055.datum158.prime⟩
noncomputable def split : SplitData 118277 where
  t0 := Elkies28.K28R055.datum158.translatedRoot
  t1 := Elkies28.K28R055.datum159.translatedRoot
  t2 := Elkies28.K28R055.datum160.translatedRoot
  exponent := Elkies28.K28R055.datum158.exponent
  root0 := Elkies28.K28R055.datum158.root
  root1 := Elkies28.K28R055.datum159.root
  root2 := Elkies28.K28R055.datum160.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135501)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11175, by decide⟩ ⟨11176, by decide⟩ ⟨11177, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135501) = [(11175, 2), (11176, 2), (11177, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum158 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum159 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum160 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R055.datum158 (mem055 Elkies28.K28R055.datum158 hm0) ⟨11175, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R055.datum159 (mem055 Elkies28.K28R055.datum159 hm1) ⟨11176, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R055.datum160 (mem055 Elkies28.K28R055.datum160 hm2) ⟨11177, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135501

namespace Row135502
local instance : Fact (Nat.Prime 118297) := ⟨Elkies28.K28R055.datum161.prime⟩
noncomputable def split : SplitData 118297 where
  t0 := Elkies28.K28R055.datum161.translatedRoot
  t1 := Elkies28.K28R055.datum162.translatedRoot
  t2 := Elkies28.K28R055.datum163.translatedRoot
  exponent := Elkies28.K28R055.datum161.exponent
  root0 := Elkies28.K28R055.datum161.root
  root1 := Elkies28.K28R055.datum162.root
  root2 := Elkies28.K28R055.datum163.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135502)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11178, by decide⟩ ⟨11179, by decide⟩ ⟨11180, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135502) = [(11178, 2), (11179, 2), (11180, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum161 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum162 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum163 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R055.datum161 (mem055 Elkies28.K28R055.datum161 hm0) ⟨11178, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R055.datum162 (mem055 Elkies28.K28R055.datum162 hm1) ⟨11179, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R055.datum163 (mem055 Elkies28.K28R055.datum163 hm2) ⟨11180, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135502

namespace Row135503
local instance : Fact (Nat.Prime 118343) := ⟨Elkies28.K28R055.datum164.prime⟩
noncomputable def split : SplitData 118343 where
  t0 := Elkies28.K28R055.datum164.translatedRoot
  t1 := Elkies28.K28R055.datum165.translatedRoot
  t2 := Elkies28.K28R055.datum166.translatedRoot
  exponent := Elkies28.K28R055.datum164.exponent
  root0 := Elkies28.K28R055.datum164.root
  root1 := Elkies28.K28R055.datum165.root
  root2 := Elkies28.K28R055.datum166.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135503)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11181, by decide⟩ ⟨11182, by decide⟩ ⟨11183, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135503) = [(11181, 2), (11182, 2), (11183, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum164 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum165 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum166 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R055.datum164 (mem055 Elkies28.K28R055.datum164 hm0) ⟨11181, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R055.datum165 (mem055 Elkies28.K28R055.datum165 hm1) ⟨11182, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R055.datum166 (mem055 Elkies28.K28R055.datum166 hm2) ⟨11183, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135503

namespace Row135504
local instance : Fact (Nat.Prime 118361) := ⟨Elkies28.K28R055.datum167.prime⟩
noncomputable def split : SplitData 118361 where
  t0 := Elkies28.K28R055.datum167.translatedRoot
  t1 := Elkies28.K28R055.datum168.translatedRoot
  t2 := Elkies28.K28R055.datum169.translatedRoot
  exponent := Elkies28.K28R055.datum167.exponent
  root0 := Elkies28.K28R055.datum167.root
  root1 := Elkies28.K28R055.datum168.root
  root2 := Elkies28.K28R055.datum169.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135504)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11184, by decide⟩ ⟨11185, by decide⟩ ⟨11186, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135504) = [(11184, 2), (11185, 2), (11186, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum167 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum168 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum169 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R055.datum167 (mem055 Elkies28.K28R055.datum167 hm0) ⟨11184, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R055.datum168 (mem055 Elkies28.K28R055.datum168 hm1) ⟨11185, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R055.datum169 (mem055 Elkies28.K28R055.datum169 hm2) ⟨11186, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135504

namespace Row135505
local instance : Fact (Nat.Prime 118387) := ⟨Elkies28.K28R055.datum172.prime⟩
noncomputable def split : SplitData 118387 where
  t0 := Elkies28.K28R055.datum172.translatedRoot
  t1 := Elkies28.K28R055.datum173.translatedRoot
  t2 := Elkies28.K28R055.datum174.translatedRoot
  exponent := Elkies28.K28R055.datum172.exponent
  root0 := Elkies28.K28R055.datum172.root
  root1 := Elkies28.K28R055.datum173.root
  root2 := Elkies28.K28R055.datum174.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135505)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11189, by decide⟩ ⟨11190, by decide⟩ ⟨11191, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135505) = [(11189, 2), (11190, 2), (11191, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum172 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum173 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum174 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R055.datum172 (mem055 Elkies28.K28R055.datum172 hm0) ⟨11189, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R055.datum173 (mem055 Elkies28.K28R055.datum173 hm1) ⟨11190, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R055.datum174 (mem055 Elkies28.K28R055.datum174 hm2) ⟨11191, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135505

namespace Row135506
local instance : Fact (Nat.Prime 118453) := ⟨Elkies28.K28R055.datum180.prime⟩
noncomputable def split : SplitData 118453 where
  t0 := Elkies28.K28R055.datum180.translatedRoot
  t1 := Elkies28.K28R055.datum181.translatedRoot
  t2 := Elkies28.K28R055.datum182.translatedRoot
  exponent := Elkies28.K28R055.datum180.exponent
  root0 := Elkies28.K28R055.datum180.root
  root1 := Elkies28.K28R055.datum181.root
  root2 := Elkies28.K28R055.datum182.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135506)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11197, by decide⟩ ⟨11198, by decide⟩ ⟨11199, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135506) = [(11197, 2), (11198, 2), (11199, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum180 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum181 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum182 ∈ Elkies28.K28C055.rawData := by simp [Elkies28.K28C055.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R055.datum180 (mem055 Elkies28.K28R055.datum180 hm0) ⟨11197, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R055.datum181 (mem055 Elkies28.K28R055.datum181 hm1) ⟨11198, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R055.datum182 (mem055 Elkies28.K28R055.datum182 hm2) ⟨11199, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135506

namespace Row135507
local instance : Fact (Nat.Prime 118549) := ⟨Elkies28.K28R055.datum188.prime⟩
noncomputable def split : SplitData 118549 where
  t0 := Elkies28.K28R055.datum188.translatedRoot
  t1 := Elkies28.K28R055.datum189.translatedRoot
  t2 := Elkies28.K28R055.datum190.translatedRoot
  exponent := Elkies28.K28R055.datum188.exponent
  root0 := Elkies28.K28R055.datum188.root
  root1 := Elkies28.K28R055.datum189.root
  root2 := Elkies28.K28R055.datum190.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135507)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11205, by decide⟩ ⟨11206, by decide⟩ ⟨11207, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135507) = [(11205, 2), (11206, 2), (11207, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum188 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum189 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum190 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R055.datum188 (mem056 Elkies28.K28R055.datum188 hm0) ⟨11205, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R055.datum189 (mem056 Elkies28.K28R055.datum189 hm1) ⟨11206, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R055.datum190 (mem056 Elkies28.K28R055.datum190 hm2) ⟨11207, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135507

namespace Row135508
local instance : Fact (Nat.Prime 118751) := ⟨Elkies28.K28R056.datum002.prime⟩
noncomputable def split : SplitData 118751 where
  t0 := Elkies28.K28R056.datum002.translatedRoot
  t1 := Elkies28.K28R056.datum003.translatedRoot
  t2 := Elkies28.K28R056.datum004.translatedRoot
  exponent := Elkies28.K28R056.datum002.exponent
  root0 := Elkies28.K28R056.datum002.root
  root1 := Elkies28.K28R056.datum003.root
  root2 := Elkies28.K28R056.datum004.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135508)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11219, by decide⟩ ⟨11220, by decide⟩ ⟨11221, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135508) = [(11219, 2), (11220, 2), (11221, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum002 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum003 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum004 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R056.datum002 (mem056 Elkies28.K28R056.datum002 hm0) ⟨11219, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R056.datum003 (mem056 Elkies28.K28R056.datum003 hm1) ⟨11220, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R056.datum004 (mem056 Elkies28.K28R056.datum004 hm2) ⟨11221, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135508

namespace Row135509
local instance : Fact (Nat.Prime 118801) := ⟨Elkies28.K28R056.datum008.prime⟩
noncomputable def split : SplitData 118801 where
  t0 := Elkies28.K28R056.datum008.translatedRoot
  t1 := Elkies28.K28R056.datum009.translatedRoot
  t2 := Elkies28.K28R056.datum010.translatedRoot
  exponent := Elkies28.K28R056.datum008.exponent
  root0 := Elkies28.K28R056.datum008.root
  root1 := Elkies28.K28R056.datum009.root
  root2 := Elkies28.K28R056.datum010.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135509)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11225, by decide⟩ ⟨11226, by decide⟩ ⟨11227, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135509) = [(11225, 2), (11226, 2), (11227, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum008 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum009 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum010 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R056.datum008 (mem056 Elkies28.K28R056.datum008 hm0) ⟨11225, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R056.datum009 (mem056 Elkies28.K28R056.datum009 hm1) ⟨11226, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R056.datum010 (mem056 Elkies28.K28R056.datum010 hm2) ⟨11227, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135509

namespace Row135510
local instance : Fact (Nat.Prime 118831) := ⟨Elkies28.K28R056.datum011.prime⟩
noncomputable def split : SplitData 118831 where
  t0 := Elkies28.K28R056.datum011.translatedRoot
  t1 := Elkies28.K28R056.datum012.translatedRoot
  t2 := Elkies28.K28R056.datum013.translatedRoot
  exponent := Elkies28.K28R056.datum011.exponent
  root0 := Elkies28.K28R056.datum011.root
  root1 := Elkies28.K28R056.datum012.root
  root2 := Elkies28.K28R056.datum013.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135510)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11228, by decide⟩ ⟨11229, by decide⟩ ⟨11230, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135510) = [(11228, 2), (11229, 2), (11230, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum011 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum012 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum013 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R056.datum011 (mem056 Elkies28.K28R056.datum011 hm0) ⟨11228, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R056.datum012 (mem056 Elkies28.K28R056.datum012 hm1) ⟨11229, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R056.datum013 (mem056 Elkies28.K28R056.datum013 hm2) ⟨11230, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135510

namespace Row135511
local instance : Fact (Nat.Prime 119047) := ⟨Elkies28.K28R056.datum028.prime⟩
noncomputable def split : SplitData 119047 where
  t0 := Elkies28.K28R056.datum028.translatedRoot
  t1 := Elkies28.K28R056.datum029.translatedRoot
  t2 := Elkies28.K28R056.datum030.translatedRoot
  exponent := Elkies28.K28R056.datum028.exponent
  root0 := Elkies28.K28R056.datum028.root
  root1 := Elkies28.K28R056.datum029.root
  root2 := Elkies28.K28R056.datum030.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135511)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11245, by decide⟩ ⟨11246, by decide⟩ ⟨11247, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135511) = [(11245, 2), (11246, 2), (11247, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum028 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum029 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum030 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R056.datum028 (mem056 Elkies28.K28R056.datum028 hm0) ⟨11245, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R056.datum029 (mem056 Elkies28.K28R056.datum029 hm1) ⟨11246, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R056.datum030 (mem056 Elkies28.K28R056.datum030 hm2) ⟨11247, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135511

namespace Row135512
local instance : Fact (Nat.Prime 119129) := ⟨Elkies28.K28R056.datum037.prime⟩
noncomputable def split : SplitData 119129 where
  t0 := Elkies28.K28R056.datum037.translatedRoot
  t1 := Elkies28.K28R056.datum038.translatedRoot
  t2 := Elkies28.K28R056.datum039.translatedRoot
  exponent := Elkies28.K28R056.datum037.exponent
  root0 := Elkies28.K28R056.datum037.root
  root1 := Elkies28.K28R056.datum038.root
  root2 := Elkies28.K28R056.datum039.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135512)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11254, by decide⟩ ⟨11255, by decide⟩ ⟨11256, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135512) = [(11254, 2), (11255, 2), (11256, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum037 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum038 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum039 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R056.datum037 (mem056 Elkies28.K28R056.datum037 hm0) ⟨11254, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R056.datum038 (mem056 Elkies28.K28R056.datum038 hm1) ⟨11255, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R056.datum039 (mem056 Elkies28.K28R056.datum039 hm2) ⟨11256, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135512

namespace Row135513
local instance : Fact (Nat.Prime 119183) := ⟨Elkies28.K28R056.datum041.prime⟩
noncomputable def split : SplitData 119183 where
  t0 := Elkies28.K28R056.datum041.translatedRoot
  t1 := Elkies28.K28R056.datum042.translatedRoot
  t2 := Elkies28.K28R056.datum043.translatedRoot
  exponent := Elkies28.K28R056.datum041.exponent
  root0 := Elkies28.K28R056.datum041.root
  root1 := Elkies28.K28R056.datum042.root
  root2 := Elkies28.K28R056.datum043.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135513)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11258, by decide⟩ ⟨11259, by decide⟩ ⟨11260, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135513) = [(11258, 2), (11259, 2), (11260, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum041 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum042 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum043 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R056.datum041 (mem056 Elkies28.K28R056.datum041 hm0) ⟨11258, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R056.datum042 (mem056 Elkies28.K28R056.datum042 hm1) ⟨11259, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R056.datum043 (mem056 Elkies28.K28R056.datum043 hm2) ⟨11260, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135513

namespace Row135514
local instance : Fact (Nat.Prime 119227) := ⟨Elkies28.K28R056.datum045.prime⟩
noncomputable def split : SplitData 119227 where
  t0 := Elkies28.K28R056.datum045.translatedRoot
  t1 := Elkies28.K28R056.datum046.translatedRoot
  t2 := Elkies28.K28R056.datum047.translatedRoot
  exponent := Elkies28.K28R056.datum045.exponent
  root0 := Elkies28.K28R056.datum045.root
  root1 := Elkies28.K28R056.datum046.root
  root2 := Elkies28.K28R056.datum047.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135514)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11262, by decide⟩ ⟨11263, by decide⟩ ⟨11264, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135514) = [(11262, 2), (11263, 2), (11264, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum045 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum046 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum047 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R056.datum045 (mem056 Elkies28.K28R056.datum045 hm0) ⟨11262, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R056.datum046 (mem056 Elkies28.K28R056.datum046 hm1) ⟨11263, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R056.datum047 (mem056 Elkies28.K28R056.datum047 hm2) ⟨11264, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135514

namespace Row135515
local instance : Fact (Nat.Prime 119311) := ⟨Elkies28.K28R056.datum051.prime⟩
noncomputable def split : SplitData 119311 where
  t0 := Elkies28.K28R056.datum051.translatedRoot
  t1 := Elkies28.K28R056.datum052.translatedRoot
  t2 := Elkies28.K28R056.datum053.translatedRoot
  exponent := Elkies28.K28R056.datum051.exponent
  root0 := Elkies28.K28R056.datum051.root
  root1 := Elkies28.K28R056.datum052.root
  root2 := Elkies28.K28R056.datum053.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135515)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11268, by decide⟩ ⟨11269, by decide⟩ ⟨11270, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135515) = [(11268, 2), (11269, 2), (11270, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum051 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum052 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum053 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R056.datum051 (mem056 Elkies28.K28R056.datum051 hm0) ⟨11268, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R056.datum052 (mem056 Elkies28.K28R056.datum052 hm1) ⟨11269, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R056.datum053 (mem056 Elkies28.K28R056.datum053 hm2) ⟨11270, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135515

namespace Row135516
local instance : Fact (Nat.Prime 119447) := ⟨Elkies28.K28R056.datum057.prime⟩
noncomputable def split : SplitData 119447 where
  t0 := Elkies28.K28R056.datum057.translatedRoot
  t1 := Elkies28.K28R056.datum058.translatedRoot
  t2 := Elkies28.K28R056.datum059.translatedRoot
  exponent := Elkies28.K28R056.datum057.exponent
  root0 := Elkies28.K28R056.datum057.root
  root1 := Elkies28.K28R056.datum058.root
  root2 := Elkies28.K28R056.datum059.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135516)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11274, by decide⟩ ⟨11275, by decide⟩ ⟨11276, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135516) = [(11274, 2), (11275, 2), (11276, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum057 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum058 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum059 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R056.datum057 (mem056 Elkies28.K28R056.datum057 hm0) ⟨11274, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R056.datum058 (mem056 Elkies28.K28R056.datum058 hm1) ⟨11275, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R056.datum059 (mem056 Elkies28.K28R056.datum059 hm2) ⟨11276, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135516

namespace Row135517
local instance : Fact (Nat.Prime 119513) := ⟨Elkies28.K28R056.datum060.prime⟩
noncomputable def split : SplitData 119513 where
  t0 := Elkies28.K28R056.datum060.translatedRoot
  t1 := Elkies28.K28R056.datum061.translatedRoot
  t2 := Elkies28.K28R056.datum062.translatedRoot
  exponent := Elkies28.K28R056.datum060.exponent
  root0 := Elkies28.K28R056.datum060.root
  root1 := Elkies28.K28R056.datum061.root
  root2 := Elkies28.K28R056.datum062.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135517)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11277, by decide⟩ ⟨11278, by decide⟩ ⟨11279, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135517) = [(11277, 2), (11278, 2), (11279, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum060 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum061 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum062 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R056.datum060 (mem056 Elkies28.K28R056.datum060 hm0) ⟨11277, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R056.datum061 (mem056 Elkies28.K28R056.datum061 hm1) ⟨11278, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R056.datum062 (mem056 Elkies28.K28R056.datum062 hm2) ⟨11279, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135517

namespace Row135518
local instance : Fact (Nat.Prime 119569) := ⟨Elkies28.K28R056.datum066.prime⟩
noncomputable def split : SplitData 119569 where
  t0 := Elkies28.K28R056.datum066.translatedRoot
  t1 := Elkies28.K28R056.datum067.translatedRoot
  t2 := Elkies28.K28R056.datum068.translatedRoot
  exponent := Elkies28.K28R056.datum066.exponent
  root0 := Elkies28.K28R056.datum066.root
  root1 := Elkies28.K28R056.datum067.root
  root2 := Elkies28.K28R056.datum068.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135518)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11283, by decide⟩ ⟨11284, by decide⟩ ⟨11285, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135518) = [(11283, 2), (11284, 2), (11285, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum066 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum067 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum068 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R056.datum066 (mem056 Elkies28.K28R056.datum066 hm0) ⟨11283, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R056.datum067 (mem056 Elkies28.K28R056.datum067 hm1) ⟨11284, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R056.datum068 (mem056 Elkies28.K28R056.datum068 hm2) ⟨11285, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135518

namespace Row135519
local instance : Fact (Nat.Prime 119591) := ⟨Elkies28.K28R056.datum069.prime⟩
noncomputable def split : SplitData 119591 where
  t0 := Elkies28.K28R056.datum069.translatedRoot
  t1 := Elkies28.K28R056.datum070.translatedRoot
  t2 := Elkies28.K28R056.datum071.translatedRoot
  exponent := Elkies28.K28R056.datum069.exponent
  root0 := Elkies28.K28R056.datum069.root
  root1 := Elkies28.K28R056.datum070.root
  root2 := Elkies28.K28R056.datum071.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135519)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11286, by decide⟩ ⟨11287, by decide⟩ ⟨11288, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135519) = [(11286, 2), (11287, 2), (11288, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum069 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum070 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum071 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R056.datum069 (mem056 Elkies28.K28R056.datum069 hm0) ⟨11286, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R056.datum070 (mem056 Elkies28.K28R056.datum070 hm1) ⟨11287, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R056.datum071 (mem056 Elkies28.K28R056.datum071 hm2) ⟨11288, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135519

namespace Row135520
local instance : Fact (Nat.Prime 119659) := ⟨Elkies28.K28R056.datum073.prime⟩
noncomputable def split : SplitData 119659 where
  t0 := Elkies28.K28R056.datum073.translatedRoot
  t1 := Elkies28.K28R056.datum074.translatedRoot
  t2 := Elkies28.K28R056.datum075.translatedRoot
  exponent := Elkies28.K28R056.datum073.exponent
  root0 := Elkies28.K28R056.datum073.root
  root1 := Elkies28.K28R056.datum074.root
  root2 := Elkies28.K28R056.datum075.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135520)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11290, by decide⟩ ⟨11291, by decide⟩ ⟨11292, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135520) = [(11290, 2), (11291, 2), (11292, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum073 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum074 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum075 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R056.datum073 (mem056 Elkies28.K28R056.datum073 hm0) ⟨11290, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R056.datum074 (mem056 Elkies28.K28R056.datum074 hm1) ⟨11291, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R056.datum075 (mem056 Elkies28.K28R056.datum075 hm2) ⟨11292, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135520

namespace Row135521
local instance : Fact (Nat.Prime 119723) := ⟨Elkies28.K28R056.datum081.prime⟩
noncomputable def split : SplitData 119723 where
  t0 := Elkies28.K28R056.datum081.translatedRoot
  t1 := Elkies28.K28R056.datum082.translatedRoot
  t2 := Elkies28.K28R056.datum083.translatedRoot
  exponent := Elkies28.K28R056.datum081.exponent
  root0 := Elkies28.K28R056.datum081.root
  root1 := Elkies28.K28R056.datum082.root
  root2 := Elkies28.K28R056.datum083.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135521)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11298, by decide⟩ ⟨11299, by decide⟩ ⟨11300, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135521) = [(11298, 2), (11299, 2), (11300, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum081 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum082 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum083 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R056.datum081 (mem056 Elkies28.K28R056.datum081 hm0) ⟨11298, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R056.datum082 (mem056 Elkies28.K28R056.datum082 hm1) ⟨11299, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R056.datum083 (mem056 Elkies28.K28R056.datum083 hm2) ⟨11300, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135521

namespace Row135522
local instance : Fact (Nat.Prime 119737) := ⟨Elkies28.K28R056.datum084.prime⟩
noncomputable def split : SplitData 119737 where
  t0 := Elkies28.K28R056.datum084.translatedRoot
  t1 := Elkies28.K28R056.datum085.translatedRoot
  t2 := Elkies28.K28R056.datum086.translatedRoot
  exponent := Elkies28.K28R056.datum084.exponent
  root0 := Elkies28.K28R056.datum084.root
  root1 := Elkies28.K28R056.datum085.root
  root2 := Elkies28.K28R056.datum086.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135522)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11301, by decide⟩ ⟨11302, by decide⟩ ⟨11303, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135522) = [(11301, 2), (11302, 2), (11303, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum084 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum085 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum086 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R056.datum084 (mem056 Elkies28.K28R056.datum084 hm0) ⟨11301, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R056.datum085 (mem056 Elkies28.K28R056.datum085 hm1) ⟨11302, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R056.datum086 (mem056 Elkies28.K28R056.datum086 hm2) ⟨11303, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135522

namespace Row135523
local instance : Fact (Nat.Prime 119839) := ⟨Elkies28.K28R056.datum092.prime⟩
noncomputable def split : SplitData 119839 where
  t0 := Elkies28.K28R056.datum092.translatedRoot
  t1 := Elkies28.K28R056.datum093.translatedRoot
  t2 := Elkies28.K28R056.datum094.translatedRoot
  exponent := Elkies28.K28R056.datum092.exponent
  root0 := Elkies28.K28R056.datum092.root
  root1 := Elkies28.K28R056.datum093.root
  root2 := Elkies28.K28R056.datum094.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135523)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11309, by decide⟩ ⟨11310, by decide⟩ ⟨11311, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135523) = [(11309, 2), (11310, 2), (11311, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum092 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum093 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum094 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R056.datum092 (mem056 Elkies28.K28R056.datum092 hm0) ⟨11309, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R056.datum093 (mem056 Elkies28.K28R056.datum093 hm1) ⟨11310, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R056.datum094 (mem056 Elkies28.K28R056.datum094 hm2) ⟨11311, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135523

namespace Row135524
local instance : Fact (Nat.Prime 119849) := ⟨Elkies28.K28R056.datum095.prime⟩
noncomputable def split : SplitData 119849 where
  t0 := Elkies28.K28R056.datum095.translatedRoot
  t1 := Elkies28.K28R056.datum096.translatedRoot
  t2 := Elkies28.K28R056.datum097.translatedRoot
  exponent := Elkies28.K28R056.datum095.exponent
  root0 := Elkies28.K28R056.datum095.root
  root1 := Elkies28.K28R056.datum096.root
  root2 := Elkies28.K28R056.datum097.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135524)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11312, by decide⟩ ⟨11313, by decide⟩ ⟨11314, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135524) = [(11312, 2), (11313, 2), (11314, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum095 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum096 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum097 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R056.datum095 (mem056 Elkies28.K28R056.datum095 hm0) ⟨11312, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R056.datum096 (mem056 Elkies28.K28R056.datum096 hm1) ⟨11313, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R056.datum097 (mem056 Elkies28.K28R056.datum097 hm2) ⟨11314, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135524

namespace Row135525
local instance : Fact (Nat.Prime 119923) := ⟨Elkies28.K28R056.datum101.prime⟩
noncomputable def split : SplitData 119923 where
  t0 := Elkies28.K28R056.datum101.translatedRoot
  t1 := Elkies28.K28R056.datum102.translatedRoot
  t2 := Elkies28.K28R056.datum103.translatedRoot
  exponent := Elkies28.K28R056.datum101.exponent
  root0 := Elkies28.K28R056.datum101.root
  root1 := Elkies28.K28R056.datum102.root
  root2 := Elkies28.K28R056.datum103.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135525)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11318, by decide⟩ ⟨11319, by decide⟩ ⟨11320, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135525) = [(11318, 2), (11319, 2), (11320, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum101 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum102 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum103 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R056.datum101 (mem056 Elkies28.K28R056.datum101 hm0) ⟨11318, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R056.datum102 (mem056 Elkies28.K28R056.datum102 hm1) ⟨11319, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R056.datum103 (mem056 Elkies28.K28R056.datum103 hm2) ⟨11320, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135525

namespace Row135526
local instance : Fact (Nat.Prime 119929) := ⟨Elkies28.K28R056.datum104.prime⟩
noncomputable def split : SplitData 119929 where
  t0 := Elkies28.K28R056.datum104.translatedRoot
  t1 := Elkies28.K28R056.datum105.translatedRoot
  t2 := Elkies28.K28R056.datum106.translatedRoot
  exponent := Elkies28.K28R056.datum104.exponent
  root0 := Elkies28.K28R056.datum104.root
  root1 := Elkies28.K28R056.datum105.root
  root2 := Elkies28.K28R056.datum106.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135526)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11321, by decide⟩ ⟨11322, by decide⟩ ⟨11323, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135526) = [(11321, 2), (11322, 2), (11323, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum104 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum105 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum106 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R056.datum104 (mem056 Elkies28.K28R056.datum104 hm0) ⟨11321, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R056.datum105 (mem056 Elkies28.K28R056.datum105 hm1) ⟨11322, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R056.datum106 (mem056 Elkies28.K28R056.datum106 hm2) ⟨11323, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135526

namespace Row135527
local instance : Fact (Nat.Prime 119953) := ⟨Elkies28.K28R056.datum107.prime⟩
noncomputable def split : SplitData 119953 where
  t0 := Elkies28.K28R056.datum107.translatedRoot
  t1 := Elkies28.K28R056.datum108.translatedRoot
  t2 := Elkies28.K28R056.datum109.translatedRoot
  exponent := Elkies28.K28R056.datum107.exponent
  root0 := Elkies28.K28R056.datum107.root
  root1 := Elkies28.K28R056.datum108.root
  root2 := Elkies28.K28R056.datum109.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135527)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11324, by decide⟩ ⟨11325, by decide⟩ ⟨11326, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135527) = [(11324, 2), (11325, 2), (11326, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum107 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum108 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum109 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R056.datum107 (mem056 Elkies28.K28R056.datum107 hm0) ⟨11324, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R056.datum108 (mem056 Elkies28.K28R056.datum108 hm1) ⟨11325, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R056.datum109 (mem056 Elkies28.K28R056.datum109 hm2) ⟨11326, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135527

namespace Row135528
local instance : Fact (Nat.Prime 119981) := ⟨Elkies28.K28R056.datum112.prime⟩
noncomputable def split : SplitData 119981 where
  t0 := Elkies28.K28R056.datum112.translatedRoot
  t1 := Elkies28.K28R056.datum113.translatedRoot
  t2 := Elkies28.K28R056.datum114.translatedRoot
  exponent := Elkies28.K28R056.datum112.exponent
  root0 := Elkies28.K28R056.datum112.root
  root1 := Elkies28.K28R056.datum113.root
  root2 := Elkies28.K28R056.datum114.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135528)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11329, by decide⟩ ⟨11330, by decide⟩ ⟨11331, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135528) = [(11329, 2), (11330, 2), (11331, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum112 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum113 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum114 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R056.datum112 (mem056 Elkies28.K28R056.datum112 hm0) ⟨11329, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R056.datum113 (mem056 Elkies28.K28R056.datum113 hm1) ⟨11330, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R056.datum114 (mem056 Elkies28.K28R056.datum114 hm2) ⟨11331, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135528

namespace Row135529
local instance : Fact (Nat.Prime 119983) := ⟨Elkies28.K28R056.datum115.prime⟩
noncomputable def split : SplitData 119983 where
  t0 := Elkies28.K28R056.datum115.translatedRoot
  t1 := Elkies28.K28R056.datum116.translatedRoot
  t2 := Elkies28.K28R056.datum117.translatedRoot
  exponent := Elkies28.K28R056.datum115.exponent
  root0 := Elkies28.K28R056.datum115.root
  root1 := Elkies28.K28R056.datum116.root
  root2 := Elkies28.K28R056.datum117.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135529)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11332, by decide⟩ ⟨11333, by decide⟩ ⟨11334, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135529) = [(11332, 2), (11333, 2), (11334, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum115 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum116 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum117 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R056.datum115 (mem056 Elkies28.K28R056.datum115 hm0) ⟨11332, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R056.datum116 (mem056 Elkies28.K28R056.datum116 hm1) ⟨11333, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R056.datum117 (mem056 Elkies28.K28R056.datum117 hm2) ⟨11334, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135529

namespace Row135530
local instance : Fact (Nat.Prime 120163) := ⟨Elkies28.K28R056.datum128.prime⟩
noncomputable def split : SplitData 120163 where
  t0 := Elkies28.K28R056.datum128.translatedRoot
  t1 := Elkies28.K28R056.datum129.translatedRoot
  t2 := Elkies28.K28R056.datum130.translatedRoot
  exponent := Elkies28.K28R056.datum128.exponent
  root0 := Elkies28.K28R056.datum128.root
  root1 := Elkies28.K28R056.datum129.root
  root2 := Elkies28.K28R056.datum130.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135530)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11345, by decide⟩ ⟨11346, by decide⟩ ⟨11347, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135530) = [(11345, 2), (11346, 2), (11347, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum128 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum129 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum130 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R056.datum128 (mem056 Elkies28.K28R056.datum128 hm0) ⟨11345, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R056.datum129 (mem056 Elkies28.K28R056.datum129 hm1) ⟨11346, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R056.datum130 (mem056 Elkies28.K28R056.datum130 hm2) ⟨11347, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135530

namespace Row135531
local instance : Fact (Nat.Prime 120209) := ⟨Elkies28.K28R056.datum133.prime⟩
noncomputable def split : SplitData 120209 where
  t0 := Elkies28.K28R056.datum133.translatedRoot
  t1 := Elkies28.K28R056.datum134.translatedRoot
  t2 := Elkies28.K28R056.datum135.translatedRoot
  exponent := Elkies28.K28R056.datum133.exponent
  root0 := Elkies28.K28R056.datum133.root
  root1 := Elkies28.K28R056.datum134.root
  root2 := Elkies28.K28R056.datum135.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135531)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11350, by decide⟩ ⟨11351, by decide⟩ ⟨11352, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135531) = [(11350, 2), (11351, 2), (11352, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum133 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum134 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum135 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R056.datum133 (mem056 Elkies28.K28R056.datum133 hm0) ⟨11350, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R056.datum134 (mem056 Elkies28.K28R056.datum134 hm1) ⟨11351, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R056.datum135 (mem056 Elkies28.K28R056.datum135 hm2) ⟨11352, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135531

namespace Row135532
local instance : Fact (Nat.Prime 120431) := ⟨Elkies28.K28R056.datum145.prime⟩
noncomputable def split : SplitData 120431 where
  t0 := Elkies28.K28R056.datum145.translatedRoot
  t1 := Elkies28.K28R056.datum146.translatedRoot
  t2 := Elkies28.K28R056.datum147.translatedRoot
  exponent := Elkies28.K28R056.datum145.exponent
  root0 := Elkies28.K28R056.datum145.root
  root1 := Elkies28.K28R056.datum146.root
  root2 := Elkies28.K28R056.datum147.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135532)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11362, by decide⟩ ⟨11363, by decide⟩ ⟨11364, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135532) = [(11362, 2), (11363, 2), (11364, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum145 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum146 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum147 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R056.datum145 (mem056 Elkies28.K28R056.datum145 hm0) ⟨11362, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R056.datum146 (mem056 Elkies28.K28R056.datum146 hm1) ⟨11363, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R056.datum147 (mem056 Elkies28.K28R056.datum147 hm2) ⟨11364, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135532

namespace Row135533
local instance : Fact (Nat.Prime 120551) := ⟨Elkies28.K28R056.datum151.prime⟩
noncomputable def split : SplitData 120551 where
  t0 := Elkies28.K28R056.datum151.translatedRoot
  t1 := Elkies28.K28R056.datum152.translatedRoot
  t2 := Elkies28.K28R056.datum153.translatedRoot
  exponent := Elkies28.K28R056.datum151.exponent
  root0 := Elkies28.K28R056.datum151.root
  root1 := Elkies28.K28R056.datum152.root
  root2 := Elkies28.K28R056.datum153.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135533)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11368, by decide⟩ ⟨11369, by decide⟩ ⟨11370, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135533) = [(11368, 2), (11369, 2), (11370, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum151 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum152 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum153 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R056.datum151 (mem056 Elkies28.K28R056.datum151 hm0) ⟨11368, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R056.datum152 (mem056 Elkies28.K28R056.datum152 hm1) ⟨11369, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R056.datum153 (mem056 Elkies28.K28R056.datum153 hm2) ⟨11370, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135533

namespace Row135534
local instance : Fact (Nat.Prime 120677) := ⟨Elkies28.K28R056.datum162.prime⟩
noncomputable def split : SplitData 120677 where
  t0 := Elkies28.K28R056.datum162.translatedRoot
  t1 := Elkies28.K28R056.datum163.translatedRoot
  t2 := Elkies28.K28R056.datum164.translatedRoot
  exponent := Elkies28.K28R056.datum162.exponent
  root0 := Elkies28.K28R056.datum162.root
  root1 := Elkies28.K28R056.datum163.root
  root2 := Elkies28.K28R056.datum164.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135534)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11379, by decide⟩ ⟨11380, by decide⟩ ⟨11381, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135534) = [(11379, 2), (11380, 2), (11381, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum162 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum163 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum164 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R056.datum162 (mem056 Elkies28.K28R056.datum162 hm0) ⟨11379, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R056.datum163 (mem056 Elkies28.K28R056.datum163 hm1) ⟨11380, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R056.datum164 (mem056 Elkies28.K28R056.datum164 hm2) ⟨11381, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135534

namespace Row135535
local instance : Fact (Nat.Prime 120691) := ⟨Elkies28.K28R056.datum165.prime⟩
noncomputable def split : SplitData 120691 where
  t0 := Elkies28.K28R056.datum165.translatedRoot
  t1 := Elkies28.K28R056.datum166.translatedRoot
  t2 := Elkies28.K28R056.datum167.translatedRoot
  exponent := Elkies28.K28R056.datum165.exponent
  root0 := Elkies28.K28R056.datum165.root
  root1 := Elkies28.K28R056.datum166.root
  root2 := Elkies28.K28R056.datum167.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135535)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11382, by decide⟩ ⟨11383, by decide⟩ ⟨11384, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135535) = [(11382, 2), (11383, 2), (11384, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum165 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum166 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum167 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R056.datum165 (mem056 Elkies28.K28R056.datum165 hm0) ⟨11382, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R056.datum166 (mem056 Elkies28.K28R056.datum166 hm1) ⟨11383, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R056.datum167 (mem056 Elkies28.K28R056.datum167 hm2) ⟨11384, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135535

namespace Row135536
local instance : Fact (Nat.Prime 120823) := ⟨Elkies28.K28R056.datum174.prime⟩
noncomputable def split : SplitData 120823 where
  t0 := Elkies28.K28R056.datum174.translatedRoot
  t1 := Elkies28.K28R056.datum175.translatedRoot
  t2 := Elkies28.K28R056.datum176.translatedRoot
  exponent := Elkies28.K28R056.datum174.exponent
  root0 := Elkies28.K28R056.datum174.root
  root1 := Elkies28.K28R056.datum175.root
  root2 := Elkies28.K28R056.datum176.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135536)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11391, by decide⟩ ⟨11392, by decide⟩ ⟨11393, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135536) = [(11391, 2), (11392, 2), (11393, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum174 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum175 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum176 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R056.datum174 (mem056 Elkies28.K28R056.datum174 hm0) ⟨11391, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R056.datum175 (mem056 Elkies28.K28R056.datum175 hm1) ⟨11392, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R056.datum176 (mem056 Elkies28.K28R056.datum176 hm2) ⟨11393, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135536

namespace Row135537
local instance : Fact (Nat.Prime 120899) := ⟨Elkies28.K28R056.datum181.prime⟩
noncomputable def split : SplitData 120899 where
  t0 := Elkies28.K28R056.datum181.translatedRoot
  t1 := Elkies28.K28R056.datum182.translatedRoot
  t2 := Elkies28.K28R056.datum183.translatedRoot
  exponent := Elkies28.K28R056.datum181.exponent
  root0 := Elkies28.K28R056.datum181.root
  root1 := Elkies28.K28R056.datum182.root
  root2 := Elkies28.K28R056.datum183.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135537)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11398, by decide⟩ ⟨11399, by decide⟩ ⟨11400, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135537) = [(11398, 2), (11399, 2), (11400, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum181 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum182 ∈ Elkies28.K28C056.rawData := by simp [Elkies28.K28C056.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum183 ∈ Elkies28.K28C057.rawData := by simp [Elkies28.K28C057.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R056.datum181 (mem056 Elkies28.K28R056.datum181 hm0) ⟨11398, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R056.datum182 (mem056 Elkies28.K28R056.datum182 hm1) ⟨11399, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R056.datum183 (mem057 Elkies28.K28R056.datum183 hm2) ⟨11400, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135537

namespace Row135538
local instance : Fact (Nat.Prime 120919) := ⟨Elkies28.K28R056.datum186.prime⟩
noncomputable def split : SplitData 120919 where
  t0 := Elkies28.K28R056.datum186.translatedRoot
  t1 := Elkies28.K28R056.datum187.translatedRoot
  t2 := Elkies28.K28R056.datum188.translatedRoot
  exponent := Elkies28.K28R056.datum186.exponent
  root0 := Elkies28.K28R056.datum186.root
  root1 := Elkies28.K28R056.datum187.root
  root2 := Elkies28.K28R056.datum188.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135538)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11403, by decide⟩ ⟨11404, by decide⟩ ⟨11405, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135538) = [(11403, 2), (11404, 2), (11405, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum186 ∈ Elkies28.K28C057.rawData := by simp [Elkies28.K28C057.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum187 ∈ Elkies28.K28C057.rawData := by simp [Elkies28.K28C057.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum188 ∈ Elkies28.K28C057.rawData := by simp [Elkies28.K28C057.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R056.datum186 (mem057 Elkies28.K28R056.datum186 hm0) ⟨11403, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R056.datum187 (mem057 Elkies28.K28R056.datum187 hm1) ⟨11404, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R056.datum188 (mem057 Elkies28.K28R056.datum188 hm2) ⟨11405, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135538

namespace Row135539
local instance : Fact (Nat.Prime 121007) := ⟨Elkies28.K28R056.datum194.prime⟩
noncomputable def split : SplitData 121007 where
  t0 := Elkies28.K28R056.datum194.translatedRoot
  t1 := Elkies28.K28R056.datum195.translatedRoot
  t2 := Elkies28.K28R056.datum196.translatedRoot
  exponent := Elkies28.K28R056.datum194.exponent
  root0 := Elkies28.K28R056.datum194.root
  root1 := Elkies28.K28R056.datum195.root
  root2 := Elkies28.K28R056.datum196.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135539)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11411, by decide⟩ ⟨11412, by decide⟩ ⟨11413, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135539) = [(11411, 2), (11412, 2), (11413, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum194 ∈ Elkies28.K28C057.rawData := by simp [Elkies28.K28C057.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum195 ∈ Elkies28.K28C057.rawData := by simp [Elkies28.K28C057.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum196 ∈ Elkies28.K28C057.rawData := by simp [Elkies28.K28C057.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R056.datum194 (mem057 Elkies28.K28R056.datum194 hm0) ⟨11411, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R056.datum195 (mem057 Elkies28.K28R056.datum195 hm1) ⟨11412, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R056.datum196 (mem057 Elkies28.K28R056.datum196 hm2) ⟨11413, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135539

namespace Row135540
local instance : Fact (Nat.Prime 121081) := ⟨Elkies28.K28R057.datum001.prime⟩
noncomputable def split : SplitData 121081 where
  t0 := Elkies28.K28R057.datum001.translatedRoot
  t1 := Elkies28.K28R057.datum002.translatedRoot
  t2 := Elkies28.K28R057.datum003.translatedRoot
  exponent := Elkies28.K28R057.datum001.exponent
  root0 := Elkies28.K28R057.datum001.root
  root1 := Elkies28.K28R057.datum002.root
  root2 := Elkies28.K28R057.datum003.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135540)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11418, by decide⟩ ⟨11419, by decide⟩ ⟨11420, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135540) = [(11418, 2), (11419, 2), (11420, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum001 ∈ Elkies28.K28C057.rawData := by simp [Elkies28.K28C057.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum002 ∈ Elkies28.K28C057.rawData := by simp [Elkies28.K28C057.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum003 ∈ Elkies28.K28C057.rawData := by simp [Elkies28.K28C057.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R057.datum001 (mem057 Elkies28.K28R057.datum001 hm0) ⟨11418, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R057.datum002 (mem057 Elkies28.K28R057.datum002 hm1) ⟨11419, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R057.datum003 (mem057 Elkies28.K28R057.datum003 hm2) ⟨11420, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135540

namespace Row135541
local instance : Fact (Nat.Prime 121123) := ⟨Elkies28.K28R057.datum004.prime⟩
noncomputable def split : SplitData 121123 where
  t0 := Elkies28.K28R057.datum004.translatedRoot
  t1 := Elkies28.K28R057.datum005.translatedRoot
  t2 := Elkies28.K28R057.datum006.translatedRoot
  exponent := Elkies28.K28R057.datum004.exponent
  root0 := Elkies28.K28R057.datum004.root
  root1 := Elkies28.K28R057.datum005.root
  root2 := Elkies28.K28R057.datum006.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135541)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11421, by decide⟩ ⟨11422, by decide⟩ ⟨11423, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135541) = [(11421, 2), (11422, 2), (11423, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum004 ∈ Elkies28.K28C057.rawData := by simp [Elkies28.K28C057.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum005 ∈ Elkies28.K28C057.rawData := by simp [Elkies28.K28C057.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum006 ∈ Elkies28.K28C057.rawData := by simp [Elkies28.K28C057.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R057.datum004 (mem057 Elkies28.K28R057.datum004 hm0) ⟨11421, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R057.datum005 (mem057 Elkies28.K28R057.datum005 hm1) ⟨11422, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R057.datum006 (mem057 Elkies28.K28R057.datum006 hm2) ⟨11423, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135541

namespace Row135542
local instance : Fact (Nat.Prime 121181) := ⟨Elkies28.K28R057.datum009.prime⟩
noncomputable def split : SplitData 121181 where
  t0 := Elkies28.K28R057.datum009.translatedRoot
  t1 := Elkies28.K28R057.datum010.translatedRoot
  t2 := Elkies28.K28R057.datum011.translatedRoot
  exponent := Elkies28.K28R057.datum009.exponent
  root0 := Elkies28.K28R057.datum009.root
  root1 := Elkies28.K28R057.datum010.root
  root2 := Elkies28.K28R057.datum011.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135542)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11426, by decide⟩ ⟨11427, by decide⟩ ⟨11428, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135542) = [(11426, 2), (11427, 2), (11428, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum009 ∈ Elkies28.K28C057.rawData := by simp [Elkies28.K28C057.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum010 ∈ Elkies28.K28C057.rawData := by simp [Elkies28.K28C057.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum011 ∈ Elkies28.K28C057.rawData := by simp [Elkies28.K28C057.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R057.datum009 (mem057 Elkies28.K28R057.datum009 hm0) ⟨11426, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R057.datum010 (mem057 Elkies28.K28R057.datum010 hm1) ⟨11427, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R057.datum011 (mem057 Elkies28.K28R057.datum011 hm2) ⟨11428, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135542

namespace Row135543
local instance : Fact (Nat.Prime 121343) := ⟨Elkies28.K28R057.datum019.prime⟩
noncomputable def split : SplitData 121343 where
  t0 := Elkies28.K28R057.datum019.translatedRoot
  t1 := Elkies28.K28R057.datum020.translatedRoot
  t2 := Elkies28.K28R057.datum021.translatedRoot
  exponent := Elkies28.K28R057.datum019.exponent
  root0 := Elkies28.K28R057.datum019.root
  root1 := Elkies28.K28R057.datum020.root
  root2 := Elkies28.K28R057.datum021.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135543)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11436, by decide⟩ ⟨11437, by decide⟩ ⟨11438, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135543) = [(11436, 2), (11437, 2), (11438, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum019 ∈ Elkies28.K28C057.rawData := by simp [Elkies28.K28C057.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum020 ∈ Elkies28.K28C057.rawData := by simp [Elkies28.K28C057.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum021 ∈ Elkies28.K28C057.rawData := by simp [Elkies28.K28C057.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R057.datum019 (mem057 Elkies28.K28R057.datum019 hm0) ⟨11436, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R057.datum020 (mem057 Elkies28.K28R057.datum020 hm1) ⟨11437, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R057.datum021 (mem057 Elkies28.K28R057.datum021 hm2) ⟨11438, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135543

namespace Row135544
local instance : Fact (Nat.Prime 121579) := ⟨Elkies28.K28R057.datum039.prime⟩
noncomputable def split : SplitData 121579 where
  t0 := Elkies28.K28R057.datum039.translatedRoot
  t1 := Elkies28.K28R057.datum040.translatedRoot
  t2 := Elkies28.K28R057.datum041.translatedRoot
  exponent := Elkies28.K28R057.datum039.exponent
  root0 := Elkies28.K28R057.datum039.root
  root1 := Elkies28.K28R057.datum040.root
  root2 := Elkies28.K28R057.datum041.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135544)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11456, by decide⟩ ⟨11457, by decide⟩ ⟨11458, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135544) = [(11456, 2), (11457, 2), (11458, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum039 ∈ Elkies28.K28C057.rawData := by simp [Elkies28.K28C057.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum040 ∈ Elkies28.K28C057.rawData := by simp [Elkies28.K28C057.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum041 ∈ Elkies28.K28C057.rawData := by simp [Elkies28.K28C057.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R057.datum039 (mem057 Elkies28.K28R057.datum039 hm0) ⟨11456, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R057.datum040 (mem057 Elkies28.K28R057.datum040 hm1) ⟨11457, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R057.datum041 (mem057 Elkies28.K28R057.datum041 hm2) ⟨11458, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135544

namespace Row135545
local instance : Fact (Nat.Prime 121591) := ⟨Elkies28.K28R057.datum042.prime⟩
noncomputable def split : SplitData 121591 where
  t0 := Elkies28.K28R057.datum042.translatedRoot
  t1 := Elkies28.K28R057.datum043.translatedRoot
  t2 := Elkies28.K28R057.datum044.translatedRoot
  exponent := Elkies28.K28R057.datum042.exponent
  root0 := Elkies28.K28R057.datum042.root
  root1 := Elkies28.K28R057.datum043.root
  root2 := Elkies28.K28R057.datum044.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135545)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11459, by decide⟩ ⟨11460, by decide⟩ ⟨11461, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135545) = [(11459, 2), (11460, 2), (11461, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum042 ∈ Elkies28.K28C057.rawData := by simp [Elkies28.K28C057.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum043 ∈ Elkies28.K28C057.rawData := by simp [Elkies28.K28C057.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum044 ∈ Elkies28.K28C057.rawData := by simp [Elkies28.K28C057.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R057.datum042 (mem057 Elkies28.K28R057.datum042 hm0) ⟨11459, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R057.datum043 (mem057 Elkies28.K28R057.datum043 hm1) ⟨11460, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R057.datum044 (mem057 Elkies28.K28R057.datum044 hm2) ⟨11461, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135545

namespace Row135546
local instance : Fact (Nat.Prime 121633) := ⟨Elkies28.K28R057.datum048.prime⟩
noncomputable def split : SplitData 121633 where
  t0 := Elkies28.K28R057.datum048.translatedRoot
  t1 := Elkies28.K28R057.datum049.translatedRoot
  t2 := Elkies28.K28R057.datum050.translatedRoot
  exponent := Elkies28.K28R057.datum048.exponent
  root0 := Elkies28.K28R057.datum048.root
  root1 := Elkies28.K28R057.datum049.root
  root2 := Elkies28.K28R057.datum050.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135546)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11465, by decide⟩ ⟨11466, by decide⟩ ⟨11467, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135546) = [(11465, 2), (11466, 2), (11467, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum048 ∈ Elkies28.K28C057.rawData := by simp [Elkies28.K28C057.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum049 ∈ Elkies28.K28C057.rawData := by simp [Elkies28.K28C057.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum050 ∈ Elkies28.K28C057.rawData := by simp [Elkies28.K28C057.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R057.datum048 (mem057 Elkies28.K28R057.datum048 hm0) ⟨11465, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R057.datum049 (mem057 Elkies28.K28R057.datum049 hm1) ⟨11466, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R057.datum050 (mem057 Elkies28.K28R057.datum050 hm2) ⟨11467, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135546

namespace Row135547
local instance : Fact (Nat.Prime 121721) := ⟨Elkies28.K28R057.datum055.prime⟩
noncomputable def split : SplitData 121721 where
  t0 := Elkies28.K28R057.datum055.translatedRoot
  t1 := Elkies28.K28R057.datum056.translatedRoot
  t2 := Elkies28.K28R057.datum057.translatedRoot
  exponent := Elkies28.K28R057.datum055.exponent
  root0 := Elkies28.K28R057.datum055.root
  root1 := Elkies28.K28R057.datum056.root
  root2 := Elkies28.K28R057.datum057.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135547)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11472, by decide⟩ ⟨11473, by decide⟩ ⟨11474, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135547) = [(11472, 2), (11473, 2), (11474, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum055 ∈ Elkies28.K28C057.rawData := by simp [Elkies28.K28C057.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum056 ∈ Elkies28.K28C057.rawData := by simp [Elkies28.K28C057.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum057 ∈ Elkies28.K28C057.rawData := by simp [Elkies28.K28C057.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R057.datum055 (mem057 Elkies28.K28R057.datum055 hm0) ⟨11472, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R057.datum056 (mem057 Elkies28.K28R057.datum056 hm1) ⟨11473, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R057.datum057 (mem057 Elkies28.K28R057.datum057 hm2) ⟨11474, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135547

def part000 : List (Fin 149155) := [rowFin 135448, rowFin 135449, rowFin 135450, rowFin 135451, rowFin 135452, rowFin 135453, rowFin 135454, rowFin 135455, rowFin 135456, rowFin 135457]

def part001 : List (Fin 149155) := [rowFin 135458, rowFin 135459, rowFin 135460, rowFin 135461, rowFin 135462, rowFin 135463, rowFin 135464, rowFin 135465, rowFin 135466, rowFin 135467]

def part002 : List (Fin 149155) := [rowFin 135468, rowFin 135469, rowFin 135470, rowFin 135471, rowFin 135472, rowFin 135473, rowFin 135474, rowFin 135475, rowFin 135476, rowFin 135477]

def part003 : List (Fin 149155) := [rowFin 135478, rowFin 135479, rowFin 135480, rowFin 135481, rowFin 135482, rowFin 135483, rowFin 135484, rowFin 135485, rowFin 135486, rowFin 135487]

def part004 : List (Fin 149155) := [rowFin 135488, rowFin 135489, rowFin 135490, rowFin 135491, rowFin 135492, rowFin 135493, rowFin 135494, rowFin 135495, rowFin 135496, rowFin 135497]

def part005 : List (Fin 149155) := [rowFin 135498, rowFin 135499, rowFin 135500, rowFin 135501, rowFin 135502, rowFin 135503, rowFin 135504, rowFin 135505, rowFin 135506, rowFin 135507]

def part006 : List (Fin 149155) := [rowFin 135508, rowFin 135509, rowFin 135510, rowFin 135511, rowFin 135512, rowFin 135513, rowFin 135514, rowFin 135515, rowFin 135516, rowFin 135517]

def part007 : List (Fin 149155) := [rowFin 135518, rowFin 135519, rowFin 135520, rowFin 135521, rowFin 135522, rowFin 135523, rowFin 135524, rowFin 135525, rowFin 135526, rowFin 135527]

def part008 : List (Fin 149155) := [rowFin 135528, rowFin 135529, rowFin 135530, rowFin 135531, rowFin 135532, rowFin 135533, rowFin 135534, rowFin 135535, rowFin 135536, rowFin 135537]

def part009 : List (Fin 149155) := [rowFin 135538, rowFin 135539, rowFin 135540, rowFin 135541, rowFin 135542, rowFin 135543, rowFin 135544, rowFin 135545, rowFin 135546, rowFin 135547]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135448.done (And.intro Row135449.done (And.intro Row135450.done (And.intro Row135451.done (And.intro Row135452.done (And.intro Row135453.done (And.intro Row135454.done (And.intro Row135455.done (And.intro Row135456.done (Row135457.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135458.done (And.intro Row135459.done (And.intro Row135460.done (And.intro Row135461.done (And.intro Row135462.done (And.intro Row135463.done (And.intro Row135464.done (And.intro Row135465.done (And.intro Row135466.done (Row135467.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135468.done (And.intro Row135469.done (And.intro Row135470.done (And.intro Row135471.done (And.intro Row135472.done (And.intro Row135473.done (And.intro Row135474.done (And.intro Row135475.done (And.intro Row135476.done (Row135477.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135478.done (And.intro Row135479.done (And.intro Row135480.done (And.intro Row135481.done (And.intro Row135482.done (And.intro Row135483.done (And.intro Row135484.done (And.intro Row135485.done (And.intro Row135486.done (Row135487.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135488.done (And.intro Row135489.done (And.intro Row135490.done (And.intro Row135491.done (And.intro Row135492.done (And.intro Row135493.done (And.intro Row135494.done (And.intro Row135495.done (And.intro Row135496.done (Row135497.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135498.done (And.intro Row135499.done (And.intro Row135500.done (And.intro Row135501.done (And.intro Row135502.done (And.intro Row135503.done (And.intro Row135504.done (And.intro Row135505.done (And.intro Row135506.done (Row135507.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135508.done (And.intro Row135509.done (And.intro Row135510.done (And.intro Row135511.done (And.intro Row135512.done (And.intro Row135513.done (And.intro Row135514.done (And.intro Row135515.done (And.intro Row135516.done (Row135517.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135518.done (And.intro Row135519.done (And.intro Row135520.done (And.intro Row135521.done (And.intro Row135522.done (And.intro Row135523.done (And.intro Row135524.done (And.intro Row135525.done (And.intro Row135526.done (Row135527.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135528.done (And.intro Row135529.done (And.intro Row135530.done (And.intro Row135531.done (And.intro Row135532.done (And.intro Row135533.done (And.intro Row135534.done (And.intro Row135535.done (And.intro Row135536.done (Row135537.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135538.done (And.intro Row135539.done (And.intro Row135540.done (And.intro Row135541.done (And.intro Row135542.done (And.intro Row135543.done (And.intro Row135544.done (And.intro Row135545.done (And.intro Row135546.done (Row135547.done)))))))))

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
end Elkies28.ScalarShards.G019
