import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28R057
import roots.K28R058
import roots.K28R059
import roots.K28R060

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G020
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem057 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C057.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N007.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))

private lemma mem058 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C058.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N007.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))

private lemma mem059 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C059.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N007.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))

private lemma mem060 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C060.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N007.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))

namespace Row135548
local instance : Fact (Nat.Prime 121727) := ⟨Elkies28.K28R057.datum058.prime⟩
noncomputable def split : SplitData 121727 where
  t0 := Elkies28.K28R057.datum058.translatedRoot
  t1 := Elkies28.K28R057.datum059.translatedRoot
  t2 := Elkies28.K28R057.datum060.translatedRoot
  exponent := Elkies28.K28R057.datum058.exponent
  root0 := Elkies28.K28R057.datum058.root
  root1 := Elkies28.K28R057.datum059.root
  root2 := Elkies28.K28R057.datum060.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135548)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11475, by decide⟩ ⟨11476, by decide⟩ ⟨11477, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135548) = [(11475, 2), (11476, 2), (11477, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum058 ∈ Elkies28.K28C057.rawData := by simp [Elkies28.K28C057.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum059 ∈ Elkies28.K28C057.rawData := by simp [Elkies28.K28C057.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum060 ∈ Elkies28.K28C057.rawData := by simp [Elkies28.K28C057.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R057.datum058 (mem057 Elkies28.K28R057.datum058 hm0) ⟨11475, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R057.datum059 (mem057 Elkies28.K28R057.datum059 hm1) ⟨11476, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R057.datum060 (mem057 Elkies28.K28R057.datum060 hm2) ⟨11477, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135548

namespace Row135549
local instance : Fact (Nat.Prime 121843) := ⟨Elkies28.K28R057.datum062.prime⟩
noncomputable def split : SplitData 121843 where
  t0 := Elkies28.K28R057.datum062.translatedRoot
  t1 := Elkies28.K28R057.datum063.translatedRoot
  t2 := Elkies28.K28R057.datum064.translatedRoot
  exponent := Elkies28.K28R057.datum062.exponent
  root0 := Elkies28.K28R057.datum062.root
  root1 := Elkies28.K28R057.datum063.root
  root2 := Elkies28.K28R057.datum064.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135549)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11479, by decide⟩ ⟨11480, by decide⟩ ⟨11481, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135549) = [(11479, 2), (11480, 2), (11481, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum062 ∈ Elkies28.K28C057.rawData := by simp [Elkies28.K28C057.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum063 ∈ Elkies28.K28C057.rawData := by simp [Elkies28.K28C057.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum064 ∈ Elkies28.K28C057.rawData := by simp [Elkies28.K28C057.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R057.datum062 (mem057 Elkies28.K28R057.datum062 hm0) ⟨11479, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R057.datum063 (mem057 Elkies28.K28R057.datum063 hm1) ⟨11480, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R057.datum064 (mem057 Elkies28.K28R057.datum064 hm2) ⟨11481, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135549

namespace Row135550
local instance : Fact (Nat.Prime 121949) := ⟨Elkies28.K28R057.datum072.prime⟩
noncomputable def split : SplitData 121949 where
  t0 := Elkies28.K28R057.datum072.translatedRoot
  t1 := Elkies28.K28R057.datum073.translatedRoot
  t2 := Elkies28.K28R057.datum074.translatedRoot
  exponent := Elkies28.K28R057.datum072.exponent
  root0 := Elkies28.K28R057.datum072.root
  root1 := Elkies28.K28R057.datum073.root
  root2 := Elkies28.K28R057.datum074.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135550)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11489, by decide⟩ ⟨11490, by decide⟩ ⟨11491, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135550) = [(11489, 2), (11490, 2), (11491, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum072 ∈ Elkies28.K28C057.rawData := by simp [Elkies28.K28C057.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum073 ∈ Elkies28.K28C057.rawData := by simp [Elkies28.K28C057.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum074 ∈ Elkies28.K28C057.rawData := by simp [Elkies28.K28C057.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R057.datum072 (mem057 Elkies28.K28R057.datum072 hm0) ⟨11489, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R057.datum073 (mem057 Elkies28.K28R057.datum073 hm1) ⟨11490, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R057.datum074 (mem057 Elkies28.K28R057.datum074 hm2) ⟨11491, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135550

namespace Row135551
local instance : Fact (Nat.Prime 122051) := ⟨Elkies28.K28R057.datum082.prime⟩
noncomputable def split : SplitData 122051 where
  t0 := Elkies28.K28R057.datum082.translatedRoot
  t1 := Elkies28.K28R057.datum083.translatedRoot
  t2 := Elkies28.K28R057.datum084.translatedRoot
  exponent := Elkies28.K28R057.datum082.exponent
  root0 := Elkies28.K28R057.datum082.root
  root1 := Elkies28.K28R057.datum083.root
  root2 := Elkies28.K28R057.datum084.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135551)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11499, by decide⟩ ⟨11500, by decide⟩ ⟨11501, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135551) = [(11499, 2), (11500, 2), (11501, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum082 ∈ Elkies28.K28C057.rawData := by simp [Elkies28.K28C057.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum083 ∈ Elkies28.K28C057.rawData := by simp [Elkies28.K28C057.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum084 ∈ Elkies28.K28C057.rawData := by simp [Elkies28.K28C057.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R057.datum082 (mem057 Elkies28.K28R057.datum082 hm0) ⟨11499, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R057.datum083 (mem057 Elkies28.K28R057.datum083 hm1) ⟨11500, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R057.datum084 (mem057 Elkies28.K28R057.datum084 hm2) ⟨11501, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135551

namespace Row135552
local instance : Fact (Nat.Prime 122069) := ⟨Elkies28.K28R057.datum085.prime⟩
noncomputable def split : SplitData 122069 where
  t0 := Elkies28.K28R057.datum085.translatedRoot
  t1 := Elkies28.K28R057.datum086.translatedRoot
  t2 := Elkies28.K28R057.datum087.translatedRoot
  exponent := Elkies28.K28R057.datum085.exponent
  root0 := Elkies28.K28R057.datum085.root
  root1 := Elkies28.K28R057.datum086.root
  root2 := Elkies28.K28R057.datum087.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135552)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11502, by decide⟩ ⟨11503, by decide⟩ ⟨11504, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135552) = [(11502, 2), (11503, 2), (11504, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum085 ∈ Elkies28.K28C057.rawData := by simp [Elkies28.K28C057.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum086 ∈ Elkies28.K28C057.rawData := by simp [Elkies28.K28C057.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum087 ∈ Elkies28.K28C057.rawData := by simp [Elkies28.K28C057.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R057.datum085 (mem057 Elkies28.K28R057.datum085 hm0) ⟨11502, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R057.datum086 (mem057 Elkies28.K28R057.datum086 hm1) ⟨11503, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R057.datum087 (mem057 Elkies28.K28R057.datum087 hm2) ⟨11504, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135552

namespace Row135553
local instance : Fact (Nat.Prime 122149) := ⟨Elkies28.K28R057.datum089.prime⟩
noncomputable def split : SplitData 122149 where
  t0 := Elkies28.K28R057.datum089.translatedRoot
  t1 := Elkies28.K28R057.datum090.translatedRoot
  t2 := Elkies28.K28R057.datum091.translatedRoot
  exponent := Elkies28.K28R057.datum089.exponent
  root0 := Elkies28.K28R057.datum089.root
  root1 := Elkies28.K28R057.datum090.root
  root2 := Elkies28.K28R057.datum091.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135553)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11506, by decide⟩ ⟨11507, by decide⟩ ⟨11508, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135553) = [(11506, 2), (11507, 2), (11508, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum089 ∈ Elkies28.K28C057.rawData := by simp [Elkies28.K28C057.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum090 ∈ Elkies28.K28C057.rawData := by simp [Elkies28.K28C057.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum091 ∈ Elkies28.K28C057.rawData := by simp [Elkies28.K28C057.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R057.datum089 (mem057 Elkies28.K28R057.datum089 hm0) ⟨11506, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R057.datum090 (mem057 Elkies28.K28R057.datum090 hm1) ⟨11507, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R057.datum091 (mem057 Elkies28.K28R057.datum091 hm2) ⟨11508, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135553

namespace Row135554
local instance : Fact (Nat.Prime 122231) := ⟨Elkies28.K28R057.datum096.prime⟩
noncomputable def split : SplitData 122231 where
  t0 := Elkies28.K28R057.datum096.translatedRoot
  t1 := Elkies28.K28R057.datum097.translatedRoot
  t2 := Elkies28.K28R057.datum098.translatedRoot
  exponent := Elkies28.K28R057.datum096.exponent
  root0 := Elkies28.K28R057.datum096.root
  root1 := Elkies28.K28R057.datum097.root
  root2 := Elkies28.K28R057.datum098.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135554)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11513, by decide⟩ ⟨11514, by decide⟩ ⟨11515, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135554) = [(11513, 2), (11514, 2), (11515, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum096 ∈ Elkies28.K28C057.rawData := by simp [Elkies28.K28C057.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum097 ∈ Elkies28.K28C057.rawData := by simp [Elkies28.K28C057.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum098 ∈ Elkies28.K28C057.rawData := by simp [Elkies28.K28C057.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R057.datum096 (mem057 Elkies28.K28R057.datum096 hm0) ⟨11513, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R057.datum097 (mem057 Elkies28.K28R057.datum097 hm1) ⟨11514, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R057.datum098 (mem057 Elkies28.K28R057.datum098 hm2) ⟨11515, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135554

namespace Row135555
local instance : Fact (Nat.Prime 122263) := ⟨Elkies28.K28R057.datum100.prime⟩
noncomputable def split : SplitData 122263 where
  t0 := Elkies28.K28R057.datum100.translatedRoot
  t1 := Elkies28.K28R057.datum101.translatedRoot
  t2 := Elkies28.K28R057.datum102.translatedRoot
  exponent := Elkies28.K28R057.datum100.exponent
  root0 := Elkies28.K28R057.datum100.root
  root1 := Elkies28.K28R057.datum101.root
  root2 := Elkies28.K28R057.datum102.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135555)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11517, by decide⟩ ⟨11518, by decide⟩ ⟨11519, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135555) = [(11517, 2), (11518, 2), (11519, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum100 ∈ Elkies28.K28C057.rawData := by simp [Elkies28.K28C057.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum101 ∈ Elkies28.K28C057.rawData := by simp [Elkies28.K28C057.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum102 ∈ Elkies28.K28C057.rawData := by simp [Elkies28.K28C057.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R057.datum100 (mem057 Elkies28.K28R057.datum100 hm0) ⟨11517, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R057.datum101 (mem057 Elkies28.K28R057.datum101 hm1) ⟨11518, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R057.datum102 (mem057 Elkies28.K28R057.datum102 hm2) ⟨11519, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135555

namespace Row135556
local instance : Fact (Nat.Prime 122527) := ⟨Elkies28.K28R057.datum123.prime⟩
noncomputable def split : SplitData 122527 where
  t0 := Elkies28.K28R057.datum123.translatedRoot
  t1 := Elkies28.K28R057.datum124.translatedRoot
  t2 := Elkies28.K28R057.datum125.translatedRoot
  exponent := Elkies28.K28R057.datum123.exponent
  root0 := Elkies28.K28R057.datum123.root
  root1 := Elkies28.K28R057.datum124.root
  root2 := Elkies28.K28R057.datum125.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135556)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11540, by decide⟩ ⟨11541, by decide⟩ ⟨11542, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135556) = [(11540, 2), (11541, 2), (11542, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum123 ∈ Elkies28.K28C057.rawData := by simp [Elkies28.K28C057.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum124 ∈ Elkies28.K28C057.rawData := by simp [Elkies28.K28C057.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum125 ∈ Elkies28.K28C057.rawData := by simp [Elkies28.K28C057.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R057.datum123 (mem057 Elkies28.K28R057.datum123 hm0) ⟨11540, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R057.datum124 (mem057 Elkies28.K28R057.datum124 hm1) ⟨11541, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R057.datum125 (mem057 Elkies28.K28R057.datum125 hm2) ⟨11542, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135556

namespace Row135557
local instance : Fact (Nat.Prime 122653) := ⟨Elkies28.K28R057.datum131.prime⟩
noncomputable def split : SplitData 122653 where
  t0 := Elkies28.K28R057.datum131.translatedRoot
  t1 := Elkies28.K28R057.datum132.translatedRoot
  t2 := Elkies28.K28R057.datum133.translatedRoot
  exponent := Elkies28.K28R057.datum131.exponent
  root0 := Elkies28.K28R057.datum131.root
  root1 := Elkies28.K28R057.datum132.root
  root2 := Elkies28.K28R057.datum133.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135557)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11548, by decide⟩ ⟨11549, by decide⟩ ⟨11550, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135557) = [(11548, 2), (11549, 2), (11550, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum131 ∈ Elkies28.K28C057.rawData := by simp [Elkies28.K28C057.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum132 ∈ Elkies28.K28C057.rawData := by simp [Elkies28.K28C057.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum133 ∈ Elkies28.K28C057.rawData := by simp [Elkies28.K28C057.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R057.datum131 (mem057 Elkies28.K28R057.datum131 hm0) ⟨11548, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R057.datum132 (mem057 Elkies28.K28R057.datum132 hm1) ⟨11549, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R057.datum133 (mem057 Elkies28.K28R057.datum133 hm2) ⟨11550, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135557

namespace Row135558
local instance : Fact (Nat.Prime 122663) := ⟨Elkies28.K28R057.datum134.prime⟩
noncomputable def split : SplitData 122663 where
  t0 := Elkies28.K28R057.datum134.translatedRoot
  t1 := Elkies28.K28R057.datum135.translatedRoot
  t2 := Elkies28.K28R057.datum136.translatedRoot
  exponent := Elkies28.K28R057.datum134.exponent
  root0 := Elkies28.K28R057.datum134.root
  root1 := Elkies28.K28R057.datum135.root
  root2 := Elkies28.K28R057.datum136.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135558)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11551, by decide⟩ ⟨11552, by decide⟩ ⟨11553, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135558) = [(11551, 2), (11552, 2), (11553, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum134 ∈ Elkies28.K28C057.rawData := by simp [Elkies28.K28C057.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum135 ∈ Elkies28.K28C057.rawData := by simp [Elkies28.K28C057.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum136 ∈ Elkies28.K28C057.rawData := by simp [Elkies28.K28C057.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R057.datum134 (mem057 Elkies28.K28R057.datum134 hm0) ⟨11551, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R057.datum135 (mem057 Elkies28.K28R057.datum135 hm1) ⟨11552, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R057.datum136 (mem057 Elkies28.K28R057.datum136 hm2) ⟨11553, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135558

namespace Row135559
local instance : Fact (Nat.Prime 122701) := ⟨Elkies28.K28R057.datum138.prime⟩
noncomputable def split : SplitData 122701 where
  t0 := Elkies28.K28R057.datum138.translatedRoot
  t1 := Elkies28.K28R057.datum139.translatedRoot
  t2 := Elkies28.K28R057.datum140.translatedRoot
  exponent := Elkies28.K28R057.datum138.exponent
  root0 := Elkies28.K28R057.datum138.root
  root1 := Elkies28.K28R057.datum139.root
  root2 := Elkies28.K28R057.datum140.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135559)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11555, by decide⟩ ⟨11556, by decide⟩ ⟨11557, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135559) = [(11555, 2), (11556, 2), (11557, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum138 ∈ Elkies28.K28C057.rawData := by simp [Elkies28.K28C057.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum139 ∈ Elkies28.K28C057.rawData := by simp [Elkies28.K28C057.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum140 ∈ Elkies28.K28C057.rawData := by simp [Elkies28.K28C057.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R057.datum138 (mem057 Elkies28.K28R057.datum138 hm0) ⟨11555, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R057.datum139 (mem057 Elkies28.K28R057.datum139 hm1) ⟨11556, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R057.datum140 (mem057 Elkies28.K28R057.datum140 hm2) ⟨11557, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135559

namespace Row135560
local instance : Fact (Nat.Prime 122719) := ⟨Elkies28.K28R057.datum141.prime⟩
noncomputable def split : SplitData 122719 where
  t0 := Elkies28.K28R057.datum141.translatedRoot
  t1 := Elkies28.K28R057.datum142.translatedRoot
  t2 := Elkies28.K28R057.datum143.translatedRoot
  exponent := Elkies28.K28R057.datum141.exponent
  root0 := Elkies28.K28R057.datum141.root
  root1 := Elkies28.K28R057.datum142.root
  root2 := Elkies28.K28R057.datum143.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135560)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11558, by decide⟩ ⟨11559, by decide⟩ ⟨11560, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135560) = [(11558, 2), (11559, 2), (11560, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum141 ∈ Elkies28.K28C057.rawData := by simp [Elkies28.K28C057.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum142 ∈ Elkies28.K28C057.rawData := by simp [Elkies28.K28C057.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum143 ∈ Elkies28.K28C057.rawData := by simp [Elkies28.K28C057.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R057.datum141 (mem057 Elkies28.K28R057.datum141 hm0) ⟨11558, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R057.datum142 (mem057 Elkies28.K28R057.datum142 hm1) ⟨11559, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R057.datum143 (mem057 Elkies28.K28R057.datum143 hm2) ⟨11560, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135560

namespace Row135561
local instance : Fact (Nat.Prime 122867) := ⟨Elkies28.K28R057.datum152.prime⟩
noncomputable def split : SplitData 122867 where
  t0 := Elkies28.K28R057.datum152.translatedRoot
  t1 := Elkies28.K28R057.datum153.translatedRoot
  t2 := Elkies28.K28R057.datum154.translatedRoot
  exponent := Elkies28.K28R057.datum152.exponent
  root0 := Elkies28.K28R057.datum152.root
  root1 := Elkies28.K28R057.datum153.root
  root2 := Elkies28.K28R057.datum154.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135561)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11569, by decide⟩ ⟨11570, by decide⟩ ⟨11571, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135561) = [(11569, 2), (11570, 2), (11571, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum152 ∈ Elkies28.K28C057.rawData := by simp [Elkies28.K28C057.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum153 ∈ Elkies28.K28C057.rawData := by simp [Elkies28.K28C057.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum154 ∈ Elkies28.K28C057.rawData := by simp [Elkies28.K28C057.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R057.datum152 (mem057 Elkies28.K28R057.datum152 hm0) ⟨11569, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R057.datum153 (mem057 Elkies28.K28R057.datum153 hm1) ⟨11570, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R057.datum154 (mem057 Elkies28.K28R057.datum154 hm2) ⟨11571, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135561

namespace Row135562
local instance : Fact (Nat.Prime 122891) := ⟨Elkies28.K28R057.datum156.prime⟩
noncomputable def split : SplitData 122891 where
  t0 := Elkies28.K28R057.datum156.translatedRoot
  t1 := Elkies28.K28R057.datum157.translatedRoot
  t2 := Elkies28.K28R057.datum158.translatedRoot
  exponent := Elkies28.K28R057.datum156.exponent
  root0 := Elkies28.K28R057.datum156.root
  root1 := Elkies28.K28R057.datum157.root
  root2 := Elkies28.K28R057.datum158.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135562)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11573, by decide⟩ ⟨11574, by decide⟩ ⟨11575, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135562) = [(11573, 2), (11574, 2), (11575, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum156 ∈ Elkies28.K28C057.rawData := by simp [Elkies28.K28C057.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum157 ∈ Elkies28.K28C057.rawData := by simp [Elkies28.K28C057.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum158 ∈ Elkies28.K28C057.rawData := by simp [Elkies28.K28C057.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R057.datum156 (mem057 Elkies28.K28R057.datum156 hm0) ⟨11573, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R057.datum157 (mem057 Elkies28.K28R057.datum157 hm1) ⟨11574, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R057.datum158 (mem057 Elkies28.K28R057.datum158 hm2) ⟨11575, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135562

namespace Row135563
local instance : Fact (Nat.Prime 122957) := ⟨Elkies28.K28R057.datum162.prime⟩
noncomputable def split : SplitData 122957 where
  t0 := Elkies28.K28R057.datum162.translatedRoot
  t1 := Elkies28.K28R057.datum163.translatedRoot
  t2 := Elkies28.K28R057.datum164.translatedRoot
  exponent := Elkies28.K28R057.datum162.exponent
  root0 := Elkies28.K28R057.datum162.root
  root1 := Elkies28.K28R057.datum163.root
  root2 := Elkies28.K28R057.datum164.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135563)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11579, by decide⟩ ⟨11580, by decide⟩ ⟨11581, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135563) = [(11579, 2), (11580, 2), (11581, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum162 ∈ Elkies28.K28C057.rawData := by simp [Elkies28.K28C057.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum163 ∈ Elkies28.K28C057.rawData := by simp [Elkies28.K28C057.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum164 ∈ Elkies28.K28C057.rawData := by simp [Elkies28.K28C057.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R057.datum162 (mem057 Elkies28.K28R057.datum162 hm0) ⟨11579, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R057.datum163 (mem057 Elkies28.K28R057.datum163 hm1) ⟨11580, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R057.datum164 (mem057 Elkies28.K28R057.datum164 hm2) ⟨11581, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135563

namespace Row135564
local instance : Fact (Nat.Prime 123091) := ⟨Elkies28.K28R057.datum172.prime⟩
noncomputable def split : SplitData 123091 where
  t0 := Elkies28.K28R057.datum172.translatedRoot
  t1 := Elkies28.K28R057.datum173.translatedRoot
  t2 := Elkies28.K28R057.datum174.translatedRoot
  exponent := Elkies28.K28R057.datum172.exponent
  root0 := Elkies28.K28R057.datum172.root
  root1 := Elkies28.K28R057.datum173.root
  root2 := Elkies28.K28R057.datum174.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135564)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11589, by decide⟩ ⟨11590, by decide⟩ ⟨11591, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135564) = [(11589, 2), (11590, 2), (11591, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum172 ∈ Elkies28.K28C057.rawData := by simp [Elkies28.K28C057.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum173 ∈ Elkies28.K28C057.rawData := by simp [Elkies28.K28C057.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum174 ∈ Elkies28.K28C057.rawData := by simp [Elkies28.K28C057.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R057.datum172 (mem057 Elkies28.K28R057.datum172 hm0) ⟨11589, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R057.datum173 (mem057 Elkies28.K28R057.datum173 hm1) ⟨11590, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R057.datum174 (mem057 Elkies28.K28R057.datum174 hm2) ⟨11591, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135564

namespace Row135565
local instance : Fact (Nat.Prime 123143) := ⟨Elkies28.K28R057.datum177.prime⟩
noncomputable def split : SplitData 123143 where
  t0 := Elkies28.K28R057.datum177.translatedRoot
  t1 := Elkies28.K28R057.datum178.translatedRoot
  t2 := Elkies28.K28R057.datum179.translatedRoot
  exponent := Elkies28.K28R057.datum177.exponent
  root0 := Elkies28.K28R057.datum177.root
  root1 := Elkies28.K28R057.datum178.root
  root2 := Elkies28.K28R057.datum179.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135565)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11594, by decide⟩ ⟨11595, by decide⟩ ⟨11596, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135565) = [(11594, 2), (11595, 2), (11596, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum177 ∈ Elkies28.K28C057.rawData := by simp [Elkies28.K28C057.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum178 ∈ Elkies28.K28C057.rawData := by simp [Elkies28.K28C057.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum179 ∈ Elkies28.K28C057.rawData := by simp [Elkies28.K28C057.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R057.datum177 (mem057 Elkies28.K28R057.datum177 hm0) ⟨11594, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R057.datum178 (mem057 Elkies28.K28R057.datum178 hm1) ⟨11595, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R057.datum179 (mem057 Elkies28.K28R057.datum179 hm2) ⟨11596, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135565

namespace Row135566
local instance : Fact (Nat.Prime 123203) := ⟨Elkies28.K28R057.datum180.prime⟩
noncomputable def split : SplitData 123203 where
  t0 := Elkies28.K28R057.datum180.translatedRoot
  t1 := Elkies28.K28R057.datum181.translatedRoot
  t2 := Elkies28.K28R057.datum182.translatedRoot
  exponent := Elkies28.K28R057.datum180.exponent
  root0 := Elkies28.K28R057.datum180.root
  root1 := Elkies28.K28R057.datum181.root
  root2 := Elkies28.K28R057.datum182.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135566)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11597, by decide⟩ ⟨11598, by decide⟩ ⟨11599, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135566) = [(11597, 2), (11598, 2), (11599, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum180 ∈ Elkies28.K28C057.rawData := by simp [Elkies28.K28C057.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum181 ∈ Elkies28.K28C057.rawData := by simp [Elkies28.K28C057.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum182 ∈ Elkies28.K28C057.rawData := by simp [Elkies28.K28C057.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R057.datum180 (mem057 Elkies28.K28R057.datum180 hm0) ⟨11597, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R057.datum181 (mem057 Elkies28.K28R057.datum181 hm1) ⟨11598, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R057.datum182 (mem057 Elkies28.K28R057.datum182 hm2) ⟨11599, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135566

namespace Row135567
local instance : Fact (Nat.Prime 123239) := ⟨Elkies28.K28R057.datum185.prime⟩
noncomputable def split : SplitData 123239 where
  t0 := Elkies28.K28R057.datum185.translatedRoot
  t1 := Elkies28.K28R057.datum186.translatedRoot
  t2 := Elkies28.K28R057.datum187.translatedRoot
  exponent := Elkies28.K28R057.datum185.exponent
  root0 := Elkies28.K28R057.datum185.root
  root1 := Elkies28.K28R057.datum186.root
  root2 := Elkies28.K28R057.datum187.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135567)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11602, by decide⟩ ⟨11603, by decide⟩ ⟨11604, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135567) = [(11602, 2), (11603, 2), (11604, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum185 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum186 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum187 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R057.datum185 (mem058 Elkies28.K28R057.datum185 hm0) ⟨11602, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R057.datum186 (mem058 Elkies28.K28R057.datum186 hm1) ⟨11603, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R057.datum187 (mem058 Elkies28.K28R057.datum187 hm2) ⟨11604, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135567

namespace Row135568
local instance : Fact (Nat.Prime 123377) := ⟨Elkies28.K28R057.datum192.prime⟩
noncomputable def split : SplitData 123377 where
  t0 := Elkies28.K28R057.datum192.translatedRoot
  t1 := Elkies28.K28R057.datum193.translatedRoot
  t2 := Elkies28.K28R057.datum194.translatedRoot
  exponent := Elkies28.K28R057.datum192.exponent
  root0 := Elkies28.K28R057.datum192.root
  root1 := Elkies28.K28R057.datum193.root
  root2 := Elkies28.K28R057.datum194.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135568)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11609, by decide⟩ ⟨11610, by decide⟩ ⟨11611, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135568) = [(11609, 2), (11610, 2), (11611, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum192 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum193 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum194 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R057.datum192 (mem058 Elkies28.K28R057.datum192 hm0) ⟨11609, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R057.datum193 (mem058 Elkies28.K28R057.datum193 hm1) ⟨11610, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R057.datum194 (mem058 Elkies28.K28R057.datum194 hm2) ⟨11611, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135568

namespace Row135569
local instance : Fact (Nat.Prime 123419) := ⟨Elkies28.K28R057.datum199.prime⟩
noncomputable def split : SplitData 123419 where
  t0 := Elkies28.K28R057.datum199.translatedRoot
  t1 := Elkies28.K28R058.datum000.translatedRoot
  t2 := Elkies28.K28R058.datum001.translatedRoot
  exponent := Elkies28.K28R057.datum199.exponent
  root0 := Elkies28.K28R057.datum199.root
  root1 := Elkies28.K28R058.datum000.root
  root2 := Elkies28.K28R058.datum001.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135569)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11616, by decide⟩ ⟨11617, by decide⟩ ⟨11618, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135569) = [(11616, 2), (11617, 2), (11618, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R057.datum199 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum000 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum001 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R057.datum199 (mem058 Elkies28.K28R057.datum199 hm0) ⟨11616, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R058.datum000 (mem058 Elkies28.K28R058.datum000 hm1) ⟨11617, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R058.datum001 (mem058 Elkies28.K28R058.datum001 hm2) ⟨11618, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135569

namespace Row135570
local instance : Fact (Nat.Prime 123503) := ⟨Elkies28.K28R058.datum006.prime⟩
noncomputable def split : SplitData 123503 where
  t0 := Elkies28.K28R058.datum006.translatedRoot
  t1 := Elkies28.K28R058.datum007.translatedRoot
  t2 := Elkies28.K28R058.datum008.translatedRoot
  exponent := Elkies28.K28R058.datum006.exponent
  root0 := Elkies28.K28R058.datum006.root
  root1 := Elkies28.K28R058.datum007.root
  root2 := Elkies28.K28R058.datum008.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135570)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11623, by decide⟩ ⟨11624, by decide⟩ ⟨11625, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135570) = [(11623, 2), (11624, 2), (11625, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum006 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum007 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum008 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R058.datum006 (mem058 Elkies28.K28R058.datum006 hm0) ⟨11623, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R058.datum007 (mem058 Elkies28.K28R058.datum007 hm1) ⟨11624, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R058.datum008 (mem058 Elkies28.K28R058.datum008 hm2) ⟨11625, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135570

namespace Row135571
local instance : Fact (Nat.Prime 123517) := ⟨Elkies28.K28R058.datum009.prime⟩
noncomputable def split : SplitData 123517 where
  t0 := Elkies28.K28R058.datum009.translatedRoot
  t1 := Elkies28.K28R058.datum010.translatedRoot
  t2 := Elkies28.K28R058.datum011.translatedRoot
  exponent := Elkies28.K28R058.datum009.exponent
  root0 := Elkies28.K28R058.datum009.root
  root1 := Elkies28.K28R058.datum010.root
  root2 := Elkies28.K28R058.datum011.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135571)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11626, by decide⟩ ⟨11627, by decide⟩ ⟨11628, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135571) = [(11626, 2), (11627, 2), (11628, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum009 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum010 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum011 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R058.datum009 (mem058 Elkies28.K28R058.datum009 hm0) ⟨11626, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R058.datum010 (mem058 Elkies28.K28R058.datum010 hm1) ⟨11627, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R058.datum011 (mem058 Elkies28.K28R058.datum011 hm2) ⟨11628, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135571

namespace Row135572
local instance : Fact (Nat.Prime 123547) := ⟨Elkies28.K28R058.datum013.prime⟩
noncomputable def split : SplitData 123547 where
  t0 := Elkies28.K28R058.datum013.translatedRoot
  t1 := Elkies28.K28R058.datum014.translatedRoot
  t2 := Elkies28.K28R058.datum015.translatedRoot
  exponent := Elkies28.K28R058.datum013.exponent
  root0 := Elkies28.K28R058.datum013.root
  root1 := Elkies28.K28R058.datum014.root
  root2 := Elkies28.K28R058.datum015.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135572)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11630, by decide⟩ ⟨11631, by decide⟩ ⟨11632, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135572) = [(11630, 2), (11631, 2), (11632, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum013 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum014 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum015 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R058.datum013 (mem058 Elkies28.K28R058.datum013 hm0) ⟨11630, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R058.datum014 (mem058 Elkies28.K28R058.datum014 hm1) ⟨11631, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R058.datum015 (mem058 Elkies28.K28R058.datum015 hm2) ⟨11632, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135572

namespace Row135573
local instance : Fact (Nat.Prime 123553) := ⟨Elkies28.K28R058.datum016.prime⟩
noncomputable def split : SplitData 123553 where
  t0 := Elkies28.K28R058.datum016.translatedRoot
  t1 := Elkies28.K28R058.datum017.translatedRoot
  t2 := Elkies28.K28R058.datum018.translatedRoot
  exponent := Elkies28.K28R058.datum016.exponent
  root0 := Elkies28.K28R058.datum016.root
  root1 := Elkies28.K28R058.datum017.root
  root2 := Elkies28.K28R058.datum018.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135573)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11633, by decide⟩ ⟨11634, by decide⟩ ⟨11635, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135573) = [(11633, 2), (11634, 2), (11635, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum016 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum017 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum018 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R058.datum016 (mem058 Elkies28.K28R058.datum016 hm0) ⟨11633, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R058.datum017 (mem058 Elkies28.K28R058.datum017 hm1) ⟨11634, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R058.datum018 (mem058 Elkies28.K28R058.datum018 hm2) ⟨11635, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135573

namespace Row135574
local instance : Fact (Nat.Prime 123593) := ⟨Elkies28.K28R058.datum020.prime⟩
noncomputable def split : SplitData 123593 where
  t0 := Elkies28.K28R058.datum020.translatedRoot
  t1 := Elkies28.K28R058.datum021.translatedRoot
  t2 := Elkies28.K28R058.datum022.translatedRoot
  exponent := Elkies28.K28R058.datum020.exponent
  root0 := Elkies28.K28R058.datum020.root
  root1 := Elkies28.K28R058.datum021.root
  root2 := Elkies28.K28R058.datum022.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135574)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11637, by decide⟩ ⟨11638, by decide⟩ ⟨11639, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135574) = [(11637, 2), (11638, 2), (11639, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum020 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum021 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum022 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R058.datum020 (mem058 Elkies28.K28R058.datum020 hm0) ⟨11637, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R058.datum021 (mem058 Elkies28.K28R058.datum021 hm1) ⟨11638, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R058.datum022 (mem058 Elkies28.K28R058.datum022 hm2) ⟨11639, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135574

namespace Row135575
local instance : Fact (Nat.Prime 123631) := ⟨Elkies28.K28R058.datum025.prime⟩
noncomputable def split : SplitData 123631 where
  t0 := Elkies28.K28R058.datum025.translatedRoot
  t1 := Elkies28.K28R058.datum026.translatedRoot
  t2 := Elkies28.K28R058.datum027.translatedRoot
  exponent := Elkies28.K28R058.datum025.exponent
  root0 := Elkies28.K28R058.datum025.root
  root1 := Elkies28.K28R058.datum026.root
  root2 := Elkies28.K28R058.datum027.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135575)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11642, by decide⟩ ⟨11643, by decide⟩ ⟨11644, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135575) = [(11642, 2), (11643, 2), (11644, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum025 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum026 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum027 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R058.datum025 (mem058 Elkies28.K28R058.datum025 hm0) ⟨11642, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R058.datum026 (mem058 Elkies28.K28R058.datum026 hm1) ⟨11643, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R058.datum027 (mem058 Elkies28.K28R058.datum027 hm2) ⟨11644, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135575

namespace Row135576
local instance : Fact (Nat.Prime 123637) := ⟨Elkies28.K28R058.datum028.prime⟩
noncomputable def split : SplitData 123637 where
  t0 := Elkies28.K28R058.datum028.translatedRoot
  t1 := Elkies28.K28R058.datum029.translatedRoot
  t2 := Elkies28.K28R058.datum030.translatedRoot
  exponent := Elkies28.K28R058.datum028.exponent
  root0 := Elkies28.K28R058.datum028.root
  root1 := Elkies28.K28R058.datum029.root
  root2 := Elkies28.K28R058.datum030.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135576)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11645, by decide⟩ ⟨11646, by decide⟩ ⟨11647, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135576) = [(11645, 2), (11646, 2), (11647, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum028 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum029 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum030 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R058.datum028 (mem058 Elkies28.K28R058.datum028 hm0) ⟨11645, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R058.datum029 (mem058 Elkies28.K28R058.datum029 hm1) ⟨11646, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R058.datum030 (mem058 Elkies28.K28R058.datum030 hm2) ⟨11647, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135576

namespace Row135577
local instance : Fact (Nat.Prime 123667) := ⟨Elkies28.K28R058.datum032.prime⟩
noncomputable def split : SplitData 123667 where
  t0 := Elkies28.K28R058.datum032.translatedRoot
  t1 := Elkies28.K28R058.datum033.translatedRoot
  t2 := Elkies28.K28R058.datum034.translatedRoot
  exponent := Elkies28.K28R058.datum032.exponent
  root0 := Elkies28.K28R058.datum032.root
  root1 := Elkies28.K28R058.datum033.root
  root2 := Elkies28.K28R058.datum034.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135577)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11649, by decide⟩ ⟨11650, by decide⟩ ⟨11651, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135577) = [(11649, 2), (11650, 2), (11651, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum032 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum033 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum034 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R058.datum032 (mem058 Elkies28.K28R058.datum032 hm0) ⟨11649, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R058.datum033 (mem058 Elkies28.K28R058.datum033 hm1) ⟨11650, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R058.datum034 (mem058 Elkies28.K28R058.datum034 hm2) ⟨11651, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135577

namespace Row135578
local instance : Fact (Nat.Prime 123719) := ⟨Elkies28.K28R058.datum037.prime⟩
noncomputable def split : SplitData 123719 where
  t0 := Elkies28.K28R058.datum037.translatedRoot
  t1 := Elkies28.K28R058.datum038.translatedRoot
  t2 := Elkies28.K28R058.datum039.translatedRoot
  exponent := Elkies28.K28R058.datum037.exponent
  root0 := Elkies28.K28R058.datum037.root
  root1 := Elkies28.K28R058.datum038.root
  root2 := Elkies28.K28R058.datum039.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135578)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11654, by decide⟩ ⟨11655, by decide⟩ ⟨11656, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135578) = [(11654, 2), (11655, 2), (11656, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum037 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum038 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum039 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R058.datum037 (mem058 Elkies28.K28R058.datum037 hm0) ⟨11654, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R058.datum038 (mem058 Elkies28.K28R058.datum038 hm1) ⟨11655, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R058.datum039 (mem058 Elkies28.K28R058.datum039 hm2) ⟨11656, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135578

namespace Row135579
local instance : Fact (Nat.Prime 123737) := ⟨Elkies28.K28R058.datum040.prime⟩
noncomputable def split : SplitData 123737 where
  t0 := Elkies28.K28R058.datum040.translatedRoot
  t1 := Elkies28.K28R058.datum041.translatedRoot
  t2 := Elkies28.K28R058.datum042.translatedRoot
  exponent := Elkies28.K28R058.datum040.exponent
  root0 := Elkies28.K28R058.datum040.root
  root1 := Elkies28.K28R058.datum041.root
  root2 := Elkies28.K28R058.datum042.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135579)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11657, by decide⟩ ⟨11658, by decide⟩ ⟨11659, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135579) = [(11657, 2), (11658, 2), (11659, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum040 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum041 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum042 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R058.datum040 (mem058 Elkies28.K28R058.datum040 hm0) ⟨11657, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R058.datum041 (mem058 Elkies28.K28R058.datum041 hm1) ⟨11658, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R058.datum042 (mem058 Elkies28.K28R058.datum042 hm2) ⟨11659, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135579

namespace Row135580
local instance : Fact (Nat.Prime 123829) := ⟨Elkies28.K28R058.datum044.prime⟩
noncomputable def split : SplitData 123829 where
  t0 := Elkies28.K28R058.datum044.translatedRoot
  t1 := Elkies28.K28R058.datum045.translatedRoot
  t2 := Elkies28.K28R058.datum046.translatedRoot
  exponent := Elkies28.K28R058.datum044.exponent
  root0 := Elkies28.K28R058.datum044.root
  root1 := Elkies28.K28R058.datum045.root
  root2 := Elkies28.K28R058.datum046.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135580)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11661, by decide⟩ ⟨11662, by decide⟩ ⟨11663, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135580) = [(11661, 2), (11662, 2), (11663, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum044 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum045 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum046 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R058.datum044 (mem058 Elkies28.K28R058.datum044 hm0) ⟨11661, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R058.datum045 (mem058 Elkies28.K28R058.datum045 hm1) ⟨11662, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R058.datum046 (mem058 Elkies28.K28R058.datum046 hm2) ⟨11663, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135580

namespace Row135581
local instance : Fact (Nat.Prime 123997) := ⟨Elkies28.K28R058.datum055.prime⟩
noncomputable def split : SplitData 123997 where
  t0 := Elkies28.K28R058.datum055.translatedRoot
  t1 := Elkies28.K28R058.datum056.translatedRoot
  t2 := Elkies28.K28R058.datum057.translatedRoot
  exponent := Elkies28.K28R058.datum055.exponent
  root0 := Elkies28.K28R058.datum055.root
  root1 := Elkies28.K28R058.datum056.root
  root2 := Elkies28.K28R058.datum057.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135581)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11672, by decide⟩ ⟨11673, by decide⟩ ⟨11674, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135581) = [(11672, 2), (11673, 2), (11674, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum055 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum056 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum057 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R058.datum055 (mem058 Elkies28.K28R058.datum055 hm0) ⟨11672, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R058.datum056 (mem058 Elkies28.K28R058.datum056 hm1) ⟨11673, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R058.datum057 (mem058 Elkies28.K28R058.datum057 hm2) ⟨11674, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135581

namespace Row135582
local instance : Fact (Nat.Prime 124021) := ⟨Elkies28.K28R058.datum058.prime⟩
noncomputable def split : SplitData 124021 where
  t0 := Elkies28.K28R058.datum058.translatedRoot
  t1 := Elkies28.K28R058.datum059.translatedRoot
  t2 := Elkies28.K28R058.datum060.translatedRoot
  exponent := Elkies28.K28R058.datum058.exponent
  root0 := Elkies28.K28R058.datum058.root
  root1 := Elkies28.K28R058.datum059.root
  root2 := Elkies28.K28R058.datum060.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135582)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11675, by decide⟩ ⟨11676, by decide⟩ ⟨11677, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135582) = [(11675, 2), (11676, 2), (11677, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum058 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum059 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum060 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R058.datum058 (mem058 Elkies28.K28R058.datum058 hm0) ⟨11675, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R058.datum059 (mem058 Elkies28.K28R058.datum059 hm1) ⟨11676, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R058.datum060 (mem058 Elkies28.K28R058.datum060 hm2) ⟨11677, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135582

namespace Row135583
local instance : Fact (Nat.Prime 124097) := ⟨Elkies28.K28R058.datum061.prime⟩
noncomputable def split : SplitData 124097 where
  t0 := Elkies28.K28R058.datum061.translatedRoot
  t1 := Elkies28.K28R058.datum062.translatedRoot
  t2 := Elkies28.K28R058.datum063.translatedRoot
  exponent := Elkies28.K28R058.datum061.exponent
  root0 := Elkies28.K28R058.datum061.root
  root1 := Elkies28.K28R058.datum062.root
  root2 := Elkies28.K28R058.datum063.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135583)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11678, by decide⟩ ⟨11679, by decide⟩ ⟨11680, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135583) = [(11678, 2), (11679, 2), (11680, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum061 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum062 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum063 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R058.datum061 (mem058 Elkies28.K28R058.datum061 hm0) ⟨11678, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R058.datum062 (mem058 Elkies28.K28R058.datum062 hm1) ⟨11679, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R058.datum063 (mem058 Elkies28.K28R058.datum063 hm2) ⟨11680, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135583

namespace Row135584
local instance : Fact (Nat.Prime 124123) := ⟨Elkies28.K28R058.datum064.prime⟩
noncomputable def split : SplitData 124123 where
  t0 := Elkies28.K28R058.datum064.translatedRoot
  t1 := Elkies28.K28R058.datum065.translatedRoot
  t2 := Elkies28.K28R058.datum066.translatedRoot
  exponent := Elkies28.K28R058.datum064.exponent
  root0 := Elkies28.K28R058.datum064.root
  root1 := Elkies28.K28R058.datum065.root
  root2 := Elkies28.K28R058.datum066.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135584)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11681, by decide⟩ ⟨11682, by decide⟩ ⟨11683, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135584) = [(11681, 2), (11682, 2), (11683, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum064 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum065 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum066 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R058.datum064 (mem058 Elkies28.K28R058.datum064 hm0) ⟨11681, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R058.datum065 (mem058 Elkies28.K28R058.datum065 hm1) ⟨11682, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R058.datum066 (mem058 Elkies28.K28R058.datum066 hm2) ⟨11683, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135584

namespace Row135585
local instance : Fact (Nat.Prime 124139) := ⟨Elkies28.K28R058.datum068.prime⟩
noncomputable def split : SplitData 124139 where
  t0 := Elkies28.K28R058.datum068.translatedRoot
  t1 := Elkies28.K28R058.datum069.translatedRoot
  t2 := Elkies28.K28R058.datum070.translatedRoot
  exponent := Elkies28.K28R058.datum068.exponent
  root0 := Elkies28.K28R058.datum068.root
  root1 := Elkies28.K28R058.datum069.root
  root2 := Elkies28.K28R058.datum070.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135585)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11685, by decide⟩ ⟨11686, by decide⟩ ⟨11687, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135585) = [(11685, 2), (11686, 2), (11687, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum068 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum069 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum070 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R058.datum068 (mem058 Elkies28.K28R058.datum068 hm0) ⟨11685, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R058.datum069 (mem058 Elkies28.K28R058.datum069 hm1) ⟨11686, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R058.datum070 (mem058 Elkies28.K28R058.datum070 hm2) ⟨11687, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135585

namespace Row135586
local instance : Fact (Nat.Prime 124147) := ⟨Elkies28.K28R058.datum071.prime⟩
noncomputable def split : SplitData 124147 where
  t0 := Elkies28.K28R058.datum071.translatedRoot
  t1 := Elkies28.K28R058.datum072.translatedRoot
  t2 := Elkies28.K28R058.datum073.translatedRoot
  exponent := Elkies28.K28R058.datum071.exponent
  root0 := Elkies28.K28R058.datum071.root
  root1 := Elkies28.K28R058.datum072.root
  root2 := Elkies28.K28R058.datum073.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135586)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11688, by decide⟩ ⟨11689, by decide⟩ ⟨11690, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135586) = [(11688, 2), (11689, 2), (11690, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum071 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum072 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum073 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R058.datum071 (mem058 Elkies28.K28R058.datum071 hm0) ⟨11688, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R058.datum072 (mem058 Elkies28.K28R058.datum072 hm1) ⟨11689, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R058.datum073 (mem058 Elkies28.K28R058.datum073 hm2) ⟨11690, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135586

namespace Row135587
local instance : Fact (Nat.Prime 124337) := ⟨Elkies28.K28R058.datum083.prime⟩
noncomputable def split : SplitData 124337 where
  t0 := Elkies28.K28R058.datum083.translatedRoot
  t1 := Elkies28.K28R058.datum084.translatedRoot
  t2 := Elkies28.K28R058.datum085.translatedRoot
  exponent := Elkies28.K28R058.datum083.exponent
  root0 := Elkies28.K28R058.datum083.root
  root1 := Elkies28.K28R058.datum084.root
  root2 := Elkies28.K28R058.datum085.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135587)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11700, by decide⟩ ⟨11701, by decide⟩ ⟨11702, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135587) = [(11700, 2), (11701, 2), (11702, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum083 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum084 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum085 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R058.datum083 (mem058 Elkies28.K28R058.datum083 hm0) ⟨11700, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R058.datum084 (mem058 Elkies28.K28R058.datum084 hm1) ⟨11701, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R058.datum085 (mem058 Elkies28.K28R058.datum085 hm2) ⟨11702, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135587

namespace Row135588
local instance : Fact (Nat.Prime 124513) := ⟨Elkies28.K28R058.datum094.prime⟩
noncomputable def split : SplitData 124513 where
  t0 := Elkies28.K28R058.datum094.translatedRoot
  t1 := Elkies28.K28R058.datum095.translatedRoot
  t2 := Elkies28.K28R058.datum096.translatedRoot
  exponent := Elkies28.K28R058.datum094.exponent
  root0 := Elkies28.K28R058.datum094.root
  root1 := Elkies28.K28R058.datum095.root
  root2 := Elkies28.K28R058.datum096.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135588)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11711, by decide⟩ ⟨11712, by decide⟩ ⟨11713, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135588) = [(11711, 2), (11712, 2), (11713, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum094 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum095 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum096 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R058.datum094 (mem058 Elkies28.K28R058.datum094 hm0) ⟨11711, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R058.datum095 (mem058 Elkies28.K28R058.datum095 hm1) ⟨11712, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R058.datum096 (mem058 Elkies28.K28R058.datum096 hm2) ⟨11713, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135588

namespace Row135589
local instance : Fact (Nat.Prime 124561) := ⟨Elkies28.K28R058.datum099.prime⟩
noncomputable def split : SplitData 124561 where
  t0 := Elkies28.K28R058.datum099.translatedRoot
  t1 := Elkies28.K28R058.datum100.translatedRoot
  t2 := Elkies28.K28R058.datum101.translatedRoot
  exponent := Elkies28.K28R058.datum099.exponent
  root0 := Elkies28.K28R058.datum099.root
  root1 := Elkies28.K28R058.datum100.root
  root2 := Elkies28.K28R058.datum101.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135589)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11716, by decide⟩ ⟨11717, by decide⟩ ⟨11718, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135589) = [(11716, 2), (11717, 2), (11718, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum099 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum100 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum101 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R058.datum099 (mem058 Elkies28.K28R058.datum099 hm0) ⟨11716, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R058.datum100 (mem058 Elkies28.K28R058.datum100 hm1) ⟨11717, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R058.datum101 (mem058 Elkies28.K28R058.datum101 hm2) ⟨11718, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135589

namespace Row135590
local instance : Fact (Nat.Prime 124567) := ⟨Elkies28.K28R058.datum102.prime⟩
noncomputable def split : SplitData 124567 where
  t0 := Elkies28.K28R058.datum102.translatedRoot
  t1 := Elkies28.K28R058.datum103.translatedRoot
  t2 := Elkies28.K28R058.datum104.translatedRoot
  exponent := Elkies28.K28R058.datum102.exponent
  root0 := Elkies28.K28R058.datum102.root
  root1 := Elkies28.K28R058.datum103.root
  root2 := Elkies28.K28R058.datum104.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135590)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11719, by decide⟩ ⟨11720, by decide⟩ ⟨11721, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135590) = [(11719, 2), (11720, 2), (11721, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum102 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum103 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum104 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R058.datum102 (mem058 Elkies28.K28R058.datum102 hm0) ⟨11719, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R058.datum103 (mem058 Elkies28.K28R058.datum103 hm1) ⟨11720, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R058.datum104 (mem058 Elkies28.K28R058.datum104 hm2) ⟨11721, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135590

namespace Row135591
local instance : Fact (Nat.Prime 124771) := ⟨Elkies28.K28R058.datum115.prime⟩
noncomputable def split : SplitData 124771 where
  t0 := Elkies28.K28R058.datum115.translatedRoot
  t1 := Elkies28.K28R058.datum116.translatedRoot
  t2 := Elkies28.K28R058.datum117.translatedRoot
  exponent := Elkies28.K28R058.datum115.exponent
  root0 := Elkies28.K28R058.datum115.root
  root1 := Elkies28.K28R058.datum116.root
  root2 := Elkies28.K28R058.datum117.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135591)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11732, by decide⟩ ⟨11733, by decide⟩ ⟨11734, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135591) = [(11732, 2), (11733, 2), (11734, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum115 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum116 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum117 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R058.datum115 (mem058 Elkies28.K28R058.datum115 hm0) ⟨11732, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R058.datum116 (mem058 Elkies28.K28R058.datum116 hm1) ⟨11733, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R058.datum117 (mem058 Elkies28.K28R058.datum117 hm2) ⟨11734, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135591

namespace Row135592
local instance : Fact (Nat.Prime 124823) := ⟨Elkies28.K28R058.datum122.prime⟩
noncomputable def split : SplitData 124823 where
  t0 := Elkies28.K28R058.datum122.translatedRoot
  t1 := Elkies28.K28R058.datum123.translatedRoot
  t2 := Elkies28.K28R058.datum124.translatedRoot
  exponent := Elkies28.K28R058.datum122.exponent
  root0 := Elkies28.K28R058.datum122.root
  root1 := Elkies28.K28R058.datum123.root
  root2 := Elkies28.K28R058.datum124.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135592)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11739, by decide⟩ ⟨11740, by decide⟩ ⟨11741, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135592) = [(11739, 2), (11740, 2), (11741, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum122 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum123 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum124 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R058.datum122 (mem058 Elkies28.K28R058.datum122 hm0) ⟨11739, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R058.datum123 (mem058 Elkies28.K28R058.datum123 hm1) ⟨11740, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R058.datum124 (mem058 Elkies28.K28R058.datum124 hm2) ⟨11741, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135592

namespace Row135593
local instance : Fact (Nat.Prime 125107) := ⟨Elkies28.K28R058.datum136.prime⟩
noncomputable def split : SplitData 125107 where
  t0 := Elkies28.K28R058.datum136.translatedRoot
  t1 := Elkies28.K28R058.datum137.translatedRoot
  t2 := Elkies28.K28R058.datum138.translatedRoot
  exponent := Elkies28.K28R058.datum136.exponent
  root0 := Elkies28.K28R058.datum136.root
  root1 := Elkies28.K28R058.datum137.root
  root2 := Elkies28.K28R058.datum138.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135593)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11753, by decide⟩ ⟨11754, by decide⟩ ⟨11755, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135593) = [(11753, 2), (11754, 2), (11755, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum136 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum137 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum138 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R058.datum136 (mem058 Elkies28.K28R058.datum136 hm0) ⟨11753, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R058.datum137 (mem058 Elkies28.K28R058.datum137 hm1) ⟨11754, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R058.datum138 (mem058 Elkies28.K28R058.datum138 hm2) ⟨11755, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135593

namespace Row135594
local instance : Fact (Nat.Prime 125243) := ⟨Elkies28.K28R058.datum146.prime⟩
noncomputable def split : SplitData 125243 where
  t0 := Elkies28.K28R058.datum146.translatedRoot
  t1 := Elkies28.K28R058.datum147.translatedRoot
  t2 := Elkies28.K28R058.datum148.translatedRoot
  exponent := Elkies28.K28R058.datum146.exponent
  root0 := Elkies28.K28R058.datum146.root
  root1 := Elkies28.K28R058.datum147.root
  root2 := Elkies28.K28R058.datum148.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135594)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11763, by decide⟩ ⟨11764, by decide⟩ ⟨11765, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135594) = [(11763, 2), (11764, 2), (11765, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum146 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum147 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum148 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R058.datum146 (mem058 Elkies28.K28R058.datum146 hm0) ⟨11763, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R058.datum147 (mem058 Elkies28.K28R058.datum147 hm1) ⟨11764, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R058.datum148 (mem058 Elkies28.K28R058.datum148 hm2) ⟨11765, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135594

namespace Row135595
local instance : Fact (Nat.Prime 125299) := ⟨Elkies28.K28R058.datum151.prime⟩
noncomputable def split : SplitData 125299 where
  t0 := Elkies28.K28R058.datum151.translatedRoot
  t1 := Elkies28.K28R058.datum152.translatedRoot
  t2 := Elkies28.K28R058.datum153.translatedRoot
  exponent := Elkies28.K28R058.datum151.exponent
  root0 := Elkies28.K28R058.datum151.root
  root1 := Elkies28.K28R058.datum152.root
  root2 := Elkies28.K28R058.datum153.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135595)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11768, by decide⟩ ⟨11769, by decide⟩ ⟨11770, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135595) = [(11768, 2), (11769, 2), (11770, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum151 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum152 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum153 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R058.datum151 (mem058 Elkies28.K28R058.datum151 hm0) ⟨11768, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R058.datum152 (mem058 Elkies28.K28R058.datum152 hm1) ⟨11769, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R058.datum153 (mem058 Elkies28.K28R058.datum153 hm2) ⟨11770, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135595

namespace Row135596
local instance : Fact (Nat.Prime 125311) := ⟨Elkies28.K28R058.datum154.prime⟩
noncomputable def split : SplitData 125311 where
  t0 := Elkies28.K28R058.datum154.translatedRoot
  t1 := Elkies28.K28R058.datum155.translatedRoot
  t2 := Elkies28.K28R058.datum156.translatedRoot
  exponent := Elkies28.K28R058.datum154.exponent
  root0 := Elkies28.K28R058.datum154.root
  root1 := Elkies28.K28R058.datum155.root
  root2 := Elkies28.K28R058.datum156.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135596)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11771, by decide⟩ ⟨11772, by decide⟩ ⟨11773, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135596) = [(11771, 2), (11772, 2), (11773, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum154 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum155 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum156 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R058.datum154 (mem058 Elkies28.K28R058.datum154 hm0) ⟨11771, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R058.datum155 (mem058 Elkies28.K28R058.datum155 hm1) ⟨11772, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R058.datum156 (mem058 Elkies28.K28R058.datum156 hm2) ⟨11773, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135596

namespace Row135597
local instance : Fact (Nat.Prime 125383) := ⟨Elkies28.K28R058.datum160.prime⟩
noncomputable def split : SplitData 125383 where
  t0 := Elkies28.K28R058.datum160.translatedRoot
  t1 := Elkies28.K28R058.datum161.translatedRoot
  t2 := Elkies28.K28R058.datum162.translatedRoot
  exponent := Elkies28.K28R058.datum160.exponent
  root0 := Elkies28.K28R058.datum160.root
  root1 := Elkies28.K28R058.datum161.root
  root2 := Elkies28.K28R058.datum162.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135597)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11777, by decide⟩ ⟨11778, by decide⟩ ⟨11779, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135597) = [(11777, 2), (11778, 2), (11779, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum160 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum161 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum162 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R058.datum160 (mem058 Elkies28.K28R058.datum160 hm0) ⟨11777, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R058.datum161 (mem058 Elkies28.K28R058.datum161 hm1) ⟨11778, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R058.datum162 (mem058 Elkies28.K28R058.datum162 hm2) ⟨11779, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135597

namespace Row135598
local instance : Fact (Nat.Prime 125507) := ⟨Elkies28.K28R058.datum170.prime⟩
noncomputable def split : SplitData 125507 where
  t0 := Elkies28.K28R058.datum170.translatedRoot
  t1 := Elkies28.K28R058.datum171.translatedRoot
  t2 := Elkies28.K28R058.datum172.translatedRoot
  exponent := Elkies28.K28R058.datum170.exponent
  root0 := Elkies28.K28R058.datum170.root
  root1 := Elkies28.K28R058.datum171.root
  root2 := Elkies28.K28R058.datum172.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135598)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11787, by decide⟩ ⟨11788, by decide⟩ ⟨11789, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135598) = [(11787, 2), (11788, 2), (11789, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum170 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum171 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum172 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R058.datum170 (mem058 Elkies28.K28R058.datum170 hm0) ⟨11787, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R058.datum171 (mem058 Elkies28.K28R058.datum171 hm1) ⟨11788, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R058.datum172 (mem058 Elkies28.K28R058.datum172 hm2) ⟨11789, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135598

namespace Row135599
local instance : Fact (Nat.Prime 125509) := ⟨Elkies28.K28R058.datum173.prime⟩
noncomputable def split : SplitData 125509 where
  t0 := Elkies28.K28R058.datum173.translatedRoot
  t1 := Elkies28.K28R058.datum174.translatedRoot
  t2 := Elkies28.K28R058.datum175.translatedRoot
  exponent := Elkies28.K28R058.datum173.exponent
  root0 := Elkies28.K28R058.datum173.root
  root1 := Elkies28.K28R058.datum174.root
  root2 := Elkies28.K28R058.datum175.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135599)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11790, by decide⟩ ⟨11791, by decide⟩ ⟨11792, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135599) = [(11790, 2), (11791, 2), (11792, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum173 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum174 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum175 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R058.datum173 (mem058 Elkies28.K28R058.datum173 hm0) ⟨11790, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R058.datum174 (mem058 Elkies28.K28R058.datum174 hm1) ⟨11791, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R058.datum175 (mem058 Elkies28.K28R058.datum175 hm2) ⟨11792, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135599

namespace Row135600
local instance : Fact (Nat.Prime 125527) := ⟨Elkies28.K28R058.datum176.prime⟩
noncomputable def split : SplitData 125527 where
  t0 := Elkies28.K28R058.datum176.translatedRoot
  t1 := Elkies28.K28R058.datum177.translatedRoot
  t2 := Elkies28.K28R058.datum178.translatedRoot
  exponent := Elkies28.K28R058.datum176.exponent
  root0 := Elkies28.K28R058.datum176.root
  root1 := Elkies28.K28R058.datum177.root
  root2 := Elkies28.K28R058.datum178.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135600)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11793, by decide⟩ ⟨11794, by decide⟩ ⟨11795, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135600) = [(11793, 2), (11794, 2), (11795, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum176 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum177 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum178 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R058.datum176 (mem058 Elkies28.K28R058.datum176 hm0) ⟨11793, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R058.datum177 (mem058 Elkies28.K28R058.datum177 hm1) ⟨11794, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R058.datum178 (mem058 Elkies28.K28R058.datum178 hm2) ⟨11795, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135600

namespace Row135601
local instance : Fact (Nat.Prime 125597) := ⟨Elkies28.K28R058.datum179.prime⟩
noncomputable def split : SplitData 125597 where
  t0 := Elkies28.K28R058.datum179.translatedRoot
  t1 := Elkies28.K28R058.datum180.translatedRoot
  t2 := Elkies28.K28R058.datum181.translatedRoot
  exponent := Elkies28.K28R058.datum179.exponent
  root0 := Elkies28.K28R058.datum179.root
  root1 := Elkies28.K28R058.datum180.root
  root2 := Elkies28.K28R058.datum181.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135601)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11796, by decide⟩ ⟨11797, by decide⟩ ⟨11798, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135601) = [(11796, 2), (11797, 2), (11798, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum179 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum180 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum181 ∈ Elkies28.K28C058.rawData := by simp [Elkies28.K28C058.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R058.datum179 (mem058 Elkies28.K28R058.datum179 hm0) ⟨11796, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R058.datum180 (mem058 Elkies28.K28R058.datum180 hm1) ⟨11797, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R058.datum181 (mem058 Elkies28.K28R058.datum181 hm2) ⟨11798, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135601

namespace Row135602
local instance : Fact (Nat.Prime 125743) := ⟨Elkies28.K28R058.datum192.prime⟩
noncomputable def split : SplitData 125743 where
  t0 := Elkies28.K28R058.datum192.translatedRoot
  t1 := Elkies28.K28R058.datum193.translatedRoot
  t2 := Elkies28.K28R058.datum194.translatedRoot
  exponent := Elkies28.K28R058.datum192.exponent
  root0 := Elkies28.K28R058.datum192.root
  root1 := Elkies28.K28R058.datum193.root
  root2 := Elkies28.K28R058.datum194.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135602)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11809, by decide⟩ ⟨11810, by decide⟩ ⟨11811, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135602) = [(11809, 2), (11810, 2), (11811, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum192 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum193 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum194 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R058.datum192 (mem059 Elkies28.K28R058.datum192 hm0) ⟨11809, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R058.datum193 (mem059 Elkies28.K28R058.datum193 hm1) ⟨11810, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R058.datum194 (mem059 Elkies28.K28R058.datum194 hm2) ⟨11811, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135602

namespace Row135603
local instance : Fact (Nat.Prime 125899) := ⟨Elkies28.K28R059.datum002.prime⟩
noncomputable def split : SplitData 125899 where
  t0 := Elkies28.K28R059.datum002.translatedRoot
  t1 := Elkies28.K28R059.datum003.translatedRoot
  t2 := Elkies28.K28R059.datum004.translatedRoot
  exponent := Elkies28.K28R059.datum002.exponent
  root0 := Elkies28.K28R059.datum002.root
  root1 := Elkies28.K28R059.datum003.root
  root2 := Elkies28.K28R059.datum004.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135603)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11819, by decide⟩ ⟨11820, by decide⟩ ⟨11821, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135603) = [(11819, 2), (11820, 2), (11821, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum002 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum003 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum004 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R059.datum002 (mem059 Elkies28.K28R059.datum002 hm0) ⟨11819, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R059.datum003 (mem059 Elkies28.K28R059.datum003 hm1) ⟨11820, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R059.datum004 (mem059 Elkies28.K28R059.datum004 hm2) ⟨11821, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135603

namespace Row135604
local instance : Fact (Nat.Prime 125921) := ⟨Elkies28.K28R059.datum005.prime⟩
noncomputable def split : SplitData 125921 where
  t0 := Elkies28.K28R059.datum005.translatedRoot
  t1 := Elkies28.K28R059.datum006.translatedRoot
  t2 := Elkies28.K28R059.datum007.translatedRoot
  exponent := Elkies28.K28R059.datum005.exponent
  root0 := Elkies28.K28R059.datum005.root
  root1 := Elkies28.K28R059.datum006.root
  root2 := Elkies28.K28R059.datum007.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135604)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11822, by decide⟩ ⟨11823, by decide⟩ ⟨11824, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135604) = [(11822, 2), (11823, 2), (11824, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum005 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum006 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum007 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R059.datum005 (mem059 Elkies28.K28R059.datum005 hm0) ⟨11822, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R059.datum006 (mem059 Elkies28.K28R059.datum006 hm1) ⟨11823, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R059.datum007 (mem059 Elkies28.K28R059.datum007 hm2) ⟨11824, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135604

namespace Row135605
local instance : Fact (Nat.Prime 126001) := ⟨Elkies28.K28R059.datum009.prime⟩
noncomputable def split : SplitData 126001 where
  t0 := Elkies28.K28R059.datum009.translatedRoot
  t1 := Elkies28.K28R059.datum010.translatedRoot
  t2 := Elkies28.K28R059.datum011.translatedRoot
  exponent := Elkies28.K28R059.datum009.exponent
  root0 := Elkies28.K28R059.datum009.root
  root1 := Elkies28.K28R059.datum010.root
  root2 := Elkies28.K28R059.datum011.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135605)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11826, by decide⟩ ⟨11827, by decide⟩ ⟨11828, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135605) = [(11826, 2), (11827, 2), (11828, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum009 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum010 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum011 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R059.datum009 (mem059 Elkies28.K28R059.datum009 hm0) ⟨11826, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R059.datum010 (mem059 Elkies28.K28R059.datum010 hm1) ⟨11827, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R059.datum011 (mem059 Elkies28.K28R059.datum011 hm2) ⟨11828, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135605

namespace Row135606
local instance : Fact (Nat.Prime 126067) := ⟨Elkies28.K28R059.datum017.prime⟩
noncomputable def split : SplitData 126067 where
  t0 := Elkies28.K28R059.datum017.translatedRoot
  t1 := Elkies28.K28R059.datum018.translatedRoot
  t2 := Elkies28.K28R059.datum019.translatedRoot
  exponent := Elkies28.K28R059.datum017.exponent
  root0 := Elkies28.K28R059.datum017.root
  root1 := Elkies28.K28R059.datum018.root
  root2 := Elkies28.K28R059.datum019.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135606)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11834, by decide⟩ ⟨11835, by decide⟩ ⟨11836, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135606) = [(11834, 2), (11835, 2), (11836, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum017 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum018 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum019 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R059.datum017 (mem059 Elkies28.K28R059.datum017 hm0) ⟨11834, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R059.datum018 (mem059 Elkies28.K28R059.datum018 hm1) ⟨11835, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R059.datum019 (mem059 Elkies28.K28R059.datum019 hm2) ⟨11836, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135606

namespace Row135607
local instance : Fact (Nat.Prime 126079) := ⟨Elkies28.K28R059.datum020.prime⟩
noncomputable def split : SplitData 126079 where
  t0 := Elkies28.K28R059.datum020.translatedRoot
  t1 := Elkies28.K28R059.datum021.translatedRoot
  t2 := Elkies28.K28R059.datum022.translatedRoot
  exponent := Elkies28.K28R059.datum020.exponent
  root0 := Elkies28.K28R059.datum020.root
  root1 := Elkies28.K28R059.datum021.root
  root2 := Elkies28.K28R059.datum022.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135607)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11837, by decide⟩ ⟨11838, by decide⟩ ⟨11839, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135607) = [(11837, 2), (11838, 2), (11839, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum020 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum021 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum022 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R059.datum020 (mem059 Elkies28.K28R059.datum020 hm0) ⟨11837, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R059.datum021 (mem059 Elkies28.K28R059.datum021 hm1) ⟨11838, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R059.datum022 (mem059 Elkies28.K28R059.datum022 hm2) ⟨11839, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135607

namespace Row135608
local instance : Fact (Nat.Prime 126107) := ⟨Elkies28.K28R059.datum023.prime⟩
noncomputable def split : SplitData 126107 where
  t0 := Elkies28.K28R059.datum023.translatedRoot
  t1 := Elkies28.K28R059.datum024.translatedRoot
  t2 := Elkies28.K28R059.datum025.translatedRoot
  exponent := Elkies28.K28R059.datum023.exponent
  root0 := Elkies28.K28R059.datum023.root
  root1 := Elkies28.K28R059.datum024.root
  root2 := Elkies28.K28R059.datum025.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135608)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11840, by decide⟩ ⟨11841, by decide⟩ ⟨11842, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135608) = [(11840, 2), (11841, 2), (11842, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum023 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum024 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum025 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R059.datum023 (mem059 Elkies28.K28R059.datum023 hm0) ⟨11840, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R059.datum024 (mem059 Elkies28.K28R059.datum024 hm1) ⟨11841, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R059.datum025 (mem059 Elkies28.K28R059.datum025 hm2) ⟨11842, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135608

namespace Row135609
local instance : Fact (Nat.Prime 126173) := ⟨Elkies28.K28R059.datum029.prime⟩
noncomputable def split : SplitData 126173 where
  t0 := Elkies28.K28R059.datum029.translatedRoot
  t1 := Elkies28.K28R059.datum030.translatedRoot
  t2 := Elkies28.K28R059.datum031.translatedRoot
  exponent := Elkies28.K28R059.datum029.exponent
  root0 := Elkies28.K28R059.datum029.root
  root1 := Elkies28.K28R059.datum030.root
  root2 := Elkies28.K28R059.datum031.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135609)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11846, by decide⟩ ⟨11847, by decide⟩ ⟨11848, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135609) = [(11846, 2), (11847, 2), (11848, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum029 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum030 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum031 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R059.datum029 (mem059 Elkies28.K28R059.datum029 hm0) ⟨11846, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R059.datum030 (mem059 Elkies28.K28R059.datum030 hm1) ⟨11847, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R059.datum031 (mem059 Elkies28.K28R059.datum031 hm2) ⟨11848, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135609

namespace Row135610
local instance : Fact (Nat.Prime 126223) := ⟨Elkies28.K28R059.datum034.prime⟩
noncomputable def split : SplitData 126223 where
  t0 := Elkies28.K28R059.datum034.translatedRoot
  t1 := Elkies28.K28R059.datum035.translatedRoot
  t2 := Elkies28.K28R059.datum036.translatedRoot
  exponent := Elkies28.K28R059.datum034.exponent
  root0 := Elkies28.K28R059.datum034.root
  root1 := Elkies28.K28R059.datum035.root
  root2 := Elkies28.K28R059.datum036.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135610)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11851, by decide⟩ ⟨11852, by decide⟩ ⟨11853, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135610) = [(11851, 2), (11852, 2), (11853, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum034 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum035 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum036 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R059.datum034 (mem059 Elkies28.K28R059.datum034 hm0) ⟨11851, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R059.datum035 (mem059 Elkies28.K28R059.datum035 hm1) ⟨11852, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R059.datum036 (mem059 Elkies28.K28R059.datum036 hm2) ⟨11853, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135610

namespace Row135611
local instance : Fact (Nat.Prime 126227) := ⟨Elkies28.K28R059.datum037.prime⟩
noncomputable def split : SplitData 126227 where
  t0 := Elkies28.K28R059.datum037.translatedRoot
  t1 := Elkies28.K28R059.datum038.translatedRoot
  t2 := Elkies28.K28R059.datum039.translatedRoot
  exponent := Elkies28.K28R059.datum037.exponent
  root0 := Elkies28.K28R059.datum037.root
  root1 := Elkies28.K28R059.datum038.root
  root2 := Elkies28.K28R059.datum039.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135611)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11854, by decide⟩ ⟨11855, by decide⟩ ⟨11856, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135611) = [(11854, 2), (11855, 2), (11856, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum037 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum038 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum039 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R059.datum037 (mem059 Elkies28.K28R059.datum037 hm0) ⟨11854, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R059.datum038 (mem059 Elkies28.K28R059.datum038 hm1) ⟨11855, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R059.datum039 (mem059 Elkies28.K28R059.datum039 hm2) ⟨11856, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135611

namespace Row135612
local instance : Fact (Nat.Prime 126241) := ⟨Elkies28.K28R059.datum041.prime⟩
noncomputable def split : SplitData 126241 where
  t0 := Elkies28.K28R059.datum041.translatedRoot
  t1 := Elkies28.K28R059.datum042.translatedRoot
  t2 := Elkies28.K28R059.datum043.translatedRoot
  exponent := Elkies28.K28R059.datum041.exponent
  root0 := Elkies28.K28R059.datum041.root
  root1 := Elkies28.K28R059.datum042.root
  root2 := Elkies28.K28R059.datum043.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135612)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11858, by decide⟩ ⟨11859, by decide⟩ ⟨11860, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135612) = [(11858, 2), (11859, 2), (11860, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum041 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum042 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum043 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R059.datum041 (mem059 Elkies28.K28R059.datum041 hm0) ⟨11858, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R059.datum042 (mem059 Elkies28.K28R059.datum042 hm1) ⟨11859, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R059.datum043 (mem059 Elkies28.K28R059.datum043 hm2) ⟨11860, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135612

namespace Row135613
local instance : Fact (Nat.Prime 126341) := ⟨Elkies28.K28R059.datum050.prime⟩
noncomputable def split : SplitData 126341 where
  t0 := Elkies28.K28R059.datum050.translatedRoot
  t1 := Elkies28.K28R059.datum051.translatedRoot
  t2 := Elkies28.K28R059.datum052.translatedRoot
  exponent := Elkies28.K28R059.datum050.exponent
  root0 := Elkies28.K28R059.datum050.root
  root1 := Elkies28.K28R059.datum051.root
  root2 := Elkies28.K28R059.datum052.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135613)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11867, by decide⟩ ⟨11868, by decide⟩ ⟨11869, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135613) = [(11867, 2), (11868, 2), (11869, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum050 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum051 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum052 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R059.datum050 (mem059 Elkies28.K28R059.datum050 hm0) ⟨11867, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R059.datum051 (mem059 Elkies28.K28R059.datum051 hm1) ⟨11868, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R059.datum052 (mem059 Elkies28.K28R059.datum052 hm2) ⟨11869, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135613

namespace Row135614
local instance : Fact (Nat.Prime 126461) := ⟨Elkies28.K28R059.datum059.prime⟩
noncomputable def split : SplitData 126461 where
  t0 := Elkies28.K28R059.datum059.translatedRoot
  t1 := Elkies28.K28R059.datum060.translatedRoot
  t2 := Elkies28.K28R059.datum061.translatedRoot
  exponent := Elkies28.K28R059.datum059.exponent
  root0 := Elkies28.K28R059.datum059.root
  root1 := Elkies28.K28R059.datum060.root
  root2 := Elkies28.K28R059.datum061.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135614)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11876, by decide⟩ ⟨11877, by decide⟩ ⟨11878, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135614) = [(11876, 2), (11877, 2), (11878, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum059 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum060 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum061 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R059.datum059 (mem059 Elkies28.K28R059.datum059 hm0) ⟨11876, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R059.datum060 (mem059 Elkies28.K28R059.datum060 hm1) ⟨11877, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R059.datum061 (mem059 Elkies28.K28R059.datum061 hm2) ⟨11878, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135614

namespace Row135615
local instance : Fact (Nat.Prime 126473) := ⟨Elkies28.K28R059.datum062.prime⟩
noncomputable def split : SplitData 126473 where
  t0 := Elkies28.K28R059.datum062.translatedRoot
  t1 := Elkies28.K28R059.datum063.translatedRoot
  t2 := Elkies28.K28R059.datum064.translatedRoot
  exponent := Elkies28.K28R059.datum062.exponent
  root0 := Elkies28.K28R059.datum062.root
  root1 := Elkies28.K28R059.datum063.root
  root2 := Elkies28.K28R059.datum064.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135615)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11879, by decide⟩ ⟨11880, by decide⟩ ⟨11881, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135615) = [(11879, 2), (11880, 2), (11881, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum062 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum063 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum064 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R059.datum062 (mem059 Elkies28.K28R059.datum062 hm0) ⟨11879, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R059.datum063 (mem059 Elkies28.K28R059.datum063 hm1) ⟨11880, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R059.datum064 (mem059 Elkies28.K28R059.datum064 hm2) ⟨11881, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135615

namespace Row135616
local instance : Fact (Nat.Prime 126487) := ⟨Elkies28.K28R059.datum065.prime⟩
noncomputable def split : SplitData 126487 where
  t0 := Elkies28.K28R059.datum065.translatedRoot
  t1 := Elkies28.K28R059.datum066.translatedRoot
  t2 := Elkies28.K28R059.datum067.translatedRoot
  exponent := Elkies28.K28R059.datum065.exponent
  root0 := Elkies28.K28R059.datum065.root
  root1 := Elkies28.K28R059.datum066.root
  root2 := Elkies28.K28R059.datum067.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135616)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11882, by decide⟩ ⟨11883, by decide⟩ ⟨11884, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135616) = [(11882, 2), (11883, 2), (11884, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum065 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum066 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum067 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R059.datum065 (mem059 Elkies28.K28R059.datum065 hm0) ⟨11882, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R059.datum066 (mem059 Elkies28.K28R059.datum066 hm1) ⟨11883, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R059.datum067 (mem059 Elkies28.K28R059.datum067 hm2) ⟨11884, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135616

namespace Row135617
local instance : Fact (Nat.Prime 126703) := ⟨Elkies28.K28R059.datum078.prime⟩
noncomputable def split : SplitData 126703 where
  t0 := Elkies28.K28R059.datum078.translatedRoot
  t1 := Elkies28.K28R059.datum079.translatedRoot
  t2 := Elkies28.K28R059.datum080.translatedRoot
  exponent := Elkies28.K28R059.datum078.exponent
  root0 := Elkies28.K28R059.datum078.root
  root1 := Elkies28.K28R059.datum079.root
  root2 := Elkies28.K28R059.datum080.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135617)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11895, by decide⟩ ⟨11896, by decide⟩ ⟨11897, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135617) = [(11895, 2), (11896, 2), (11897, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum078 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum079 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum080 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R059.datum078 (mem059 Elkies28.K28R059.datum078 hm0) ⟨11895, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R059.datum079 (mem059 Elkies28.K28R059.datum079 hm1) ⟨11896, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R059.datum080 (mem059 Elkies28.K28R059.datum080 hm2) ⟨11897, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135617

namespace Row135618
local instance : Fact (Nat.Prime 126719) := ⟨Elkies28.K28R059.datum082.prime⟩
noncomputable def split : SplitData 126719 where
  t0 := Elkies28.K28R059.datum082.translatedRoot
  t1 := Elkies28.K28R059.datum083.translatedRoot
  t2 := Elkies28.K28R059.datum084.translatedRoot
  exponent := Elkies28.K28R059.datum082.exponent
  root0 := Elkies28.K28R059.datum082.root
  root1 := Elkies28.K28R059.datum083.root
  root2 := Elkies28.K28R059.datum084.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135618)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11899, by decide⟩ ⟨11900, by decide⟩ ⟨11901, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135618) = [(11899, 2), (11900, 2), (11901, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum082 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum083 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum084 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R059.datum082 (mem059 Elkies28.K28R059.datum082 hm0) ⟨11899, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R059.datum083 (mem059 Elkies28.K28R059.datum083 hm1) ⟨11900, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R059.datum084 (mem059 Elkies28.K28R059.datum084 hm2) ⟨11901, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135618

namespace Row135619
local instance : Fact (Nat.Prime 126913) := ⟨Elkies28.K28R059.datum094.prime⟩
noncomputable def split : SplitData 126913 where
  t0 := Elkies28.K28R059.datum094.translatedRoot
  t1 := Elkies28.K28R059.datum095.translatedRoot
  t2 := Elkies28.K28R059.datum096.translatedRoot
  exponent := Elkies28.K28R059.datum094.exponent
  root0 := Elkies28.K28R059.datum094.root
  root1 := Elkies28.K28R059.datum095.root
  root2 := Elkies28.K28R059.datum096.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135619)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11911, by decide⟩ ⟨11912, by decide⟩ ⟨11913, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135619) = [(11911, 2), (11912, 2), (11913, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum094 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum095 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum096 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R059.datum094 (mem059 Elkies28.K28R059.datum094 hm0) ⟨11911, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R059.datum095 (mem059 Elkies28.K28R059.datum095 hm1) ⟨11912, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R059.datum096 (mem059 Elkies28.K28R059.datum096 hm2) ⟨11913, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135619

namespace Row135620
local instance : Fact (Nat.Prime 126989) := ⟨Elkies28.K28R059.datum100.prime⟩
noncomputable def split : SplitData 126989 where
  t0 := Elkies28.K28R059.datum100.translatedRoot
  t1 := Elkies28.K28R059.datum101.translatedRoot
  t2 := Elkies28.K28R059.datum102.translatedRoot
  exponent := Elkies28.K28R059.datum100.exponent
  root0 := Elkies28.K28R059.datum100.root
  root1 := Elkies28.K28R059.datum101.root
  root2 := Elkies28.K28R059.datum102.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135620)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11917, by decide⟩ ⟨11918, by decide⟩ ⟨11919, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135620) = [(11917, 2), (11918, 2), (11919, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum100 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum101 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum102 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R059.datum100 (mem059 Elkies28.K28R059.datum100 hm0) ⟨11917, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R059.datum101 (mem059 Elkies28.K28R059.datum101 hm1) ⟨11918, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R059.datum102 (mem059 Elkies28.K28R059.datum102 hm2) ⟨11919, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135620

namespace Row135621
local instance : Fact (Nat.Prime 127031) := ⟨Elkies28.K28R059.datum103.prime⟩
noncomputable def split : SplitData 127031 where
  t0 := Elkies28.K28R059.datum103.translatedRoot
  t1 := Elkies28.K28R059.datum104.translatedRoot
  t2 := Elkies28.K28R059.datum105.translatedRoot
  exponent := Elkies28.K28R059.datum103.exponent
  root0 := Elkies28.K28R059.datum103.root
  root1 := Elkies28.K28R059.datum104.root
  root2 := Elkies28.K28R059.datum105.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135621)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11920, by decide⟩ ⟨11921, by decide⟩ ⟨11922, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135621) = [(11920, 2), (11921, 2), (11922, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum103 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum104 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum105 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R059.datum103 (mem059 Elkies28.K28R059.datum103 hm0) ⟨11920, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R059.datum104 (mem059 Elkies28.K28R059.datum104 hm1) ⟨11921, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R059.datum105 (mem059 Elkies28.K28R059.datum105 hm2) ⟨11922, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135621

namespace Row135622
local instance : Fact (Nat.Prime 127123) := ⟨Elkies28.K28R059.datum110.prime⟩
noncomputable def split : SplitData 127123 where
  t0 := Elkies28.K28R059.datum110.translatedRoot
  t1 := Elkies28.K28R059.datum111.translatedRoot
  t2 := Elkies28.K28R059.datum112.translatedRoot
  exponent := Elkies28.K28R059.datum110.exponent
  root0 := Elkies28.K28R059.datum110.root
  root1 := Elkies28.K28R059.datum111.root
  root2 := Elkies28.K28R059.datum112.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135622)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11927, by decide⟩ ⟨11928, by decide⟩ ⟨11929, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135622) = [(11927, 2), (11928, 2), (11929, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum110 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum111 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum112 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R059.datum110 (mem059 Elkies28.K28R059.datum110 hm0) ⟨11927, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R059.datum111 (mem059 Elkies28.K28R059.datum111 hm1) ⟨11928, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R059.datum112 (mem059 Elkies28.K28R059.datum112 hm2) ⟨11929, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135622

namespace Row135623
local instance : Fact (Nat.Prime 127163) := ⟨Elkies28.K28R059.datum115.prime⟩
noncomputable def split : SplitData 127163 where
  t0 := Elkies28.K28R059.datum115.translatedRoot
  t1 := Elkies28.K28R059.datum116.translatedRoot
  t2 := Elkies28.K28R059.datum117.translatedRoot
  exponent := Elkies28.K28R059.datum115.exponent
  root0 := Elkies28.K28R059.datum115.root
  root1 := Elkies28.K28R059.datum116.root
  root2 := Elkies28.K28R059.datum117.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135623)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11932, by decide⟩ ⟨11933, by decide⟩ ⟨11934, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135623) = [(11932, 2), (11933, 2), (11934, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum115 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum116 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum117 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R059.datum115 (mem059 Elkies28.K28R059.datum115 hm0) ⟨11932, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R059.datum116 (mem059 Elkies28.K28R059.datum116 hm1) ⟨11933, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R059.datum117 (mem059 Elkies28.K28R059.datum117 hm2) ⟨11934, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135623

namespace Row135624
local instance : Fact (Nat.Prime 127271) := ⟨Elkies28.K28R059.datum122.prime⟩
noncomputable def split : SplitData 127271 where
  t0 := Elkies28.K28R059.datum122.translatedRoot
  t1 := Elkies28.K28R059.datum123.translatedRoot
  t2 := Elkies28.K28R059.datum124.translatedRoot
  exponent := Elkies28.K28R059.datum122.exponent
  root0 := Elkies28.K28R059.datum122.root
  root1 := Elkies28.K28R059.datum123.root
  root2 := Elkies28.K28R059.datum124.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135624)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11939, by decide⟩ ⟨11940, by decide⟩ ⟨11941, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135624) = [(11939, 2), (11940, 2), (11941, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum122 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum123 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum124 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R059.datum122 (mem059 Elkies28.K28R059.datum122 hm0) ⟨11939, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R059.datum123 (mem059 Elkies28.K28R059.datum123 hm1) ⟨11940, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R059.datum124 (mem059 Elkies28.K28R059.datum124 hm2) ⟨11941, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135624

namespace Row135625
local instance : Fact (Nat.Prime 127277) := ⟨Elkies28.K28R059.datum125.prime⟩
noncomputable def split : SplitData 127277 where
  t0 := Elkies28.K28R059.datum125.translatedRoot
  t1 := Elkies28.K28R059.datum126.translatedRoot
  t2 := Elkies28.K28R059.datum127.translatedRoot
  exponent := Elkies28.K28R059.datum125.exponent
  root0 := Elkies28.K28R059.datum125.root
  root1 := Elkies28.K28R059.datum126.root
  root2 := Elkies28.K28R059.datum127.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135625)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11942, by decide⟩ ⟨11943, by decide⟩ ⟨11944, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135625) = [(11942, 2), (11943, 2), (11944, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum125 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum126 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum127 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R059.datum125 (mem059 Elkies28.K28R059.datum125 hm0) ⟨11942, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R059.datum126 (mem059 Elkies28.K28R059.datum126 hm1) ⟨11943, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R059.datum127 (mem059 Elkies28.K28R059.datum127 hm2) ⟨11944, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135625

namespace Row135626
local instance : Fact (Nat.Prime 127297) := ⟨Elkies28.K28R059.datum129.prime⟩
noncomputable def split : SplitData 127297 where
  t0 := Elkies28.K28R059.datum129.translatedRoot
  t1 := Elkies28.K28R059.datum130.translatedRoot
  t2 := Elkies28.K28R059.datum131.translatedRoot
  exponent := Elkies28.K28R059.datum129.exponent
  root0 := Elkies28.K28R059.datum129.root
  root1 := Elkies28.K28R059.datum130.root
  root2 := Elkies28.K28R059.datum131.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135626)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11946, by decide⟩ ⟨11947, by decide⟩ ⟨11948, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135626) = [(11946, 2), (11947, 2), (11948, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum129 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum130 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum131 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R059.datum129 (mem059 Elkies28.K28R059.datum129 hm0) ⟨11946, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R059.datum130 (mem059 Elkies28.K28R059.datum130 hm1) ⟨11947, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R059.datum131 (mem059 Elkies28.K28R059.datum131 hm2) ⟨11948, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135626

namespace Row135627
local instance : Fact (Nat.Prime 127301) := ⟨Elkies28.K28R059.datum132.prime⟩
noncomputable def split : SplitData 127301 where
  t0 := Elkies28.K28R059.datum132.translatedRoot
  t1 := Elkies28.K28R059.datum133.translatedRoot
  t2 := Elkies28.K28R059.datum134.translatedRoot
  exponent := Elkies28.K28R059.datum132.exponent
  root0 := Elkies28.K28R059.datum132.root
  root1 := Elkies28.K28R059.datum133.root
  root2 := Elkies28.K28R059.datum134.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135627)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11949, by decide⟩ ⟨11950, by decide⟩ ⟨11951, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135627) = [(11949, 2), (11950, 2), (11951, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum132 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum133 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum134 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R059.datum132 (mem059 Elkies28.K28R059.datum132 hm0) ⟨11949, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R059.datum133 (mem059 Elkies28.K28R059.datum133 hm1) ⟨11950, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R059.datum134 (mem059 Elkies28.K28R059.datum134 hm2) ⟨11951, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135627

namespace Row135628
local instance : Fact (Nat.Prime 127403) := ⟨Elkies28.K28R059.datum139.prime⟩
noncomputable def split : SplitData 127403 where
  t0 := Elkies28.K28R059.datum139.translatedRoot
  t1 := Elkies28.K28R059.datum140.translatedRoot
  t2 := Elkies28.K28R059.datum141.translatedRoot
  exponent := Elkies28.K28R059.datum139.exponent
  root0 := Elkies28.K28R059.datum139.root
  root1 := Elkies28.K28R059.datum140.root
  root2 := Elkies28.K28R059.datum141.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135628)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11956, by decide⟩ ⟨11957, by decide⟩ ⟨11958, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135628) = [(11956, 2), (11957, 2), (11958, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum139 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum140 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum141 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R059.datum139 (mem059 Elkies28.K28R059.datum139 hm0) ⟨11956, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R059.datum140 (mem059 Elkies28.K28R059.datum140 hm1) ⟨11957, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R059.datum141 (mem059 Elkies28.K28R059.datum141 hm2) ⟨11958, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135628

namespace Row135629
local instance : Fact (Nat.Prime 127447) := ⟨Elkies28.K28R059.datum143.prime⟩
noncomputable def split : SplitData 127447 where
  t0 := Elkies28.K28R059.datum143.translatedRoot
  t1 := Elkies28.K28R059.datum144.translatedRoot
  t2 := Elkies28.K28R059.datum145.translatedRoot
  exponent := Elkies28.K28R059.datum143.exponent
  root0 := Elkies28.K28R059.datum143.root
  root1 := Elkies28.K28R059.datum144.root
  root2 := Elkies28.K28R059.datum145.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135629)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11960, by decide⟩ ⟨11961, by decide⟩ ⟨11962, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135629) = [(11960, 2), (11961, 2), (11962, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum143 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum144 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum145 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R059.datum143 (mem059 Elkies28.K28R059.datum143 hm0) ⟨11960, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R059.datum144 (mem059 Elkies28.K28R059.datum144 hm1) ⟨11961, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R059.datum145 (mem059 Elkies28.K28R059.datum145 hm2) ⟨11962, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135629

namespace Row135630
local instance : Fact (Nat.Prime 127453) := ⟨Elkies28.K28R059.datum146.prime⟩
noncomputable def split : SplitData 127453 where
  t0 := Elkies28.K28R059.datum146.translatedRoot
  t1 := Elkies28.K28R059.datum147.translatedRoot
  t2 := Elkies28.K28R059.datum148.translatedRoot
  exponent := Elkies28.K28R059.datum146.exponent
  root0 := Elkies28.K28R059.datum146.root
  root1 := Elkies28.K28R059.datum147.root
  root2 := Elkies28.K28R059.datum148.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135630)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11963, by decide⟩ ⟨11964, by decide⟩ ⟨11965, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135630) = [(11963, 2), (11964, 2), (11965, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum146 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum147 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum148 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R059.datum146 (mem059 Elkies28.K28R059.datum146 hm0) ⟨11963, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R059.datum147 (mem059 Elkies28.K28R059.datum147 hm1) ⟨11964, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R059.datum148 (mem059 Elkies28.K28R059.datum148 hm2) ⟨11965, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135630

namespace Row135631
local instance : Fact (Nat.Prime 127529) := ⟨Elkies28.K28R059.datum153.prime⟩
noncomputable def split : SplitData 127529 where
  t0 := Elkies28.K28R059.datum153.translatedRoot
  t1 := Elkies28.K28R059.datum154.translatedRoot
  t2 := Elkies28.K28R059.datum155.translatedRoot
  exponent := Elkies28.K28R059.datum153.exponent
  root0 := Elkies28.K28R059.datum153.root
  root1 := Elkies28.K28R059.datum154.root
  root2 := Elkies28.K28R059.datum155.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135631)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11970, by decide⟩ ⟨11971, by decide⟩ ⟨11972, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135631) = [(11970, 2), (11971, 2), (11972, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum153 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum154 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum155 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R059.datum153 (mem059 Elkies28.K28R059.datum153 hm0) ⟨11970, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R059.datum154 (mem059 Elkies28.K28R059.datum154 hm1) ⟨11971, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R059.datum155 (mem059 Elkies28.K28R059.datum155 hm2) ⟨11972, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135631

namespace Row135632
local instance : Fact (Nat.Prime 127607) := ⟨Elkies28.K28R059.datum161.prime⟩
noncomputable def split : SplitData 127607 where
  t0 := Elkies28.K28R059.datum161.translatedRoot
  t1 := Elkies28.K28R059.datum162.translatedRoot
  t2 := Elkies28.K28R059.datum163.translatedRoot
  exponent := Elkies28.K28R059.datum161.exponent
  root0 := Elkies28.K28R059.datum161.root
  root1 := Elkies28.K28R059.datum162.root
  root2 := Elkies28.K28R059.datum163.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135632)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11978, by decide⟩ ⟨11979, by decide⟩ ⟨11980, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135632) = [(11978, 2), (11979, 2), (11980, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum161 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum162 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum163 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R059.datum161 (mem059 Elkies28.K28R059.datum161 hm0) ⟨11978, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R059.datum162 (mem059 Elkies28.K28R059.datum162 hm1) ⟨11979, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R059.datum163 (mem059 Elkies28.K28R059.datum163 hm2) ⟨11980, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135632

namespace Row135633
local instance : Fact (Nat.Prime 127679) := ⟨Elkies28.K28R059.datum168.prime⟩
noncomputable def split : SplitData 127679 where
  t0 := Elkies28.K28R059.datum168.translatedRoot
  t1 := Elkies28.K28R059.datum169.translatedRoot
  t2 := Elkies28.K28R059.datum170.translatedRoot
  exponent := Elkies28.K28R059.datum168.exponent
  root0 := Elkies28.K28R059.datum168.root
  root1 := Elkies28.K28R059.datum169.root
  root2 := Elkies28.K28R059.datum170.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135633)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11985, by decide⟩ ⟨11986, by decide⟩ ⟨11987, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135633) = [(11985, 2), (11986, 2), (11987, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum168 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum169 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum170 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R059.datum168 (mem059 Elkies28.K28R059.datum168 hm0) ⟨11985, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R059.datum169 (mem059 Elkies28.K28R059.datum169 hm1) ⟨11986, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R059.datum170 (mem059 Elkies28.K28R059.datum170 hm2) ⟨11987, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135633

namespace Row135634
local instance : Fact (Nat.Prime 127843) := ⟨Elkies28.K28R059.datum180.prime⟩
noncomputable def split : SplitData 127843 where
  t0 := Elkies28.K28R059.datum180.translatedRoot
  t1 := Elkies28.K28R059.datum181.translatedRoot
  t2 := Elkies28.K28R059.datum182.translatedRoot
  exponent := Elkies28.K28R059.datum180.exponent
  root0 := Elkies28.K28R059.datum180.root
  root1 := Elkies28.K28R059.datum181.root
  root2 := Elkies28.K28R059.datum182.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135634)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨11997, by decide⟩ ⟨11998, by decide⟩ ⟨11999, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135634) = [(11997, 2), (11998, 2), (11999, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum180 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum181 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum182 ∈ Elkies28.K28C059.rawData := by simp [Elkies28.K28C059.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R059.datum180 (mem059 Elkies28.K28R059.datum180 hm0) ⟨11997, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R059.datum181 (mem059 Elkies28.K28R059.datum181 hm1) ⟨11998, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R059.datum182 (mem059 Elkies28.K28R059.datum182 hm2) ⟨11999, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135634

namespace Row135635
local instance : Fact (Nat.Prime 127849) := ⟨Elkies28.K28R059.datum183.prime⟩
noncomputable def split : SplitData 127849 where
  t0 := Elkies28.K28R059.datum183.translatedRoot
  t1 := Elkies28.K28R059.datum184.translatedRoot
  t2 := Elkies28.K28R059.datum185.translatedRoot
  exponent := Elkies28.K28R059.datum183.exponent
  root0 := Elkies28.K28R059.datum183.root
  root1 := Elkies28.K28R059.datum184.root
  root2 := Elkies28.K28R059.datum185.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135635)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12000, by decide⟩ ⟨12001, by decide⟩ ⟨12002, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135635) = [(12000, 2), (12001, 2), (12002, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum183 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum184 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R059.datum185 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R059.datum183 (mem060 Elkies28.K28R059.datum183 hm0) ⟨12000, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R059.datum184 (mem060 Elkies28.K28R059.datum184 hm1) ⟨12001, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R059.datum185 (mem060 Elkies28.K28R059.datum185 hm2) ⟨12002, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135635

namespace Row135636
local instance : Fact (Nat.Prime 128153) := ⟨Elkies28.K28R060.datum003.prime⟩
noncomputable def split : SplitData 128153 where
  t0 := Elkies28.K28R060.datum003.translatedRoot
  t1 := Elkies28.K28R060.datum004.translatedRoot
  t2 := Elkies28.K28R060.datum005.translatedRoot
  exponent := Elkies28.K28R060.datum003.exponent
  root0 := Elkies28.K28R060.datum003.root
  root1 := Elkies28.K28R060.datum004.root
  root2 := Elkies28.K28R060.datum005.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135636)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12020, by decide⟩ ⟨12021, by decide⟩ ⟨12022, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135636) = [(12020, 2), (12021, 2), (12022, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum003 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum004 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum005 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R060.datum003 (mem060 Elkies28.K28R060.datum003 hm0) ⟨12020, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R060.datum004 (mem060 Elkies28.K28R060.datum004 hm1) ⟨12021, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R060.datum005 (mem060 Elkies28.K28R060.datum005 hm2) ⟨12022, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135636

namespace Row135637
local instance : Fact (Nat.Prime 128237) := ⟨Elkies28.K28R060.datum011.prime⟩
noncomputable def split : SplitData 128237 where
  t0 := Elkies28.K28R060.datum011.translatedRoot
  t1 := Elkies28.K28R060.datum012.translatedRoot
  t2 := Elkies28.K28R060.datum013.translatedRoot
  exponent := Elkies28.K28R060.datum011.exponent
  root0 := Elkies28.K28R060.datum011.root
  root1 := Elkies28.K28R060.datum012.root
  root2 := Elkies28.K28R060.datum013.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135637)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12028, by decide⟩ ⟨12029, by decide⟩ ⟨12030, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135637) = [(12028, 2), (12029, 2), (12030, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum011 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum012 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum013 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R060.datum011 (mem060 Elkies28.K28R060.datum011 hm0) ⟨12028, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R060.datum012 (mem060 Elkies28.K28R060.datum012 hm1) ⟨12029, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R060.datum013 (mem060 Elkies28.K28R060.datum013 hm2) ⟨12030, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135637

namespace Row135638
local instance : Fact (Nat.Prime 128311) := ⟨Elkies28.K28R060.datum015.prime⟩
noncomputable def split : SplitData 128311 where
  t0 := Elkies28.K28R060.datum015.translatedRoot
  t1 := Elkies28.K28R060.datum016.translatedRoot
  t2 := Elkies28.K28R060.datum017.translatedRoot
  exponent := Elkies28.K28R060.datum015.exponent
  root0 := Elkies28.K28R060.datum015.root
  root1 := Elkies28.K28R060.datum016.root
  root2 := Elkies28.K28R060.datum017.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135638)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12032, by decide⟩ ⟨12033, by decide⟩ ⟨12034, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135638) = [(12032, 2), (12033, 2), (12034, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum015 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum016 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum017 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R060.datum015 (mem060 Elkies28.K28R060.datum015 hm0) ⟨12032, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R060.datum016 (mem060 Elkies28.K28R060.datum016 hm1) ⟨12033, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R060.datum017 (mem060 Elkies28.K28R060.datum017 hm2) ⟨12034, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135638

namespace Row135639
local instance : Fact (Nat.Prime 128377) := ⟨Elkies28.K28R060.datum024.prime⟩
noncomputable def split : SplitData 128377 where
  t0 := Elkies28.K28R060.datum024.translatedRoot
  t1 := Elkies28.K28R060.datum025.translatedRoot
  t2 := Elkies28.K28R060.datum026.translatedRoot
  exponent := Elkies28.K28R060.datum024.exponent
  root0 := Elkies28.K28R060.datum024.root
  root1 := Elkies28.K28R060.datum025.root
  root2 := Elkies28.K28R060.datum026.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135639)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12041, by decide⟩ ⟨12042, by decide⟩ ⟨12043, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135639) = [(12041, 2), (12042, 2), (12043, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum024 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum025 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum026 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R060.datum024 (mem060 Elkies28.K28R060.datum024 hm0) ⟨12041, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R060.datum025 (mem060 Elkies28.K28R060.datum025 hm1) ⟨12042, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R060.datum026 (mem060 Elkies28.K28R060.datum026 hm2) ⟨12043, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135639

namespace Row135640
local instance : Fact (Nat.Prime 128461) := ⟨Elkies28.K28R060.datum032.prime⟩
noncomputable def split : SplitData 128461 where
  t0 := Elkies28.K28R060.datum032.translatedRoot
  t1 := Elkies28.K28R060.datum033.translatedRoot
  t2 := Elkies28.K28R060.datum034.translatedRoot
  exponent := Elkies28.K28R060.datum032.exponent
  root0 := Elkies28.K28R060.datum032.root
  root1 := Elkies28.K28R060.datum033.root
  root2 := Elkies28.K28R060.datum034.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135640)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12049, by decide⟩ ⟨12050, by decide⟩ ⟨12051, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135640) = [(12049, 2), (12050, 2), (12051, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum032 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum033 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum034 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R060.datum032 (mem060 Elkies28.K28R060.datum032 hm0) ⟨12049, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R060.datum033 (mem060 Elkies28.K28R060.datum033 hm1) ⟨12050, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R060.datum034 (mem060 Elkies28.K28R060.datum034 hm2) ⟨12051, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135640

namespace Row135641
local instance : Fact (Nat.Prime 128489) := ⟨Elkies28.K28R060.datum037.prime⟩
noncomputable def split : SplitData 128489 where
  t0 := Elkies28.K28R060.datum037.translatedRoot
  t1 := Elkies28.K28R060.datum038.translatedRoot
  t2 := Elkies28.K28R060.datum039.translatedRoot
  exponent := Elkies28.K28R060.datum037.exponent
  root0 := Elkies28.K28R060.datum037.root
  root1 := Elkies28.K28R060.datum038.root
  root2 := Elkies28.K28R060.datum039.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135641)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12054, by decide⟩ ⟨12055, by decide⟩ ⟨12056, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135641) = [(12054, 2), (12055, 2), (12056, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum037 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum038 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum039 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R060.datum037 (mem060 Elkies28.K28R060.datum037 hm0) ⟨12054, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R060.datum038 (mem060 Elkies28.K28R060.datum038 hm1) ⟨12055, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R060.datum039 (mem060 Elkies28.K28R060.datum039 hm2) ⟨12056, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135641

namespace Row135642
local instance : Fact (Nat.Prime 128521) := ⟨Elkies28.K28R060.datum040.prime⟩
noncomputable def split : SplitData 128521 where
  t0 := Elkies28.K28R060.datum040.translatedRoot
  t1 := Elkies28.K28R060.datum041.translatedRoot
  t2 := Elkies28.K28R060.datum042.translatedRoot
  exponent := Elkies28.K28R060.datum040.exponent
  root0 := Elkies28.K28R060.datum040.root
  root1 := Elkies28.K28R060.datum041.root
  root2 := Elkies28.K28R060.datum042.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135642)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12057, by decide⟩ ⟨12058, by decide⟩ ⟨12059, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135642) = [(12057, 2), (12058, 2), (12059, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum040 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum041 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum042 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R060.datum040 (mem060 Elkies28.K28R060.datum040 hm0) ⟨12057, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R060.datum041 (mem060 Elkies28.K28R060.datum041 hm1) ⟨12058, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R060.datum042 (mem060 Elkies28.K28R060.datum042 hm2) ⟨12059, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135642

namespace Row135643
local instance : Fact (Nat.Prime 128669) := ⟨Elkies28.K28R060.datum049.prime⟩
noncomputable def split : SplitData 128669 where
  t0 := Elkies28.K28R060.datum049.translatedRoot
  t1 := Elkies28.K28R060.datum050.translatedRoot
  t2 := Elkies28.K28R060.datum051.translatedRoot
  exponent := Elkies28.K28R060.datum049.exponent
  root0 := Elkies28.K28R060.datum049.root
  root1 := Elkies28.K28R060.datum050.root
  root2 := Elkies28.K28R060.datum051.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135643)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12066, by decide⟩ ⟨12067, by decide⟩ ⟨12068, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135643) = [(12066, 2), (12067, 2), (12068, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum049 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum050 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum051 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R060.datum049 (mem060 Elkies28.K28R060.datum049 hm0) ⟨12066, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R060.datum050 (mem060 Elkies28.K28R060.datum050 hm1) ⟨12067, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R060.datum051 (mem060 Elkies28.K28R060.datum051 hm2) ⟨12068, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135643

namespace Row135644
local instance : Fact (Nat.Prime 128693) := ⟨Elkies28.K28R060.datum053.prime⟩
noncomputable def split : SplitData 128693 where
  t0 := Elkies28.K28R060.datum053.translatedRoot
  t1 := Elkies28.K28R060.datum054.translatedRoot
  t2 := Elkies28.K28R060.datum055.translatedRoot
  exponent := Elkies28.K28R060.datum053.exponent
  root0 := Elkies28.K28R060.datum053.root
  root1 := Elkies28.K28R060.datum054.root
  root2 := Elkies28.K28R060.datum055.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135644)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12070, by decide⟩ ⟨12071, by decide⟩ ⟨12072, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135644) = [(12070, 2), (12071, 2), (12072, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum053 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum054 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum055 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R060.datum053 (mem060 Elkies28.K28R060.datum053 hm0) ⟨12070, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R060.datum054 (mem060 Elkies28.K28R060.datum054 hm1) ⟨12071, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R060.datum055 (mem060 Elkies28.K28R060.datum055 hm2) ⟨12072, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135644

namespace Row135645
local instance : Fact (Nat.Prime 128749) := ⟨Elkies28.K28R060.datum057.prime⟩
noncomputable def split : SplitData 128749 where
  t0 := Elkies28.K28R060.datum057.translatedRoot
  t1 := Elkies28.K28R060.datum058.translatedRoot
  t2 := Elkies28.K28R060.datum059.translatedRoot
  exponent := Elkies28.K28R060.datum057.exponent
  root0 := Elkies28.K28R060.datum057.root
  root1 := Elkies28.K28R060.datum058.root
  root2 := Elkies28.K28R060.datum059.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135645)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12074, by decide⟩ ⟨12075, by decide⟩ ⟨12076, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135645) = [(12074, 2), (12075, 2), (12076, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum057 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum058 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum059 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R060.datum057 (mem060 Elkies28.K28R060.datum057 hm0) ⟨12074, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R060.datum058 (mem060 Elkies28.K28R060.datum058 hm1) ⟨12075, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R060.datum059 (mem060 Elkies28.K28R060.datum059 hm2) ⟨12076, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135645

namespace Row135646
local instance : Fact (Nat.Prime 128861) := ⟨Elkies28.K28R060.datum066.prime⟩
noncomputable def split : SplitData 128861 where
  t0 := Elkies28.K28R060.datum066.translatedRoot
  t1 := Elkies28.K28R060.datum067.translatedRoot
  t2 := Elkies28.K28R060.datum068.translatedRoot
  exponent := Elkies28.K28R060.datum066.exponent
  root0 := Elkies28.K28R060.datum066.root
  root1 := Elkies28.K28R060.datum067.root
  root2 := Elkies28.K28R060.datum068.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135646)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12083, by decide⟩ ⟨12084, by decide⟩ ⟨12085, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135646) = [(12083, 2), (12084, 2), (12085, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum066 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum067 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum068 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R060.datum066 (mem060 Elkies28.K28R060.datum066 hm0) ⟨12083, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R060.datum067 (mem060 Elkies28.K28R060.datum067 hm1) ⟨12084, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R060.datum068 (mem060 Elkies28.K28R060.datum068 hm2) ⟨12085, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135646

namespace Row135647
local instance : Fact (Nat.Prime 128939) := ⟨Elkies28.K28R060.datum072.prime⟩
noncomputable def split : SplitData 128939 where
  t0 := Elkies28.K28R060.datum072.translatedRoot
  t1 := Elkies28.K28R060.datum073.translatedRoot
  t2 := Elkies28.K28R060.datum074.translatedRoot
  exponent := Elkies28.K28R060.datum072.exponent
  root0 := Elkies28.K28R060.datum072.root
  root1 := Elkies28.K28R060.datum073.root
  root2 := Elkies28.K28R060.datum074.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135647)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12089, by decide⟩ ⟨12090, by decide⟩ ⟨12091, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135647) = [(12089, 2), (12090, 2), (12091, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum072 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum073 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum074 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R060.datum072 (mem060 Elkies28.K28R060.datum072 hm0) ⟨12089, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R060.datum073 (mem060 Elkies28.K28R060.datum073 hm1) ⟨12090, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R060.datum074 (mem060 Elkies28.K28R060.datum074 hm2) ⟨12091, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135647

def part000 : List (Fin 149155) := [rowFin 135548, rowFin 135549, rowFin 135550, rowFin 135551, rowFin 135552, rowFin 135553, rowFin 135554, rowFin 135555, rowFin 135556, rowFin 135557]

def part001 : List (Fin 149155) := [rowFin 135558, rowFin 135559, rowFin 135560, rowFin 135561, rowFin 135562, rowFin 135563, rowFin 135564, rowFin 135565, rowFin 135566, rowFin 135567]

def part002 : List (Fin 149155) := [rowFin 135568, rowFin 135569, rowFin 135570, rowFin 135571, rowFin 135572, rowFin 135573, rowFin 135574, rowFin 135575, rowFin 135576, rowFin 135577]

def part003 : List (Fin 149155) := [rowFin 135578, rowFin 135579, rowFin 135580, rowFin 135581, rowFin 135582, rowFin 135583, rowFin 135584, rowFin 135585, rowFin 135586, rowFin 135587]

def part004 : List (Fin 149155) := [rowFin 135588, rowFin 135589, rowFin 135590, rowFin 135591, rowFin 135592, rowFin 135593, rowFin 135594, rowFin 135595, rowFin 135596, rowFin 135597]

def part005 : List (Fin 149155) := [rowFin 135598, rowFin 135599, rowFin 135600, rowFin 135601, rowFin 135602, rowFin 135603, rowFin 135604, rowFin 135605, rowFin 135606, rowFin 135607]

def part006 : List (Fin 149155) := [rowFin 135608, rowFin 135609, rowFin 135610, rowFin 135611, rowFin 135612, rowFin 135613, rowFin 135614, rowFin 135615, rowFin 135616, rowFin 135617]

def part007 : List (Fin 149155) := [rowFin 135618, rowFin 135619, rowFin 135620, rowFin 135621, rowFin 135622, rowFin 135623, rowFin 135624, rowFin 135625, rowFin 135626, rowFin 135627]

def part008 : List (Fin 149155) := [rowFin 135628, rowFin 135629, rowFin 135630, rowFin 135631, rowFin 135632, rowFin 135633, rowFin 135634, rowFin 135635, rowFin 135636, rowFin 135637]

def part009 : List (Fin 149155) := [rowFin 135638, rowFin 135639, rowFin 135640, rowFin 135641, rowFin 135642, rowFin 135643, rowFin 135644, rowFin 135645, rowFin 135646, rowFin 135647]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135548.done (And.intro Row135549.done (And.intro Row135550.done (And.intro Row135551.done (And.intro Row135552.done (And.intro Row135553.done (And.intro Row135554.done (And.intro Row135555.done (And.intro Row135556.done (Row135557.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135558.done (And.intro Row135559.done (And.intro Row135560.done (And.intro Row135561.done (And.intro Row135562.done (And.intro Row135563.done (And.intro Row135564.done (And.intro Row135565.done (And.intro Row135566.done (Row135567.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135568.done (And.intro Row135569.done (And.intro Row135570.done (And.intro Row135571.done (And.intro Row135572.done (And.intro Row135573.done (And.intro Row135574.done (And.intro Row135575.done (And.intro Row135576.done (Row135577.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135578.done (And.intro Row135579.done (And.intro Row135580.done (And.intro Row135581.done (And.intro Row135582.done (And.intro Row135583.done (And.intro Row135584.done (And.intro Row135585.done (And.intro Row135586.done (Row135587.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135588.done (And.intro Row135589.done (And.intro Row135590.done (And.intro Row135591.done (And.intro Row135592.done (And.intro Row135593.done (And.intro Row135594.done (And.intro Row135595.done (And.intro Row135596.done (Row135597.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135598.done (And.intro Row135599.done (And.intro Row135600.done (And.intro Row135601.done (And.intro Row135602.done (And.intro Row135603.done (And.intro Row135604.done (And.intro Row135605.done (And.intro Row135606.done (Row135607.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135608.done (And.intro Row135609.done (And.intro Row135610.done (And.intro Row135611.done (And.intro Row135612.done (And.intro Row135613.done (And.intro Row135614.done (And.intro Row135615.done (And.intro Row135616.done (Row135617.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135618.done (And.intro Row135619.done (And.intro Row135620.done (And.intro Row135621.done (And.intro Row135622.done (And.intro Row135623.done (And.intro Row135624.done (And.intro Row135625.done (And.intro Row135626.done (Row135627.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135628.done (And.intro Row135629.done (And.intro Row135630.done (And.intro Row135631.done (And.intro Row135632.done (And.intro Row135633.done (And.intro Row135634.done (And.intro Row135635.done (And.intro Row135636.done (Row135637.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135638.done (And.intro Row135639.done (And.intro Row135640.done (And.intro Row135641.done (And.intro Row135642.done (And.intro Row135643.done (And.intro Row135644.done (And.intro Row135645.done (And.intro Row135646.done (Row135647.done)))))))))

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
end Elkies28.ScalarShards.G020
