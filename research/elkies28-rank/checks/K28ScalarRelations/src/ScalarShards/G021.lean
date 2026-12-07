import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28R060
import roots.K28R061
import roots.K28R062
import roots.K28R063

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G021
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem060 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C060.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N007.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))

private lemma mem061 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C061.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N007.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))

private lemma mem062 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C062.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N007.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr h)))))))))))))

private lemma mem063 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C063.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N007.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr h))))))))))))

namespace Row135648
local instance : Fact (Nat.Prime 128971) := ⟨Elkies28.K28R060.datum077.prime⟩
noncomputable def split : SplitData 128971 where
  t0 := Elkies28.K28R060.datum077.translatedRoot
  t1 := Elkies28.K28R060.datum078.translatedRoot
  t2 := Elkies28.K28R060.datum079.translatedRoot
  exponent := Elkies28.K28R060.datum077.exponent
  root0 := Elkies28.K28R060.datum077.root
  root1 := Elkies28.K28R060.datum078.root
  root2 := Elkies28.K28R060.datum079.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135648)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12094, by decide⟩ ⟨12095, by decide⟩ ⟨12096, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135648) = [(12094, 2), (12095, 2), (12096, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum077 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum078 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum079 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R060.datum077 (mem060 Elkies28.K28R060.datum077 hm0) ⟨12094, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R060.datum078 (mem060 Elkies28.K28R060.datum078 hm1) ⟨12095, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R060.datum079 (mem060 Elkies28.K28R060.datum079 hm2) ⟨12096, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135648

namespace Row135649
local instance : Fact (Nat.Prime 129001) := ⟨Elkies28.K28R060.datum082.prime⟩
noncomputable def split : SplitData 129001 where
  t0 := Elkies28.K28R060.datum082.translatedRoot
  t1 := Elkies28.K28R060.datum083.translatedRoot
  t2 := Elkies28.K28R060.datum084.translatedRoot
  exponent := Elkies28.K28R060.datum082.exponent
  root0 := Elkies28.K28R060.datum082.root
  root1 := Elkies28.K28R060.datum083.root
  root2 := Elkies28.K28R060.datum084.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135649)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12099, by decide⟩ ⟨12100, by decide⟩ ⟨12101, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135649) = [(12099, 2), (12100, 2), (12101, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum082 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum083 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum084 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R060.datum082 (mem060 Elkies28.K28R060.datum082 hm0) ⟨12099, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R060.datum083 (mem060 Elkies28.K28R060.datum083 hm1) ⟨12100, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R060.datum084 (mem060 Elkies28.K28R060.datum084 hm2) ⟨12101, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135649

namespace Row135650
local instance : Fact (Nat.Prime 129097) := ⟨Elkies28.K28R060.datum089.prime⟩
noncomputable def split : SplitData 129097 where
  t0 := Elkies28.K28R060.datum089.translatedRoot
  t1 := Elkies28.K28R060.datum090.translatedRoot
  t2 := Elkies28.K28R060.datum091.translatedRoot
  exponent := Elkies28.K28R060.datum089.exponent
  root0 := Elkies28.K28R060.datum089.root
  root1 := Elkies28.K28R060.datum090.root
  root2 := Elkies28.K28R060.datum091.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135650)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12106, by decide⟩ ⟨12107, by decide⟩ ⟨12108, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135650) = [(12106, 2), (12107, 2), (12108, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum089 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum090 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum091 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R060.datum089 (mem060 Elkies28.K28R060.datum089 hm0) ⟨12106, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R060.datum090 (mem060 Elkies28.K28R060.datum090 hm1) ⟨12107, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R060.datum091 (mem060 Elkies28.K28R060.datum091 hm2) ⟨12108, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135650

namespace Row135651
local instance : Fact (Nat.Prime 129209) := ⟨Elkies28.K28R060.datum096.prime⟩
noncomputable def split : SplitData 129209 where
  t0 := Elkies28.K28R060.datum096.translatedRoot
  t1 := Elkies28.K28R060.datum097.translatedRoot
  t2 := Elkies28.K28R060.datum098.translatedRoot
  exponent := Elkies28.K28R060.datum096.exponent
  root0 := Elkies28.K28R060.datum096.root
  root1 := Elkies28.K28R060.datum097.root
  root2 := Elkies28.K28R060.datum098.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135651)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12113, by decide⟩ ⟨12114, by decide⟩ ⟨12115, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135651) = [(12113, 2), (12114, 2), (12115, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum096 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum097 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum098 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R060.datum096 (mem060 Elkies28.K28R060.datum096 hm0) ⟨12113, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R060.datum097 (mem060 Elkies28.K28R060.datum097 hm1) ⟨12114, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R060.datum098 (mem060 Elkies28.K28R060.datum098 hm2) ⟨12115, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135651

namespace Row135652
local instance : Fact (Nat.Prime 129223) := ⟨Elkies28.K28R060.datum100.prime⟩
noncomputable def split : SplitData 129223 where
  t0 := Elkies28.K28R060.datum100.translatedRoot
  t1 := Elkies28.K28R060.datum101.translatedRoot
  t2 := Elkies28.K28R060.datum102.translatedRoot
  exponent := Elkies28.K28R060.datum100.exponent
  root0 := Elkies28.K28R060.datum100.root
  root1 := Elkies28.K28R060.datum101.root
  root2 := Elkies28.K28R060.datum102.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135652)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12117, by decide⟩ ⟨12118, by decide⟩ ⟨12119, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135652) = [(12117, 2), (12118, 2), (12119, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum100 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum101 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum102 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R060.datum100 (mem060 Elkies28.K28R060.datum100 hm0) ⟨12117, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R060.datum101 (mem060 Elkies28.K28R060.datum101 hm1) ⟨12118, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R060.datum102 (mem060 Elkies28.K28R060.datum102 hm2) ⟨12119, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135652

namespace Row135653
local instance : Fact (Nat.Prime 129229) := ⟨Elkies28.K28R060.datum103.prime⟩
noncomputable def split : SplitData 129229 where
  t0 := Elkies28.K28R060.datum103.translatedRoot
  t1 := Elkies28.K28R060.datum104.translatedRoot
  t2 := Elkies28.K28R060.datum105.translatedRoot
  exponent := Elkies28.K28R060.datum103.exponent
  root0 := Elkies28.K28R060.datum103.root
  root1 := Elkies28.K28R060.datum104.root
  root2 := Elkies28.K28R060.datum105.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135653)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12120, by decide⟩ ⟨12121, by decide⟩ ⟨12122, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135653) = [(12120, 2), (12121, 2), (12122, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum103 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum104 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum105 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R060.datum103 (mem060 Elkies28.K28R060.datum103 hm0) ⟨12120, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R060.datum104 (mem060 Elkies28.K28R060.datum104 hm1) ⟨12121, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R060.datum105 (mem060 Elkies28.K28R060.datum105 hm2) ⟨12122, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135653

namespace Row135654
local instance : Fact (Nat.Prime 129277) := ⟨Elkies28.K28R060.datum107.prime⟩
noncomputable def split : SplitData 129277 where
  t0 := Elkies28.K28R060.datum107.translatedRoot
  t1 := Elkies28.K28R060.datum108.translatedRoot
  t2 := Elkies28.K28R060.datum109.translatedRoot
  exponent := Elkies28.K28R060.datum107.exponent
  root0 := Elkies28.K28R060.datum107.root
  root1 := Elkies28.K28R060.datum108.root
  root2 := Elkies28.K28R060.datum109.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135654)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12124, by decide⟩ ⟨12125, by decide⟩ ⟨12126, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135654) = [(12124, 2), (12125, 2), (12126, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum107 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum108 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum109 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R060.datum107 (mem060 Elkies28.K28R060.datum107 hm0) ⟨12124, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R060.datum108 (mem060 Elkies28.K28R060.datum108 hm1) ⟨12125, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R060.datum109 (mem060 Elkies28.K28R060.datum109 hm2) ⟨12126, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135654

namespace Row135655
local instance : Fact (Nat.Prime 129293) := ⟨Elkies28.K28R060.datum112.prime⟩
noncomputable def split : SplitData 129293 where
  t0 := Elkies28.K28R060.datum112.translatedRoot
  t1 := Elkies28.K28R060.datum113.translatedRoot
  t2 := Elkies28.K28R060.datum114.translatedRoot
  exponent := Elkies28.K28R060.datum112.exponent
  root0 := Elkies28.K28R060.datum112.root
  root1 := Elkies28.K28R060.datum113.root
  root2 := Elkies28.K28R060.datum114.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135655)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12129, by decide⟩ ⟨12130, by decide⟩ ⟨12131, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135655) = [(12129, 2), (12130, 2), (12131, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum112 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum113 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum114 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R060.datum112 (mem060 Elkies28.K28R060.datum112 hm0) ⟨12129, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R060.datum113 (mem060 Elkies28.K28R060.datum113 hm1) ⟨12130, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R060.datum114 (mem060 Elkies28.K28R060.datum114 hm2) ⟨12131, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135655

namespace Row135656
local instance : Fact (Nat.Prime 129439) := ⟨Elkies28.K28R060.datum121.prime⟩
noncomputable def split : SplitData 129439 where
  t0 := Elkies28.K28R060.datum121.translatedRoot
  t1 := Elkies28.K28R060.datum122.translatedRoot
  t2 := Elkies28.K28R060.datum123.translatedRoot
  exponent := Elkies28.K28R060.datum121.exponent
  root0 := Elkies28.K28R060.datum121.root
  root1 := Elkies28.K28R060.datum122.root
  root2 := Elkies28.K28R060.datum123.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135656)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12138, by decide⟩ ⟨12139, by decide⟩ ⟨12140, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135656) = [(12138, 2), (12139, 2), (12140, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum121 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum122 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum123 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R060.datum121 (mem060 Elkies28.K28R060.datum121 hm0) ⟨12138, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R060.datum122 (mem060 Elkies28.K28R060.datum122 hm1) ⟨12139, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R060.datum123 (mem060 Elkies28.K28R060.datum123 hm2) ⟨12140, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135656

namespace Row135657
local instance : Fact (Nat.Prime 129469) := ⟨Elkies28.K28R060.datum126.prime⟩
noncomputable def split : SplitData 129469 where
  t0 := Elkies28.K28R060.datum126.translatedRoot
  t1 := Elkies28.K28R060.datum127.translatedRoot
  t2 := Elkies28.K28R060.datum128.translatedRoot
  exponent := Elkies28.K28R060.datum126.exponent
  root0 := Elkies28.K28R060.datum126.root
  root1 := Elkies28.K28R060.datum127.root
  root2 := Elkies28.K28R060.datum128.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135657)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12143, by decide⟩ ⟨12144, by decide⟩ ⟨12145, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135657) = [(12143, 2), (12144, 2), (12145, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum126 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum127 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum128 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R060.datum126 (mem060 Elkies28.K28R060.datum126 hm0) ⟨12143, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R060.datum127 (mem060 Elkies28.K28R060.datum127 hm1) ⟨12144, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R060.datum128 (mem060 Elkies28.K28R060.datum128 hm2) ⟨12145, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135657

namespace Row135658
local instance : Fact (Nat.Prime 129553) := ⟨Elkies28.K28R060.datum136.prime⟩
noncomputable def split : SplitData 129553 where
  t0 := Elkies28.K28R060.datum136.translatedRoot
  t1 := Elkies28.K28R060.datum137.translatedRoot
  t2 := Elkies28.K28R060.datum138.translatedRoot
  exponent := Elkies28.K28R060.datum136.exponent
  root0 := Elkies28.K28R060.datum136.root
  root1 := Elkies28.K28R060.datum137.root
  root2 := Elkies28.K28R060.datum138.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135658)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12153, by decide⟩ ⟨12154, by decide⟩ ⟨12155, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135658) = [(12153, 2), (12154, 2), (12155, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum136 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum137 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum138 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R060.datum136 (mem060 Elkies28.K28R060.datum136 hm0) ⟨12153, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R060.datum137 (mem060 Elkies28.K28R060.datum137 hm1) ⟨12154, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R060.datum138 (mem060 Elkies28.K28R060.datum138 hm2) ⟨12155, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135658

namespace Row135659
local instance : Fact (Nat.Prime 129593) := ⟨Elkies28.K28R060.datum142.prime⟩
noncomputable def split : SplitData 129593 where
  t0 := Elkies28.K28R060.datum142.translatedRoot
  t1 := Elkies28.K28R060.datum143.translatedRoot
  t2 := Elkies28.K28R060.datum144.translatedRoot
  exponent := Elkies28.K28R060.datum142.exponent
  root0 := Elkies28.K28R060.datum142.root
  root1 := Elkies28.K28R060.datum143.root
  root2 := Elkies28.K28R060.datum144.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135659)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12159, by decide⟩ ⟨12160, by decide⟩ ⟨12161, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135659) = [(12159, 2), (12160, 2), (12161, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum142 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum143 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum144 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R060.datum142 (mem060 Elkies28.K28R060.datum142 hm0) ⟨12159, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R060.datum143 (mem060 Elkies28.K28R060.datum143 hm1) ⟨12160, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R060.datum144 (mem060 Elkies28.K28R060.datum144 hm2) ⟨12161, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135659

namespace Row135660
local instance : Fact (Nat.Prime 129629) := ⟨Elkies28.K28R060.datum146.prime⟩
noncomputable def split : SplitData 129629 where
  t0 := Elkies28.K28R060.datum146.translatedRoot
  t1 := Elkies28.K28R060.datum147.translatedRoot
  t2 := Elkies28.K28R060.datum148.translatedRoot
  exponent := Elkies28.K28R060.datum146.exponent
  root0 := Elkies28.K28R060.datum146.root
  root1 := Elkies28.K28R060.datum147.root
  root2 := Elkies28.K28R060.datum148.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135660)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12163, by decide⟩ ⟨12164, by decide⟩ ⟨12165, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135660) = [(12163, 2), (12164, 2), (12165, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum146 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum147 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum148 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R060.datum146 (mem060 Elkies28.K28R060.datum146 hm0) ⟨12163, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R060.datum147 (mem060 Elkies28.K28R060.datum147 hm1) ⟨12164, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R060.datum148 (mem060 Elkies28.K28R060.datum148 hm2) ⟨12165, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135660

namespace Row135661
local instance : Fact (Nat.Prime 129671) := ⟨Elkies28.K28R060.datum151.prime⟩
noncomputable def split : SplitData 129671 where
  t0 := Elkies28.K28R060.datum151.translatedRoot
  t1 := Elkies28.K28R060.datum152.translatedRoot
  t2 := Elkies28.K28R060.datum153.translatedRoot
  exponent := Elkies28.K28R060.datum151.exponent
  root0 := Elkies28.K28R060.datum151.root
  root1 := Elkies28.K28R060.datum152.root
  root2 := Elkies28.K28R060.datum153.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135661)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12168, by decide⟩ ⟨12169, by decide⟩ ⟨12170, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135661) = [(12168, 2), (12169, 2), (12170, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum151 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum152 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum153 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R060.datum151 (mem060 Elkies28.K28R060.datum151 hm0) ⟨12168, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R060.datum152 (mem060 Elkies28.K28R060.datum152 hm1) ⟨12169, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R060.datum153 (mem060 Elkies28.K28R060.datum153 hm2) ⟨12170, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135661

namespace Row135662
local instance : Fact (Nat.Prime 129793) := ⟨Elkies28.K28R060.datum158.prime⟩
noncomputable def split : SplitData 129793 where
  t0 := Elkies28.K28R060.datum158.translatedRoot
  t1 := Elkies28.K28R060.datum159.translatedRoot
  t2 := Elkies28.K28R060.datum160.translatedRoot
  exponent := Elkies28.K28R060.datum158.exponent
  root0 := Elkies28.K28R060.datum158.root
  root1 := Elkies28.K28R060.datum159.root
  root2 := Elkies28.K28R060.datum160.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135662)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12175, by decide⟩ ⟨12176, by decide⟩ ⟨12177, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135662) = [(12175, 2), (12176, 2), (12177, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum158 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum159 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum160 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R060.datum158 (mem060 Elkies28.K28R060.datum158 hm0) ⟨12175, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R060.datum159 (mem060 Elkies28.K28R060.datum159 hm1) ⟨12176, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R060.datum160 (mem060 Elkies28.K28R060.datum160 hm2) ⟨12177, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135662

namespace Row135663
local instance : Fact (Nat.Prime 130003) := ⟨Elkies28.K28R060.datum168.prime⟩
noncomputable def split : SplitData 130003 where
  t0 := Elkies28.K28R060.datum168.translatedRoot
  t1 := Elkies28.K28R060.datum169.translatedRoot
  t2 := Elkies28.K28R060.datum170.translatedRoot
  exponent := Elkies28.K28R060.datum168.exponent
  root0 := Elkies28.K28R060.datum168.root
  root1 := Elkies28.K28R060.datum169.root
  root2 := Elkies28.K28R060.datum170.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135663)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12185, by decide⟩ ⟨12186, by decide⟩ ⟨12187, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135663) = [(12185, 2), (12186, 2), (12187, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum168 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum169 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum170 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R060.datum168 (mem060 Elkies28.K28R060.datum168 hm0) ⟨12185, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R060.datum169 (mem060 Elkies28.K28R060.datum169 hm1) ⟨12186, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R060.datum170 (mem060 Elkies28.K28R060.datum170 hm2) ⟨12187, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135663

namespace Row135664
local instance : Fact (Nat.Prime 130099) := ⟨Elkies28.K28R060.datum178.prime⟩
noncomputable def split : SplitData 130099 where
  t0 := Elkies28.K28R060.datum178.translatedRoot
  t1 := Elkies28.K28R060.datum179.translatedRoot
  t2 := Elkies28.K28R060.datum180.translatedRoot
  exponent := Elkies28.K28R060.datum178.exponent
  root0 := Elkies28.K28R060.datum178.root
  root1 := Elkies28.K28R060.datum179.root
  root2 := Elkies28.K28R060.datum180.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135664)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12195, by decide⟩ ⟨12196, by decide⟩ ⟨12197, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135664) = [(12195, 2), (12196, 2), (12197, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum178 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum179 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum180 ∈ Elkies28.K28C060.rawData := by simp [Elkies28.K28C060.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R060.datum178 (mem060 Elkies28.K28R060.datum178 hm0) ⟨12195, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R060.datum179 (mem060 Elkies28.K28R060.datum179 hm1) ⟨12196, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R060.datum180 (mem060 Elkies28.K28R060.datum180 hm2) ⟨12197, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135664

namespace Row135665
local instance : Fact (Nat.Prime 130171) := ⟨Elkies28.K28R060.datum183.prime⟩
noncomputable def split : SplitData 130171 where
  t0 := Elkies28.K28R060.datum183.translatedRoot
  t1 := Elkies28.K28R060.datum184.translatedRoot
  t2 := Elkies28.K28R060.datum185.translatedRoot
  exponent := Elkies28.K28R060.datum183.exponent
  root0 := Elkies28.K28R060.datum183.root
  root1 := Elkies28.K28R060.datum184.root
  root2 := Elkies28.K28R060.datum185.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135665)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12200, by decide⟩ ⟨12201, by decide⟩ ⟨12202, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135665) = [(12200, 2), (12201, 2), (12202, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum183 ∈ Elkies28.K28C061.rawData := by simp [Elkies28.K28C061.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum184 ∈ Elkies28.K28C061.rawData := by simp [Elkies28.K28C061.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum185 ∈ Elkies28.K28C061.rawData := by simp [Elkies28.K28C061.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R060.datum183 (mem061 Elkies28.K28R060.datum183 hm0) ⟨12200, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R060.datum184 (mem061 Elkies28.K28R060.datum184 hm1) ⟨12201, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R060.datum185 (mem061 Elkies28.K28R060.datum185 hm2) ⟨12202, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135665

namespace Row135666
local instance : Fact (Nat.Prime 130379) := ⟨Elkies28.K28R060.datum199.prime⟩
noncomputable def split : SplitData 130379 where
  t0 := Elkies28.K28R060.datum199.translatedRoot
  t1 := Elkies28.K28R061.datum000.translatedRoot
  t2 := Elkies28.K28R061.datum001.translatedRoot
  exponent := Elkies28.K28R060.datum199.exponent
  root0 := Elkies28.K28R060.datum199.root
  root1 := Elkies28.K28R061.datum000.root
  root2 := Elkies28.K28R061.datum001.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135666)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12216, by decide⟩ ⟨12217, by decide⟩ ⟨12218, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135666) = [(12216, 2), (12217, 2), (12218, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum199 ∈ Elkies28.K28C061.rawData := by simp [Elkies28.K28C061.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum000 ∈ Elkies28.K28C061.rawData := by simp [Elkies28.K28C061.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum001 ∈ Elkies28.K28C061.rawData := by simp [Elkies28.K28C061.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R060.datum199 (mem061 Elkies28.K28R060.datum199 hm0) ⟨12216, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R061.datum000 (mem061 Elkies28.K28R061.datum000 hm1) ⟨12217, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R061.datum001 (mem061 Elkies28.K28R061.datum001 hm2) ⟨12218, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135666

namespace Row135667
local instance : Fact (Nat.Prime 130409) := ⟨Elkies28.K28R061.datum003.prime⟩
noncomputable def split : SplitData 130409 where
  t0 := Elkies28.K28R061.datum003.translatedRoot
  t1 := Elkies28.K28R061.datum004.translatedRoot
  t2 := Elkies28.K28R061.datum005.translatedRoot
  exponent := Elkies28.K28R061.datum003.exponent
  root0 := Elkies28.K28R061.datum003.root
  root1 := Elkies28.K28R061.datum004.root
  root2 := Elkies28.K28R061.datum005.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135667)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12220, by decide⟩ ⟨12221, by decide⟩ ⟨12222, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135667) = [(12220, 2), (12221, 2), (12222, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum003 ∈ Elkies28.K28C061.rawData := by simp [Elkies28.K28C061.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum004 ∈ Elkies28.K28C061.rawData := by simp [Elkies28.K28C061.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum005 ∈ Elkies28.K28C061.rawData := by simp [Elkies28.K28C061.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R061.datum003 (mem061 Elkies28.K28R061.datum003 hm0) ⟨12220, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R061.datum004 (mem061 Elkies28.K28R061.datum004 hm1) ⟨12221, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R061.datum005 (mem061 Elkies28.K28R061.datum005 hm2) ⟨12222, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135667

namespace Row135668
local instance : Fact (Nat.Prime 130423) := ⟨Elkies28.K28R061.datum007.prime⟩
noncomputable def split : SplitData 130423 where
  t0 := Elkies28.K28R061.datum007.translatedRoot
  t1 := Elkies28.K28R061.datum008.translatedRoot
  t2 := Elkies28.K28R061.datum009.translatedRoot
  exponent := Elkies28.K28R061.datum007.exponent
  root0 := Elkies28.K28R061.datum007.root
  root1 := Elkies28.K28R061.datum008.root
  root2 := Elkies28.K28R061.datum009.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135668)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12224, by decide⟩ ⟨12225, by decide⟩ ⟨12226, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135668) = [(12224, 2), (12225, 2), (12226, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum007 ∈ Elkies28.K28C061.rawData := by simp [Elkies28.K28C061.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum008 ∈ Elkies28.K28C061.rawData := by simp [Elkies28.K28C061.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum009 ∈ Elkies28.K28C061.rawData := by simp [Elkies28.K28C061.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R061.datum007 (mem061 Elkies28.K28R061.datum007 hm0) ⟨12224, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R061.datum008 (mem061 Elkies28.K28R061.datum008 hm1) ⟨12225, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R061.datum009 (mem061 Elkies28.K28R061.datum009 hm2) ⟨12226, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135668

namespace Row135669
local instance : Fact (Nat.Prime 130553) := ⟨Elkies28.K28R061.datum016.prime⟩
noncomputable def split : SplitData 130553 where
  t0 := Elkies28.K28R061.datum016.translatedRoot
  t1 := Elkies28.K28R061.datum017.translatedRoot
  t2 := Elkies28.K28R061.datum018.translatedRoot
  exponent := Elkies28.K28R061.datum016.exponent
  root0 := Elkies28.K28R061.datum016.root
  root1 := Elkies28.K28R061.datum017.root
  root2 := Elkies28.K28R061.datum018.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135669)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12233, by decide⟩ ⟨12234, by decide⟩ ⟨12235, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135669) = [(12233, 2), (12234, 2), (12235, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum016 ∈ Elkies28.K28C061.rawData := by simp [Elkies28.K28C061.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum017 ∈ Elkies28.K28C061.rawData := by simp [Elkies28.K28C061.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum018 ∈ Elkies28.K28C061.rawData := by simp [Elkies28.K28C061.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R061.datum016 (mem061 Elkies28.K28R061.datum016 hm0) ⟨12233, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R061.datum017 (mem061 Elkies28.K28R061.datum017 hm1) ⟨12234, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R061.datum018 (mem061 Elkies28.K28R061.datum018 hm2) ⟨12235, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135669

namespace Row135670
local instance : Fact (Nat.Prime 130693) := ⟨Elkies28.K28R061.datum029.prime⟩
noncomputable def split : SplitData 130693 where
  t0 := Elkies28.K28R061.datum029.translatedRoot
  t1 := Elkies28.K28R061.datum030.translatedRoot
  t2 := Elkies28.K28R061.datum031.translatedRoot
  exponent := Elkies28.K28R061.datum029.exponent
  root0 := Elkies28.K28R061.datum029.root
  root1 := Elkies28.K28R061.datum030.root
  root2 := Elkies28.K28R061.datum031.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135670)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12246, by decide⟩ ⟨12247, by decide⟩ ⟨12248, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135670) = [(12246, 2), (12247, 2), (12248, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum029 ∈ Elkies28.K28C061.rawData := by simp [Elkies28.K28C061.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum030 ∈ Elkies28.K28C061.rawData := by simp [Elkies28.K28C061.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum031 ∈ Elkies28.K28C061.rawData := by simp [Elkies28.K28C061.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R061.datum029 (mem061 Elkies28.K28R061.datum029 hm0) ⟨12246, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R061.datum030 (mem061 Elkies28.K28R061.datum030 hm1) ⟨12247, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R061.datum031 (mem061 Elkies28.K28R061.datum031 hm2) ⟨12248, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135670

namespace Row135671
local instance : Fact (Nat.Prime 130843) := ⟨Elkies28.K28R061.datum041.prime⟩
noncomputable def split : SplitData 130843 where
  t0 := Elkies28.K28R061.datum041.translatedRoot
  t1 := Elkies28.K28R061.datum042.translatedRoot
  t2 := Elkies28.K28R061.datum043.translatedRoot
  exponent := Elkies28.K28R061.datum041.exponent
  root0 := Elkies28.K28R061.datum041.root
  root1 := Elkies28.K28R061.datum042.root
  root2 := Elkies28.K28R061.datum043.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135671)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12258, by decide⟩ ⟨12259, by decide⟩ ⟨12260, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135671) = [(12258, 2), (12259, 2), (12260, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum041 ∈ Elkies28.K28C061.rawData := by simp [Elkies28.K28C061.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum042 ∈ Elkies28.K28C061.rawData := by simp [Elkies28.K28C061.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum043 ∈ Elkies28.K28C061.rawData := by simp [Elkies28.K28C061.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R061.datum041 (mem061 Elkies28.K28R061.datum041 hm0) ⟨12258, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R061.datum042 (mem061 Elkies28.K28R061.datum042 hm1) ⟨12259, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R061.datum043 (mem061 Elkies28.K28R061.datum043 hm2) ⟨12260, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135671

namespace Row135672
local instance : Fact (Nat.Prime 130981) := ⟨Elkies28.K28R061.datum046.prime⟩
noncomputable def split : SplitData 130981 where
  t0 := Elkies28.K28R061.datum046.translatedRoot
  t1 := Elkies28.K28R061.datum047.translatedRoot
  t2 := Elkies28.K28R061.datum048.translatedRoot
  exponent := Elkies28.K28R061.datum046.exponent
  root0 := Elkies28.K28R061.datum046.root
  root1 := Elkies28.K28R061.datum047.root
  root2 := Elkies28.K28R061.datum048.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135672)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12263, by decide⟩ ⟨12264, by decide⟩ ⟨12265, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135672) = [(12263, 2), (12264, 2), (12265, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum046 ∈ Elkies28.K28C061.rawData := by simp [Elkies28.K28C061.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum047 ∈ Elkies28.K28C061.rawData := by simp [Elkies28.K28C061.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum048 ∈ Elkies28.K28C061.rawData := by simp [Elkies28.K28C061.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R061.datum046 (mem061 Elkies28.K28R061.datum046 hm0) ⟨12263, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R061.datum047 (mem061 Elkies28.K28R061.datum047 hm1) ⟨12264, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R061.datum048 (mem061 Elkies28.K28R061.datum048 hm2) ⟨12265, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135672

namespace Row135673
local instance : Fact (Nat.Prime 131063) := ⟨Elkies28.K28R061.datum054.prime⟩
noncomputable def split : SplitData 131063 where
  t0 := Elkies28.K28R061.datum054.translatedRoot
  t1 := Elkies28.K28R061.datum055.translatedRoot
  t2 := Elkies28.K28R061.datum056.translatedRoot
  exponent := Elkies28.K28R061.datum054.exponent
  root0 := Elkies28.K28R061.datum054.root
  root1 := Elkies28.K28R061.datum055.root
  root2 := Elkies28.K28R061.datum056.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135673)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12271, by decide⟩ ⟨12272, by decide⟩ ⟨12273, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135673) = [(12271, 2), (12272, 2), (12273, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum054 ∈ Elkies28.K28C061.rawData := by simp [Elkies28.K28C061.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum055 ∈ Elkies28.K28C061.rawData := by simp [Elkies28.K28C061.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum056 ∈ Elkies28.K28C061.rawData := by simp [Elkies28.K28C061.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R061.datum054 (mem061 Elkies28.K28R061.datum054 hm0) ⟨12271, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R061.datum055 (mem061 Elkies28.K28R061.datum055 hm1) ⟨12272, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R061.datum056 (mem061 Elkies28.K28R061.datum056 hm2) ⟨12273, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135673

namespace Row135674
local instance : Fact (Nat.Prime 131249) := ⟨Elkies28.K28R061.datum066.prime⟩
noncomputable def split : SplitData 131249 where
  t0 := Elkies28.K28R061.datum066.translatedRoot
  t1 := Elkies28.K28R061.datum067.translatedRoot
  t2 := Elkies28.K28R061.datum068.translatedRoot
  exponent := Elkies28.K28R061.datum066.exponent
  root0 := Elkies28.K28R061.datum066.root
  root1 := Elkies28.K28R061.datum067.root
  root2 := Elkies28.K28R061.datum068.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135674)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12283, by decide⟩ ⟨12284, by decide⟩ ⟨12285, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135674) = [(12283, 2), (12284, 2), (12285, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum066 ∈ Elkies28.K28C061.rawData := by simp [Elkies28.K28C061.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum067 ∈ Elkies28.K28C061.rawData := by simp [Elkies28.K28C061.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum068 ∈ Elkies28.K28C061.rawData := by simp [Elkies28.K28C061.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R061.datum066 (mem061 Elkies28.K28R061.datum066 hm0) ⟨12283, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R061.datum067 (mem061 Elkies28.K28R061.datum067 hm1) ⟨12284, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R061.datum068 (mem061 Elkies28.K28R061.datum068 hm2) ⟨12285, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135674

namespace Row135675
local instance : Fact (Nat.Prime 131303) := ⟨Elkies28.K28R061.datum072.prime⟩
noncomputable def split : SplitData 131303 where
  t0 := Elkies28.K28R061.datum072.translatedRoot
  t1 := Elkies28.K28R061.datum073.translatedRoot
  t2 := Elkies28.K28R061.datum074.translatedRoot
  exponent := Elkies28.K28R061.datum072.exponent
  root0 := Elkies28.K28R061.datum072.root
  root1 := Elkies28.K28R061.datum073.root
  root2 := Elkies28.K28R061.datum074.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135675)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12289, by decide⟩ ⟨12290, by decide⟩ ⟨12291, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135675) = [(12289, 2), (12290, 2), (12291, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum072 ∈ Elkies28.K28C061.rawData := by simp [Elkies28.K28C061.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum073 ∈ Elkies28.K28C061.rawData := by simp [Elkies28.K28C061.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum074 ∈ Elkies28.K28C061.rawData := by simp [Elkies28.K28C061.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R061.datum072 (mem061 Elkies28.K28R061.datum072 hm0) ⟨12289, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R061.datum073 (mem061 Elkies28.K28R061.datum073 hm1) ⟨12290, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R061.datum074 (mem061 Elkies28.K28R061.datum074 hm2) ⟨12291, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135675

namespace Row135676
local instance : Fact (Nat.Prime 131431) := ⟨Elkies28.K28R061.datum081.prime⟩
noncomputable def split : SplitData 131431 where
  t0 := Elkies28.K28R061.datum081.translatedRoot
  t1 := Elkies28.K28R061.datum082.translatedRoot
  t2 := Elkies28.K28R061.datum083.translatedRoot
  exponent := Elkies28.K28R061.datum081.exponent
  root0 := Elkies28.K28R061.datum081.root
  root1 := Elkies28.K28R061.datum082.root
  root2 := Elkies28.K28R061.datum083.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135676)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12298, by decide⟩ ⟨12299, by decide⟩ ⟨12300, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135676) = [(12298, 2), (12299, 2), (12300, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum081 ∈ Elkies28.K28C061.rawData := by simp [Elkies28.K28C061.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum082 ∈ Elkies28.K28C061.rawData := by simp [Elkies28.K28C061.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum083 ∈ Elkies28.K28C061.rawData := by simp [Elkies28.K28C061.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R061.datum081 (mem061 Elkies28.K28R061.datum081 hm0) ⟨12298, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R061.datum082 (mem061 Elkies28.K28R061.datum082 hm1) ⟨12299, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R061.datum083 (mem061 Elkies28.K28R061.datum083 hm2) ⟨12300, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135676

namespace Row135677
local instance : Fact (Nat.Prime 131759) := ⟨Elkies28.K28R061.datum102.prime⟩
noncomputable def split : SplitData 131759 where
  t0 := Elkies28.K28R061.datum102.translatedRoot
  t1 := Elkies28.K28R061.datum103.translatedRoot
  t2 := Elkies28.K28R061.datum104.translatedRoot
  exponent := Elkies28.K28R061.datum102.exponent
  root0 := Elkies28.K28R061.datum102.root
  root1 := Elkies28.K28R061.datum103.root
  root2 := Elkies28.K28R061.datum104.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135677)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12319, by decide⟩ ⟨12320, by decide⟩ ⟨12321, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135677) = [(12319, 2), (12320, 2), (12321, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum102 ∈ Elkies28.K28C061.rawData := by simp [Elkies28.K28C061.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum103 ∈ Elkies28.K28C061.rawData := by simp [Elkies28.K28C061.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum104 ∈ Elkies28.K28C061.rawData := by simp [Elkies28.K28C061.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R061.datum102 (mem061 Elkies28.K28R061.datum102 hm0) ⟨12319, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R061.datum103 (mem061 Elkies28.K28R061.datum103 hm1) ⟨12320, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R061.datum104 (mem061 Elkies28.K28R061.datum104 hm2) ⟨12321, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135677

namespace Row135678
local instance : Fact (Nat.Prime 131771) := ⟨Elkies28.K28R061.datum105.prime⟩
noncomputable def split : SplitData 131771 where
  t0 := Elkies28.K28R061.datum105.translatedRoot
  t1 := Elkies28.K28R061.datum106.translatedRoot
  t2 := Elkies28.K28R061.datum107.translatedRoot
  exponent := Elkies28.K28R061.datum105.exponent
  root0 := Elkies28.K28R061.datum105.root
  root1 := Elkies28.K28R061.datum106.root
  root2 := Elkies28.K28R061.datum107.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135678)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12322, by decide⟩ ⟨12323, by decide⟩ ⟨12324, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135678) = [(12322, 2), (12323, 2), (12324, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum105 ∈ Elkies28.K28C061.rawData := by simp [Elkies28.K28C061.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum106 ∈ Elkies28.K28C061.rawData := by simp [Elkies28.K28C061.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum107 ∈ Elkies28.K28C061.rawData := by simp [Elkies28.K28C061.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R061.datum105 (mem061 Elkies28.K28R061.datum105 hm0) ⟨12322, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R061.datum106 (mem061 Elkies28.K28R061.datum106 hm1) ⟨12323, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R061.datum107 (mem061 Elkies28.K28R061.datum107 hm2) ⟨12324, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135678

namespace Row135679
local instance : Fact (Nat.Prime 131837) := ⟨Elkies28.K28R061.datum112.prime⟩
noncomputable def split : SplitData 131837 where
  t0 := Elkies28.K28R061.datum112.translatedRoot
  t1 := Elkies28.K28R061.datum113.translatedRoot
  t2 := Elkies28.K28R061.datum114.translatedRoot
  exponent := Elkies28.K28R061.datum112.exponent
  root0 := Elkies28.K28R061.datum112.root
  root1 := Elkies28.K28R061.datum113.root
  root2 := Elkies28.K28R061.datum114.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135679)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12329, by decide⟩ ⟨12330, by decide⟩ ⟨12331, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135679) = [(12329, 2), (12330, 2), (12331, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum112 ∈ Elkies28.K28C061.rawData := by simp [Elkies28.K28C061.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum113 ∈ Elkies28.K28C061.rawData := by simp [Elkies28.K28C061.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum114 ∈ Elkies28.K28C061.rawData := by simp [Elkies28.K28C061.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R061.datum112 (mem061 Elkies28.K28R061.datum112 hm0) ⟨12329, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R061.datum113 (mem061 Elkies28.K28R061.datum113 hm1) ⟨12330, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R061.datum114 (mem061 Elkies28.K28R061.datum114 hm2) ⟨12331, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135679

namespace Row135680
local instance : Fact (Nat.Prime 131899) := ⟨Elkies28.K28R061.datum119.prime⟩
noncomputable def split : SplitData 131899 where
  t0 := Elkies28.K28R061.datum119.translatedRoot
  t1 := Elkies28.K28R061.datum120.translatedRoot
  t2 := Elkies28.K28R061.datum121.translatedRoot
  exponent := Elkies28.K28R061.datum119.exponent
  root0 := Elkies28.K28R061.datum119.root
  root1 := Elkies28.K28R061.datum120.root
  root2 := Elkies28.K28R061.datum121.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135680)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12336, by decide⟩ ⟨12337, by decide⟩ ⟨12338, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135680) = [(12336, 2), (12337, 2), (12338, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum119 ∈ Elkies28.K28C061.rawData := by simp [Elkies28.K28C061.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum120 ∈ Elkies28.K28C061.rawData := by simp [Elkies28.K28C061.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum121 ∈ Elkies28.K28C061.rawData := by simp [Elkies28.K28C061.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R061.datum119 (mem061 Elkies28.K28R061.datum119 hm0) ⟨12336, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R061.datum120 (mem061 Elkies28.K28R061.datum120 hm1) ⟨12337, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R061.datum121 (mem061 Elkies28.K28R061.datum121 hm2) ⟨12338, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135680

namespace Row135681
local instance : Fact (Nat.Prime 131933) := ⟨Elkies28.K28R061.datum123.prime⟩
noncomputable def split : SplitData 131933 where
  t0 := Elkies28.K28R061.datum123.translatedRoot
  t1 := Elkies28.K28R061.datum124.translatedRoot
  t2 := Elkies28.K28R061.datum125.translatedRoot
  exponent := Elkies28.K28R061.datum123.exponent
  root0 := Elkies28.K28R061.datum123.root
  root1 := Elkies28.K28R061.datum124.root
  root2 := Elkies28.K28R061.datum125.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135681)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12340, by decide⟩ ⟨12341, by decide⟩ ⟨12342, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135681) = [(12340, 2), (12341, 2), (12342, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum123 ∈ Elkies28.K28C061.rawData := by simp [Elkies28.K28C061.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum124 ∈ Elkies28.K28C061.rawData := by simp [Elkies28.K28C061.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum125 ∈ Elkies28.K28C061.rawData := by simp [Elkies28.K28C061.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R061.datum123 (mem061 Elkies28.K28R061.datum123 hm0) ⟨12340, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R061.datum124 (mem061 Elkies28.K28R061.datum124 hm1) ⟨12341, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R061.datum125 (mem061 Elkies28.K28R061.datum125 hm2) ⟨12342, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135681

namespace Row135682
local instance : Fact (Nat.Prime 131939) := ⟨Elkies28.K28R061.datum126.prime⟩
noncomputable def split : SplitData 131939 where
  t0 := Elkies28.K28R061.datum126.translatedRoot
  t1 := Elkies28.K28R061.datum127.translatedRoot
  t2 := Elkies28.K28R061.datum128.translatedRoot
  exponent := Elkies28.K28R061.datum126.exponent
  root0 := Elkies28.K28R061.datum126.root
  root1 := Elkies28.K28R061.datum127.root
  root2 := Elkies28.K28R061.datum128.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135682)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12343, by decide⟩ ⟨12344, by decide⟩ ⟨12345, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135682) = [(12343, 2), (12344, 2), (12345, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum126 ∈ Elkies28.K28C061.rawData := by simp [Elkies28.K28C061.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum127 ∈ Elkies28.K28C061.rawData := by simp [Elkies28.K28C061.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum128 ∈ Elkies28.K28C061.rawData := by simp [Elkies28.K28C061.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R061.datum126 (mem061 Elkies28.K28R061.datum126 hm0) ⟨12343, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R061.datum127 (mem061 Elkies28.K28R061.datum127 hm1) ⟨12344, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R061.datum128 (mem061 Elkies28.K28R061.datum128 hm2) ⟨12345, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135682

namespace Row135683
local instance : Fact (Nat.Prime 131941) := ⟨Elkies28.K28R061.datum129.prime⟩
noncomputable def split : SplitData 131941 where
  t0 := Elkies28.K28R061.datum129.translatedRoot
  t1 := Elkies28.K28R061.datum130.translatedRoot
  t2 := Elkies28.K28R061.datum131.translatedRoot
  exponent := Elkies28.K28R061.datum129.exponent
  root0 := Elkies28.K28R061.datum129.root
  root1 := Elkies28.K28R061.datum130.root
  root2 := Elkies28.K28R061.datum131.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135683)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12346, by decide⟩ ⟨12347, by decide⟩ ⟨12348, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135683) = [(12346, 2), (12347, 2), (12348, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum129 ∈ Elkies28.K28C061.rawData := by simp [Elkies28.K28C061.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum130 ∈ Elkies28.K28C061.rawData := by simp [Elkies28.K28C061.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum131 ∈ Elkies28.K28C061.rawData := by simp [Elkies28.K28C061.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R061.datum129 (mem061 Elkies28.K28R061.datum129 hm0) ⟨12346, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R061.datum130 (mem061 Elkies28.K28R061.datum130 hm1) ⟨12347, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R061.datum131 (mem061 Elkies28.K28R061.datum131 hm2) ⟨12348, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135683

namespace Row135684
local instance : Fact (Nat.Prime 132071) := ⟨Elkies28.K28R061.datum137.prime⟩
noncomputable def split : SplitData 132071 where
  t0 := Elkies28.K28R061.datum137.translatedRoot
  t1 := Elkies28.K28R061.datum138.translatedRoot
  t2 := Elkies28.K28R061.datum139.translatedRoot
  exponent := Elkies28.K28R061.datum137.exponent
  root0 := Elkies28.K28R061.datum137.root
  root1 := Elkies28.K28R061.datum138.root
  root2 := Elkies28.K28R061.datum139.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135684)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12354, by decide⟩ ⟨12355, by decide⟩ ⟨12356, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135684) = [(12354, 2), (12355, 2), (12356, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum137 ∈ Elkies28.K28C061.rawData := by simp [Elkies28.K28C061.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum138 ∈ Elkies28.K28C061.rawData := by simp [Elkies28.K28C061.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum139 ∈ Elkies28.K28C061.rawData := by simp [Elkies28.K28C061.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R061.datum137 (mem061 Elkies28.K28R061.datum137 hm0) ⟨12354, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R061.datum138 (mem061 Elkies28.K28R061.datum138 hm1) ⟨12355, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R061.datum139 (mem061 Elkies28.K28R061.datum139 hm2) ⟨12356, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135684

namespace Row135685
local instance : Fact (Nat.Prime 132263) := ⟨Elkies28.K28R061.datum151.prime⟩
noncomputable def split : SplitData 132263 where
  t0 := Elkies28.K28R061.datum151.translatedRoot
  t1 := Elkies28.K28R061.datum152.translatedRoot
  t2 := Elkies28.K28R061.datum153.translatedRoot
  exponent := Elkies28.K28R061.datum151.exponent
  root0 := Elkies28.K28R061.datum151.root
  root1 := Elkies28.K28R061.datum152.root
  root2 := Elkies28.K28R061.datum153.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135685)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12368, by decide⟩ ⟨12369, by decide⟩ ⟨12370, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135685) = [(12368, 2), (12369, 2), (12370, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum151 ∈ Elkies28.K28C061.rawData := by simp [Elkies28.K28C061.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum152 ∈ Elkies28.K28C061.rawData := by simp [Elkies28.K28C061.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum153 ∈ Elkies28.K28C061.rawData := by simp [Elkies28.K28C061.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R061.datum151 (mem061 Elkies28.K28R061.datum151 hm0) ⟨12368, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R061.datum152 (mem061 Elkies28.K28R061.datum152 hm1) ⟨12369, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R061.datum153 (mem061 Elkies28.K28R061.datum153 hm2) ⟨12370, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135685

namespace Row135686
local instance : Fact (Nat.Prime 132329) := ⟨Elkies28.K28R061.datum155.prime⟩
noncomputable def split : SplitData 132329 where
  t0 := Elkies28.K28R061.datum155.translatedRoot
  t1 := Elkies28.K28R061.datum156.translatedRoot
  t2 := Elkies28.K28R061.datum157.translatedRoot
  exponent := Elkies28.K28R061.datum155.exponent
  root0 := Elkies28.K28R061.datum155.root
  root1 := Elkies28.K28R061.datum156.root
  root2 := Elkies28.K28R061.datum157.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135686)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12372, by decide⟩ ⟨12373, by decide⟩ ⟨12374, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135686) = [(12372, 2), (12373, 2), (12374, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum155 ∈ Elkies28.K28C061.rawData := by simp [Elkies28.K28C061.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum156 ∈ Elkies28.K28C061.rawData := by simp [Elkies28.K28C061.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum157 ∈ Elkies28.K28C061.rawData := by simp [Elkies28.K28C061.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R061.datum155 (mem061 Elkies28.K28R061.datum155 hm0) ⟨12372, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R061.datum156 (mem061 Elkies28.K28R061.datum156 hm1) ⟨12373, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R061.datum157 (mem061 Elkies28.K28R061.datum157 hm2) ⟨12374, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135686

namespace Row135687
local instance : Fact (Nat.Prime 132499) := ⟨Elkies28.K28R061.datum166.prime⟩
noncomputable def split : SplitData 132499 where
  t0 := Elkies28.K28R061.datum166.translatedRoot
  t1 := Elkies28.K28R061.datum167.translatedRoot
  t2 := Elkies28.K28R061.datum168.translatedRoot
  exponent := Elkies28.K28R061.datum166.exponent
  root0 := Elkies28.K28R061.datum166.root
  root1 := Elkies28.K28R061.datum167.root
  root2 := Elkies28.K28R061.datum168.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135687)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12383, by decide⟩ ⟨12384, by decide⟩ ⟨12385, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135687) = [(12383, 2), (12384, 2), (12385, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum166 ∈ Elkies28.K28C061.rawData := by simp [Elkies28.K28C061.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum167 ∈ Elkies28.K28C061.rawData := by simp [Elkies28.K28C061.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum168 ∈ Elkies28.K28C061.rawData := by simp [Elkies28.K28C061.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R061.datum166 (mem061 Elkies28.K28R061.datum166 hm0) ⟨12383, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R061.datum167 (mem061 Elkies28.K28R061.datum167 hm1) ⟨12384, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R061.datum168 (mem061 Elkies28.K28R061.datum168 hm2) ⟨12385, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135687

namespace Row135688
local instance : Fact (Nat.Prime 132511) := ⟨Elkies28.K28R061.datum169.prime⟩
noncomputable def split : SplitData 132511 where
  t0 := Elkies28.K28R061.datum169.translatedRoot
  t1 := Elkies28.K28R061.datum170.translatedRoot
  t2 := Elkies28.K28R061.datum171.translatedRoot
  exponent := Elkies28.K28R061.datum169.exponent
  root0 := Elkies28.K28R061.datum169.root
  root1 := Elkies28.K28R061.datum170.root
  root2 := Elkies28.K28R061.datum171.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135688)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12386, by decide⟩ ⟨12387, by decide⟩ ⟨12388, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135688) = [(12386, 2), (12387, 2), (12388, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum169 ∈ Elkies28.K28C061.rawData := by simp [Elkies28.K28C061.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum170 ∈ Elkies28.K28C061.rawData := by simp [Elkies28.K28C061.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum171 ∈ Elkies28.K28C061.rawData := by simp [Elkies28.K28C061.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R061.datum169 (mem061 Elkies28.K28R061.datum169 hm0) ⟨12386, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R061.datum170 (mem061 Elkies28.K28R061.datum170 hm1) ⟨12387, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R061.datum171 (mem061 Elkies28.K28R061.datum171 hm2) ⟨12388, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135688

namespace Row135689
local instance : Fact (Nat.Prime 132529) := ⟨Elkies28.K28R061.datum173.prime⟩
noncomputable def split : SplitData 132529 where
  t0 := Elkies28.K28R061.datum173.translatedRoot
  t1 := Elkies28.K28R061.datum174.translatedRoot
  t2 := Elkies28.K28R061.datum175.translatedRoot
  exponent := Elkies28.K28R061.datum173.exponent
  root0 := Elkies28.K28R061.datum173.root
  root1 := Elkies28.K28R061.datum174.root
  root2 := Elkies28.K28R061.datum175.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135689)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12390, by decide⟩ ⟨12391, by decide⟩ ⟨12392, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135689) = [(12390, 2), (12391, 2), (12392, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum173 ∈ Elkies28.K28C061.rawData := by simp [Elkies28.K28C061.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum174 ∈ Elkies28.K28C061.rawData := by simp [Elkies28.K28C061.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum175 ∈ Elkies28.K28C061.rawData := by simp [Elkies28.K28C061.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R061.datum173 (mem061 Elkies28.K28R061.datum173 hm0) ⟨12390, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R061.datum174 (mem061 Elkies28.K28R061.datum174 hm1) ⟨12391, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R061.datum175 (mem061 Elkies28.K28R061.datum175 hm2) ⟨12392, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135689

namespace Row135690
local instance : Fact (Nat.Prime 132707) := ⟨Elkies28.K28R061.datum185.prime⟩
noncomputable def split : SplitData 132707 where
  t0 := Elkies28.K28R061.datum185.translatedRoot
  t1 := Elkies28.K28R061.datum186.translatedRoot
  t2 := Elkies28.K28R061.datum187.translatedRoot
  exponent := Elkies28.K28R061.datum185.exponent
  root0 := Elkies28.K28R061.datum185.root
  root1 := Elkies28.K28R061.datum186.root
  root2 := Elkies28.K28R061.datum187.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135690)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12402, by decide⟩ ⟨12403, by decide⟩ ⟨12404, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135690) = [(12402, 2), (12403, 2), (12404, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum185 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum186 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum187 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R061.datum185 (mem062 Elkies28.K28R061.datum185 hm0) ⟨12402, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R061.datum186 (mem062 Elkies28.K28R061.datum186 hm1) ⟨12403, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R061.datum187 (mem062 Elkies28.K28R061.datum187 hm2) ⟨12404, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135690

namespace Row135691
local instance : Fact (Nat.Prime 132761) := ⟨Elkies28.K28R061.datum193.prime⟩
noncomputable def split : SplitData 132761 where
  t0 := Elkies28.K28R061.datum193.translatedRoot
  t1 := Elkies28.K28R061.datum194.translatedRoot
  t2 := Elkies28.K28R061.datum195.translatedRoot
  exponent := Elkies28.K28R061.datum193.exponent
  root0 := Elkies28.K28R061.datum193.root
  root1 := Elkies28.K28R061.datum194.root
  root2 := Elkies28.K28R061.datum195.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135691)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12410, by decide⟩ ⟨12411, by decide⟩ ⟨12412, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135691) = [(12410, 2), (12411, 2), (12412, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum193 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum194 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum195 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R061.datum193 (mem062 Elkies28.K28R061.datum193 hm0) ⟨12410, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R061.datum194 (mem062 Elkies28.K28R061.datum194 hm1) ⟨12411, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R061.datum195 (mem062 Elkies28.K28R061.datum195 hm2) ⟨12412, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135691

namespace Row135692
local instance : Fact (Nat.Prime 132887) := ⟨Elkies28.K28R062.datum001.prime⟩
noncomputable def split : SplitData 132887 where
  t0 := Elkies28.K28R062.datum001.translatedRoot
  t1 := Elkies28.K28R062.datum002.translatedRoot
  t2 := Elkies28.K28R062.datum003.translatedRoot
  exponent := Elkies28.K28R062.datum001.exponent
  root0 := Elkies28.K28R062.datum001.root
  root1 := Elkies28.K28R062.datum002.root
  root2 := Elkies28.K28R062.datum003.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135692)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12418, by decide⟩ ⟨12419, by decide⟩ ⟨12420, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135692) = [(12418, 2), (12419, 2), (12420, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum001 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum002 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum003 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R062.datum001 (mem062 Elkies28.K28R062.datum001 hm0) ⟨12418, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R062.datum002 (mem062 Elkies28.K28R062.datum002 hm1) ⟨12419, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R062.datum003 (mem062 Elkies28.K28R062.datum003 hm2) ⟨12420, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135692

namespace Row135693
local instance : Fact (Nat.Prime 132947) := ⟨Elkies28.K28R062.datum005.prime⟩
noncomputable def split : SplitData 132947 where
  t0 := Elkies28.K28R062.datum005.translatedRoot
  t1 := Elkies28.K28R062.datum006.translatedRoot
  t2 := Elkies28.K28R062.datum007.translatedRoot
  exponent := Elkies28.K28R062.datum005.exponent
  root0 := Elkies28.K28R062.datum005.root
  root1 := Elkies28.K28R062.datum006.root
  root2 := Elkies28.K28R062.datum007.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135693)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12422, by decide⟩ ⟨12423, by decide⟩ ⟨12424, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135693) = [(12422, 2), (12423, 2), (12424, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum005 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum006 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum007 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R062.datum005 (mem062 Elkies28.K28R062.datum005 hm0) ⟨12422, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R062.datum006 (mem062 Elkies28.K28R062.datum006 hm1) ⟨12423, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R062.datum007 (mem062 Elkies28.K28R062.datum007 hm2) ⟨12424, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135693

namespace Row135694
local instance : Fact (Nat.Prime 132971) := ⟨Elkies28.K28R062.datum011.prime⟩
noncomputable def split : SplitData 132971 where
  t0 := Elkies28.K28R062.datum011.translatedRoot
  t1 := Elkies28.K28R062.datum012.translatedRoot
  t2 := Elkies28.K28R062.datum013.translatedRoot
  exponent := Elkies28.K28R062.datum011.exponent
  root0 := Elkies28.K28R062.datum011.root
  root1 := Elkies28.K28R062.datum012.root
  root2 := Elkies28.K28R062.datum013.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135694)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12428, by decide⟩ ⟨12429, by decide⟩ ⟨12430, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135694) = [(12428, 2), (12429, 2), (12430, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum011 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum012 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum013 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R062.datum011 (mem062 Elkies28.K28R062.datum011 hm0) ⟨12428, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R062.datum012 (mem062 Elkies28.K28R062.datum012 hm1) ⟨12429, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R062.datum013 (mem062 Elkies28.K28R062.datum013 hm2) ⟨12430, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135694

namespace Row135695
local instance : Fact (Nat.Prime 133033) := ⟨Elkies28.K28R062.datum014.prime⟩
noncomputable def split : SplitData 133033 where
  t0 := Elkies28.K28R062.datum014.translatedRoot
  t1 := Elkies28.K28R062.datum015.translatedRoot
  t2 := Elkies28.K28R062.datum016.translatedRoot
  exponent := Elkies28.K28R062.datum014.exponent
  root0 := Elkies28.K28R062.datum014.root
  root1 := Elkies28.K28R062.datum015.root
  root2 := Elkies28.K28R062.datum016.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135695)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12431, by decide⟩ ⟨12432, by decide⟩ ⟨12433, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135695) = [(12431, 2), (12432, 2), (12433, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum014 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum015 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum016 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R062.datum014 (mem062 Elkies28.K28R062.datum014 hm0) ⟨12431, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R062.datum015 (mem062 Elkies28.K28R062.datum015 hm1) ⟨12432, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R062.datum016 (mem062 Elkies28.K28R062.datum016 hm2) ⟨12433, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135695

namespace Row135696
local instance : Fact (Nat.Prime 133493) := ⟨Elkies28.K28R062.datum042.prime⟩
noncomputable def split : SplitData 133493 where
  t0 := Elkies28.K28R062.datum042.translatedRoot
  t1 := Elkies28.K28R062.datum043.translatedRoot
  t2 := Elkies28.K28R062.datum044.translatedRoot
  exponent := Elkies28.K28R062.datum042.exponent
  root0 := Elkies28.K28R062.datum042.root
  root1 := Elkies28.K28R062.datum043.root
  root2 := Elkies28.K28R062.datum044.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135696)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12459, by decide⟩ ⟨12460, by decide⟩ ⟨12461, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135696) = [(12459, 2), (12460, 2), (12461, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum042 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum043 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum044 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R062.datum042 (mem062 Elkies28.K28R062.datum042 hm0) ⟨12459, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R062.datum043 (mem062 Elkies28.K28R062.datum043 hm1) ⟨12460, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R062.datum044 (mem062 Elkies28.K28R062.datum044 hm2) ⟨12461, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135696

namespace Row135697
local instance : Fact (Nat.Prime 133541) := ⟨Elkies28.K28R062.datum046.prime⟩
noncomputable def split : SplitData 133541 where
  t0 := Elkies28.K28R062.datum046.translatedRoot
  t1 := Elkies28.K28R062.datum047.translatedRoot
  t2 := Elkies28.K28R062.datum048.translatedRoot
  exponent := Elkies28.K28R062.datum046.exponent
  root0 := Elkies28.K28R062.datum046.root
  root1 := Elkies28.K28R062.datum047.root
  root2 := Elkies28.K28R062.datum048.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135697)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12463, by decide⟩ ⟨12464, by decide⟩ ⟨12465, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135697) = [(12463, 2), (12464, 2), (12465, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum046 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum047 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum048 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R062.datum046 (mem062 Elkies28.K28R062.datum046 hm0) ⟨12463, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R062.datum047 (mem062 Elkies28.K28R062.datum047 hm1) ⟨12464, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R062.datum048 (mem062 Elkies28.K28R062.datum048 hm2) ⟨12465, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135697

namespace Row135698
local instance : Fact (Nat.Prime 133669) := ⟨Elkies28.K28R062.datum055.prime⟩
noncomputable def split : SplitData 133669 where
  t0 := Elkies28.K28R062.datum055.translatedRoot
  t1 := Elkies28.K28R062.datum056.translatedRoot
  t2 := Elkies28.K28R062.datum057.translatedRoot
  exponent := Elkies28.K28R062.datum055.exponent
  root0 := Elkies28.K28R062.datum055.root
  root1 := Elkies28.K28R062.datum056.root
  root2 := Elkies28.K28R062.datum057.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135698)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12472, by decide⟩ ⟨12473, by decide⟩ ⟨12474, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135698) = [(12472, 2), (12473, 2), (12474, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum055 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum056 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum057 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R062.datum055 (mem062 Elkies28.K28R062.datum055 hm0) ⟨12472, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R062.datum056 (mem062 Elkies28.K28R062.datum056 hm1) ⟨12473, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R062.datum057 (mem062 Elkies28.K28R062.datum057 hm2) ⟨12474, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135698

namespace Row135699
local instance : Fact (Nat.Prime 133733) := ⟨Elkies28.K28R062.datum059.prime⟩
noncomputable def split : SplitData 133733 where
  t0 := Elkies28.K28R062.datum059.translatedRoot
  t1 := Elkies28.K28R062.datum060.translatedRoot
  t2 := Elkies28.K28R062.datum061.translatedRoot
  exponent := Elkies28.K28R062.datum059.exponent
  root0 := Elkies28.K28R062.datum059.root
  root1 := Elkies28.K28R062.datum060.root
  root2 := Elkies28.K28R062.datum061.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135699)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12476, by decide⟩ ⟨12477, by decide⟩ ⟨12478, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135699) = [(12476, 2), (12477, 2), (12478, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum059 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum060 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum061 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R062.datum059 (mem062 Elkies28.K28R062.datum059 hm0) ⟨12476, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R062.datum060 (mem062 Elkies28.K28R062.datum060 hm1) ⟨12477, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R062.datum061 (mem062 Elkies28.K28R062.datum061 hm2) ⟨12478, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135699

namespace Row135700
local instance : Fact (Nat.Prime 133801) := ⟨Elkies28.K28R062.datum063.prime⟩
noncomputable def split : SplitData 133801 where
  t0 := Elkies28.K28R062.datum063.translatedRoot
  t1 := Elkies28.K28R062.datum064.translatedRoot
  t2 := Elkies28.K28R062.datum065.translatedRoot
  exponent := Elkies28.K28R062.datum063.exponent
  root0 := Elkies28.K28R062.datum063.root
  root1 := Elkies28.K28R062.datum064.root
  root2 := Elkies28.K28R062.datum065.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135700)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12480, by decide⟩ ⟨12481, by decide⟩ ⟨12482, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135700) = [(12480, 2), (12481, 2), (12482, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum063 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum064 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum065 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R062.datum063 (mem062 Elkies28.K28R062.datum063 hm0) ⟨12480, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R062.datum064 (mem062 Elkies28.K28R062.datum064 hm1) ⟨12481, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R062.datum065 (mem062 Elkies28.K28R062.datum065 hm2) ⟨12482, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135700

namespace Row135701
local instance : Fact (Nat.Prime 133843) := ⟨Elkies28.K28R062.datum069.prime⟩
noncomputable def split : SplitData 133843 where
  t0 := Elkies28.K28R062.datum069.translatedRoot
  t1 := Elkies28.K28R062.datum070.translatedRoot
  t2 := Elkies28.K28R062.datum071.translatedRoot
  exponent := Elkies28.K28R062.datum069.exponent
  root0 := Elkies28.K28R062.datum069.root
  root1 := Elkies28.K28R062.datum070.root
  root2 := Elkies28.K28R062.datum071.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135701)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12486, by decide⟩ ⟨12487, by decide⟩ ⟨12488, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135701) = [(12486, 2), (12487, 2), (12488, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum069 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum070 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum071 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R062.datum069 (mem062 Elkies28.K28R062.datum069 hm0) ⟨12486, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R062.datum070 (mem062 Elkies28.K28R062.datum070 hm1) ⟨12487, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R062.datum071 (mem062 Elkies28.K28R062.datum071 hm2) ⟨12488, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135701

namespace Row135702
local instance : Fact (Nat.Prime 133853) := ⟨Elkies28.K28R062.datum072.prime⟩
noncomputable def split : SplitData 133853 where
  t0 := Elkies28.K28R062.datum072.translatedRoot
  t1 := Elkies28.K28R062.datum073.translatedRoot
  t2 := Elkies28.K28R062.datum074.translatedRoot
  exponent := Elkies28.K28R062.datum072.exponent
  root0 := Elkies28.K28R062.datum072.root
  root1 := Elkies28.K28R062.datum073.root
  root2 := Elkies28.K28R062.datum074.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135702)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12489, by decide⟩ ⟨12490, by decide⟩ ⟨12491, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135702) = [(12489, 2), (12490, 2), (12491, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum072 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum073 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum074 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R062.datum072 (mem062 Elkies28.K28R062.datum072 hm0) ⟨12489, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R062.datum073 (mem062 Elkies28.K28R062.datum073 hm1) ⟨12490, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R062.datum074 (mem062 Elkies28.K28R062.datum074 hm2) ⟨12491, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135702

namespace Row135703
local instance : Fact (Nat.Prime 133981) := ⟨Elkies28.K28R062.datum080.prime⟩
noncomputable def split : SplitData 133981 where
  t0 := Elkies28.K28R062.datum080.translatedRoot
  t1 := Elkies28.K28R062.datum081.translatedRoot
  t2 := Elkies28.K28R062.datum082.translatedRoot
  exponent := Elkies28.K28R062.datum080.exponent
  root0 := Elkies28.K28R062.datum080.root
  root1 := Elkies28.K28R062.datum081.root
  root2 := Elkies28.K28R062.datum082.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135703)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12497, by decide⟩ ⟨12498, by decide⟩ ⟨12499, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135703) = [(12497, 2), (12498, 2), (12499, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum080 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum081 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum082 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R062.datum080 (mem062 Elkies28.K28R062.datum080 hm0) ⟨12497, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R062.datum081 (mem062 Elkies28.K28R062.datum081 hm1) ⟨12498, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R062.datum082 (mem062 Elkies28.K28R062.datum082 hm2) ⟨12499, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135703

namespace Row135704
local instance : Fact (Nat.Prime 134053) := ⟨Elkies28.K28R062.datum086.prime⟩
noncomputable def split : SplitData 134053 where
  t0 := Elkies28.K28R062.datum086.translatedRoot
  t1 := Elkies28.K28R062.datum087.translatedRoot
  t2 := Elkies28.K28R062.datum088.translatedRoot
  exponent := Elkies28.K28R062.datum086.exponent
  root0 := Elkies28.K28R062.datum086.root
  root1 := Elkies28.K28R062.datum087.root
  root2 := Elkies28.K28R062.datum088.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135704)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12503, by decide⟩ ⟨12504, by decide⟩ ⟨12505, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135704) = [(12503, 2), (12504, 2), (12505, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum086 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum087 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum088 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R062.datum086 (mem062 Elkies28.K28R062.datum086 hm0) ⟨12503, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R062.datum087 (mem062 Elkies28.K28R062.datum087 hm1) ⟨12504, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R062.datum088 (mem062 Elkies28.K28R062.datum088 hm2) ⟨12505, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135704

namespace Row135705
local instance : Fact (Nat.Prime 134059) := ⟨Elkies28.K28R062.datum089.prime⟩
noncomputable def split : SplitData 134059 where
  t0 := Elkies28.K28R062.datum089.translatedRoot
  t1 := Elkies28.K28R062.datum090.translatedRoot
  t2 := Elkies28.K28R062.datum091.translatedRoot
  exponent := Elkies28.K28R062.datum089.exponent
  root0 := Elkies28.K28R062.datum089.root
  root1 := Elkies28.K28R062.datum090.root
  root2 := Elkies28.K28R062.datum091.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135705)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12506, by decide⟩ ⟨12507, by decide⟩ ⟨12508, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135705) = [(12506, 2), (12507, 2), (12508, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum089 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum090 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum091 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R062.datum089 (mem062 Elkies28.K28R062.datum089 hm0) ⟨12506, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R062.datum090 (mem062 Elkies28.K28R062.datum090 hm1) ⟨12507, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R062.datum091 (mem062 Elkies28.K28R062.datum091 hm2) ⟨12508, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135705

namespace Row135706
local instance : Fact (Nat.Prime 134243) := ⟨Elkies28.K28R062.datum102.prime⟩
noncomputable def split : SplitData 134243 where
  t0 := Elkies28.K28R062.datum102.translatedRoot
  t1 := Elkies28.K28R062.datum103.translatedRoot
  t2 := Elkies28.K28R062.datum104.translatedRoot
  exponent := Elkies28.K28R062.datum102.exponent
  root0 := Elkies28.K28R062.datum102.root
  root1 := Elkies28.K28R062.datum103.root
  root2 := Elkies28.K28R062.datum104.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135706)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12519, by decide⟩ ⟨12520, by decide⟩ ⟨12521, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135706) = [(12519, 2), (12520, 2), (12521, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum102 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum103 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum104 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R062.datum102 (mem062 Elkies28.K28R062.datum102 hm0) ⟨12519, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R062.datum103 (mem062 Elkies28.K28R062.datum103 hm1) ⟨12520, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R062.datum104 (mem062 Elkies28.K28R062.datum104 hm2) ⟨12521, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135706

namespace Row135707
local instance : Fact (Nat.Prime 134263) := ⟨Elkies28.K28R062.datum106.prime⟩
noncomputable def split : SplitData 134263 where
  t0 := Elkies28.K28R062.datum106.translatedRoot
  t1 := Elkies28.K28R062.datum107.translatedRoot
  t2 := Elkies28.K28R062.datum108.translatedRoot
  exponent := Elkies28.K28R062.datum106.exponent
  root0 := Elkies28.K28R062.datum106.root
  root1 := Elkies28.K28R062.datum107.root
  root2 := Elkies28.K28R062.datum108.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135707)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12523, by decide⟩ ⟨12524, by decide⟩ ⟨12525, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135707) = [(12523, 2), (12524, 2), (12525, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum106 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum107 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum108 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R062.datum106 (mem062 Elkies28.K28R062.datum106 hm0) ⟨12523, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R062.datum107 (mem062 Elkies28.K28R062.datum107 hm1) ⟨12524, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R062.datum108 (mem062 Elkies28.K28R062.datum108 hm2) ⟨12525, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135707

namespace Row135708
local instance : Fact (Nat.Prime 134359) := ⟨Elkies28.K28R062.datum116.prime⟩
noncomputable def split : SplitData 134359 where
  t0 := Elkies28.K28R062.datum116.translatedRoot
  t1 := Elkies28.K28R062.datum117.translatedRoot
  t2 := Elkies28.K28R062.datum118.translatedRoot
  exponent := Elkies28.K28R062.datum116.exponent
  root0 := Elkies28.K28R062.datum116.root
  root1 := Elkies28.K28R062.datum117.root
  root2 := Elkies28.K28R062.datum118.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135708)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12533, by decide⟩ ⟨12534, by decide⟩ ⟨12535, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135708) = [(12533, 2), (12534, 2), (12535, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum116 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum117 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum118 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R062.datum116 (mem062 Elkies28.K28R062.datum116 hm0) ⟨12533, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R062.datum117 (mem062 Elkies28.K28R062.datum117 hm1) ⟨12534, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R062.datum118 (mem062 Elkies28.K28R062.datum118 hm2) ⟨12535, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135708

namespace Row135709
local instance : Fact (Nat.Prime 134399) := ⟨Elkies28.K28R062.datum121.prime⟩
noncomputable def split : SplitData 134399 where
  t0 := Elkies28.K28R062.datum121.translatedRoot
  t1 := Elkies28.K28R062.datum122.translatedRoot
  t2 := Elkies28.K28R062.datum123.translatedRoot
  exponent := Elkies28.K28R062.datum121.exponent
  root0 := Elkies28.K28R062.datum121.root
  root1 := Elkies28.K28R062.datum122.root
  root2 := Elkies28.K28R062.datum123.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135709)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12538, by decide⟩ ⟨12539, by decide⟩ ⟨12540, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135709) = [(12538, 2), (12539, 2), (12540, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum121 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum122 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum123 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R062.datum121 (mem062 Elkies28.K28R062.datum121 hm0) ⟨12538, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R062.datum122 (mem062 Elkies28.K28R062.datum122 hm1) ⟨12539, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R062.datum123 (mem062 Elkies28.K28R062.datum123 hm2) ⟨12540, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135709

namespace Row135710
local instance : Fact (Nat.Prime 134417) := ⟨Elkies28.K28R062.datum125.prime⟩
noncomputable def split : SplitData 134417 where
  t0 := Elkies28.K28R062.datum125.translatedRoot
  t1 := Elkies28.K28R062.datum126.translatedRoot
  t2 := Elkies28.K28R062.datum127.translatedRoot
  exponent := Elkies28.K28R062.datum125.exponent
  root0 := Elkies28.K28R062.datum125.root
  root1 := Elkies28.K28R062.datum126.root
  root2 := Elkies28.K28R062.datum127.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135710)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12542, by decide⟩ ⟨12543, by decide⟩ ⟨12544, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135710) = [(12542, 2), (12543, 2), (12544, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum125 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum126 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum127 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R062.datum125 (mem062 Elkies28.K28R062.datum125 hm0) ⟨12542, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R062.datum126 (mem062 Elkies28.K28R062.datum126 hm1) ⟨12543, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R062.datum127 (mem062 Elkies28.K28R062.datum127 hm2) ⟨12544, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135710

namespace Row135711
local instance : Fact (Nat.Prime 134503) := ⟨Elkies28.K28R062.datum131.prime⟩
noncomputable def split : SplitData 134503 where
  t0 := Elkies28.K28R062.datum131.translatedRoot
  t1 := Elkies28.K28R062.datum132.translatedRoot
  t2 := Elkies28.K28R062.datum133.translatedRoot
  exponent := Elkies28.K28R062.datum131.exponent
  root0 := Elkies28.K28R062.datum131.root
  root1 := Elkies28.K28R062.datum132.root
  root2 := Elkies28.K28R062.datum133.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135711)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12548, by decide⟩ ⟨12549, by decide⟩ ⟨12550, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135711) = [(12548, 2), (12549, 2), (12550, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum131 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum132 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum133 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R062.datum131 (mem062 Elkies28.K28R062.datum131 hm0) ⟨12548, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R062.datum132 (mem062 Elkies28.K28R062.datum132 hm1) ⟨12549, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R062.datum133 (mem062 Elkies28.K28R062.datum133 hm2) ⟨12550, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135711

namespace Row135712
local instance : Fact (Nat.Prime 134513) := ⟨Elkies28.K28R062.datum134.prime⟩
noncomputable def split : SplitData 134513 where
  t0 := Elkies28.K28R062.datum134.translatedRoot
  t1 := Elkies28.K28R062.datum135.translatedRoot
  t2 := Elkies28.K28R062.datum136.translatedRoot
  exponent := Elkies28.K28R062.datum134.exponent
  root0 := Elkies28.K28R062.datum134.root
  root1 := Elkies28.K28R062.datum135.root
  root2 := Elkies28.K28R062.datum136.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135712)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12551, by decide⟩ ⟨12552, by decide⟩ ⟨12553, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135712) = [(12551, 2), (12552, 2), (12553, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum134 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum135 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum136 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R062.datum134 (mem062 Elkies28.K28R062.datum134 hm0) ⟨12551, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R062.datum135 (mem062 Elkies28.K28R062.datum135 hm1) ⟨12552, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R062.datum136 (mem062 Elkies28.K28R062.datum136 hm2) ⟨12553, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135712

namespace Row135713
local instance : Fact (Nat.Prime 134581) := ⟨Elkies28.K28R062.datum137.prime⟩
noncomputable def split : SplitData 134581 where
  t0 := Elkies28.K28R062.datum137.translatedRoot
  t1 := Elkies28.K28R062.datum138.translatedRoot
  t2 := Elkies28.K28R062.datum139.translatedRoot
  exponent := Elkies28.K28R062.datum137.exponent
  root0 := Elkies28.K28R062.datum137.root
  root1 := Elkies28.K28R062.datum138.root
  root2 := Elkies28.K28R062.datum139.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135713)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12554, by decide⟩ ⟨12555, by decide⟩ ⟨12556, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135713) = [(12554, 2), (12555, 2), (12556, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum137 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum138 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum139 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R062.datum137 (mem062 Elkies28.K28R062.datum137 hm0) ⟨12554, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R062.datum138 (mem062 Elkies28.K28R062.datum138 hm1) ⟨12555, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R062.datum139 (mem062 Elkies28.K28R062.datum139 hm2) ⟨12556, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135713

namespace Row135714
local instance : Fact (Nat.Prime 134669) := ⟨Elkies28.K28R062.datum145.prime⟩
noncomputable def split : SplitData 134669 where
  t0 := Elkies28.K28R062.datum145.translatedRoot
  t1 := Elkies28.K28R062.datum146.translatedRoot
  t2 := Elkies28.K28R062.datum147.translatedRoot
  exponent := Elkies28.K28R062.datum145.exponent
  root0 := Elkies28.K28R062.datum145.root
  root1 := Elkies28.K28R062.datum146.root
  root2 := Elkies28.K28R062.datum147.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135714)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12562, by decide⟩ ⟨12563, by decide⟩ ⟨12564, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135714) = [(12562, 2), (12563, 2), (12564, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum145 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum146 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum147 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R062.datum145 (mem062 Elkies28.K28R062.datum145 hm0) ⟨12562, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R062.datum146 (mem062 Elkies28.K28R062.datum146 hm1) ⟨12563, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R062.datum147 (mem062 Elkies28.K28R062.datum147 hm2) ⟨12564, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135714

namespace Row135715
local instance : Fact (Nat.Prime 134839) := ⟨Elkies28.K28R062.datum152.prime⟩
noncomputable def split : SplitData 134839 where
  t0 := Elkies28.K28R062.datum152.translatedRoot
  t1 := Elkies28.K28R062.datum153.translatedRoot
  t2 := Elkies28.K28R062.datum154.translatedRoot
  exponent := Elkies28.K28R062.datum152.exponent
  root0 := Elkies28.K28R062.datum152.root
  root1 := Elkies28.K28R062.datum153.root
  root2 := Elkies28.K28R062.datum154.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135715)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12569, by decide⟩ ⟨12570, by decide⟩ ⟨12571, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135715) = [(12569, 2), (12570, 2), (12571, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum152 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum153 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum154 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R062.datum152 (mem062 Elkies28.K28R062.datum152 hm0) ⟨12569, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R062.datum153 (mem062 Elkies28.K28R062.datum153 hm1) ⟨12570, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R062.datum154 (mem062 Elkies28.K28R062.datum154 hm2) ⟨12571, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135715

namespace Row135716
local instance : Fact (Nat.Prime 134873) := ⟨Elkies28.K28R062.datum156.prime⟩
noncomputable def split : SplitData 134873 where
  t0 := Elkies28.K28R062.datum156.translatedRoot
  t1 := Elkies28.K28R062.datum157.translatedRoot
  t2 := Elkies28.K28R062.datum158.translatedRoot
  exponent := Elkies28.K28R062.datum156.exponent
  root0 := Elkies28.K28R062.datum156.root
  root1 := Elkies28.K28R062.datum157.root
  root2 := Elkies28.K28R062.datum158.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135716)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12573, by decide⟩ ⟨12574, by decide⟩ ⟨12575, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135716) = [(12573, 2), (12574, 2), (12575, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum156 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum157 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum158 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R062.datum156 (mem062 Elkies28.K28R062.datum156 hm0) ⟨12573, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R062.datum157 (mem062 Elkies28.K28R062.datum157 hm1) ⟨12574, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R062.datum158 (mem062 Elkies28.K28R062.datum158 hm2) ⟨12575, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135716

namespace Row135717
local instance : Fact (Nat.Prime 134917) := ⟨Elkies28.K28R062.datum160.prime⟩
noncomputable def split : SplitData 134917 where
  t0 := Elkies28.K28R062.datum160.translatedRoot
  t1 := Elkies28.K28R062.datum161.translatedRoot
  t2 := Elkies28.K28R062.datum162.translatedRoot
  exponent := Elkies28.K28R062.datum160.exponent
  root0 := Elkies28.K28R062.datum160.root
  root1 := Elkies28.K28R062.datum161.root
  root2 := Elkies28.K28R062.datum162.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135717)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12577, by decide⟩ ⟨12578, by decide⟩ ⟨12579, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135717) = [(12577, 2), (12578, 2), (12579, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum160 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum161 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum162 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R062.datum160 (mem062 Elkies28.K28R062.datum160 hm0) ⟨12577, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R062.datum161 (mem062 Elkies28.K28R062.datum161 hm1) ⟨12578, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R062.datum162 (mem062 Elkies28.K28R062.datum162 hm2) ⟨12579, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135717

namespace Row135718
local instance : Fact (Nat.Prime 134999) := ⟨Elkies28.K28R062.datum164.prime⟩
noncomputable def split : SplitData 134999 where
  t0 := Elkies28.K28R062.datum164.translatedRoot
  t1 := Elkies28.K28R062.datum165.translatedRoot
  t2 := Elkies28.K28R062.datum166.translatedRoot
  exponent := Elkies28.K28R062.datum164.exponent
  root0 := Elkies28.K28R062.datum164.root
  root1 := Elkies28.K28R062.datum165.root
  root2 := Elkies28.K28R062.datum166.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135718)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12581, by decide⟩ ⟨12582, by decide⟩ ⟨12583, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135718) = [(12581, 2), (12582, 2), (12583, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum164 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum165 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum166 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R062.datum164 (mem062 Elkies28.K28R062.datum164 hm0) ⟨12581, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R062.datum165 (mem062 Elkies28.K28R062.datum165 hm1) ⟨12582, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R062.datum166 (mem062 Elkies28.K28R062.datum166 hm2) ⟨12583, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135718

namespace Row135719
local instance : Fact (Nat.Prime 135017) := ⟨Elkies28.K28R062.datum167.prime⟩
noncomputable def split : SplitData 135017 where
  t0 := Elkies28.K28R062.datum167.translatedRoot
  t1 := Elkies28.K28R062.datum168.translatedRoot
  t2 := Elkies28.K28R062.datum169.translatedRoot
  exponent := Elkies28.K28R062.datum167.exponent
  root0 := Elkies28.K28R062.datum167.root
  root1 := Elkies28.K28R062.datum168.root
  root2 := Elkies28.K28R062.datum169.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135719)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12584, by decide⟩ ⟨12585, by decide⟩ ⟨12586, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135719) = [(12584, 2), (12585, 2), (12586, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum167 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum168 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum169 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R062.datum167 (mem062 Elkies28.K28R062.datum167 hm0) ⟨12584, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R062.datum168 (mem062 Elkies28.K28R062.datum168 hm1) ⟨12585, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R062.datum169 (mem062 Elkies28.K28R062.datum169 hm2) ⟨12586, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135719

namespace Row135720
local instance : Fact (Nat.Prime 135029) := ⟨Elkies28.K28R062.datum171.prime⟩
noncomputable def split : SplitData 135029 where
  t0 := Elkies28.K28R062.datum171.translatedRoot
  t1 := Elkies28.K28R062.datum172.translatedRoot
  t2 := Elkies28.K28R062.datum173.translatedRoot
  exponent := Elkies28.K28R062.datum171.exponent
  root0 := Elkies28.K28R062.datum171.root
  root1 := Elkies28.K28R062.datum172.root
  root2 := Elkies28.K28R062.datum173.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135720)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12588, by decide⟩ ⟨12589, by decide⟩ ⟨12590, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135720) = [(12588, 2), (12589, 2), (12590, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum171 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum172 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum173 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R062.datum171 (mem062 Elkies28.K28R062.datum171 hm0) ⟨12588, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R062.datum172 (mem062 Elkies28.K28R062.datum172 hm1) ⟨12589, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R062.datum173 (mem062 Elkies28.K28R062.datum173 hm2) ⟨12590, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135720

namespace Row135721
local instance : Fact (Nat.Prime 135101) := ⟨Elkies28.K28R062.datum177.prime⟩
noncomputable def split : SplitData 135101 where
  t0 := Elkies28.K28R062.datum177.translatedRoot
  t1 := Elkies28.K28R062.datum178.translatedRoot
  t2 := Elkies28.K28R062.datum179.translatedRoot
  exponent := Elkies28.K28R062.datum177.exponent
  root0 := Elkies28.K28R062.datum177.root
  root1 := Elkies28.K28R062.datum178.root
  root2 := Elkies28.K28R062.datum179.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135721)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12594, by decide⟩ ⟨12595, by decide⟩ ⟨12596, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135721) = [(12594, 2), (12595, 2), (12596, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum177 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum178 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum179 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R062.datum177 (mem062 Elkies28.K28R062.datum177 hm0) ⟨12594, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R062.datum178 (mem062 Elkies28.K28R062.datum178 hm1) ⟨12595, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R062.datum179 (mem062 Elkies28.K28R062.datum179 hm2) ⟨12596, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135721

namespace Row135722
local instance : Fact (Nat.Prime 135131) := ⟨Elkies28.K28R062.datum181.prime⟩
noncomputable def split : SplitData 135131 where
  t0 := Elkies28.K28R062.datum181.translatedRoot
  t1 := Elkies28.K28R062.datum182.translatedRoot
  t2 := Elkies28.K28R062.datum183.translatedRoot
  exponent := Elkies28.K28R062.datum181.exponent
  root0 := Elkies28.K28R062.datum181.root
  root1 := Elkies28.K28R062.datum182.root
  root2 := Elkies28.K28R062.datum183.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135722)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12598, by decide⟩ ⟨12599, by decide⟩ ⟨12600, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135722) = [(12598, 2), (12599, 2), (12600, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum181 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum182 ∈ Elkies28.K28C062.rawData := by simp [Elkies28.K28C062.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum183 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R062.datum181 (mem062 Elkies28.K28R062.datum181 hm0) ⟨12598, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R062.datum182 (mem062 Elkies28.K28R062.datum182 hm1) ⟨12599, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R062.datum183 (mem063 Elkies28.K28R062.datum183 hm2) ⟨12600, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135722

namespace Row135723
local instance : Fact (Nat.Prime 135173) := ⟨Elkies28.K28R062.datum185.prime⟩
noncomputable def split : SplitData 135173 where
  t0 := Elkies28.K28R062.datum185.translatedRoot
  t1 := Elkies28.K28R062.datum186.translatedRoot
  t2 := Elkies28.K28R062.datum187.translatedRoot
  exponent := Elkies28.K28R062.datum185.exponent
  root0 := Elkies28.K28R062.datum185.root
  root1 := Elkies28.K28R062.datum186.root
  root2 := Elkies28.K28R062.datum187.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135723)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12602, by decide⟩ ⟨12603, by decide⟩ ⟨12604, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135723) = [(12602, 2), (12603, 2), (12604, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum185 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum186 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum187 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R062.datum185 (mem063 Elkies28.K28R062.datum185 hm0) ⟨12602, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R062.datum186 (mem063 Elkies28.K28R062.datum186 hm1) ⟨12603, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R062.datum187 (mem063 Elkies28.K28R062.datum187 hm2) ⟨12604, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135723

namespace Row135724
local instance : Fact (Nat.Prime 135181) := ⟨Elkies28.K28R062.datum188.prime⟩
noncomputable def split : SplitData 135181 where
  t0 := Elkies28.K28R062.datum188.translatedRoot
  t1 := Elkies28.K28R062.datum189.translatedRoot
  t2 := Elkies28.K28R062.datum190.translatedRoot
  exponent := Elkies28.K28R062.datum188.exponent
  root0 := Elkies28.K28R062.datum188.root
  root1 := Elkies28.K28R062.datum189.root
  root2 := Elkies28.K28R062.datum190.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135724)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12605, by decide⟩ ⟨12606, by decide⟩ ⟨12607, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135724) = [(12605, 2), (12606, 2), (12607, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum188 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum189 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum190 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R062.datum188 (mem063 Elkies28.K28R062.datum188 hm0) ⟨12605, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R062.datum189 (mem063 Elkies28.K28R062.datum189 hm1) ⟨12606, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R062.datum190 (mem063 Elkies28.K28R062.datum190 hm2) ⟨12607, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135724

namespace Row135725
local instance : Fact (Nat.Prime 135281) := ⟨Elkies28.K28R062.datum196.prime⟩
noncomputable def split : SplitData 135281 where
  t0 := Elkies28.K28R062.datum196.translatedRoot
  t1 := Elkies28.K28R062.datum197.translatedRoot
  t2 := Elkies28.K28R062.datum198.translatedRoot
  exponent := Elkies28.K28R062.datum196.exponent
  root0 := Elkies28.K28R062.datum196.root
  root1 := Elkies28.K28R062.datum197.root
  root2 := Elkies28.K28R062.datum198.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135725)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12613, by decide⟩ ⟨12614, by decide⟩ ⟨12615, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135725) = [(12613, 2), (12614, 2), (12615, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum196 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum197 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum198 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R062.datum196 (mem063 Elkies28.K28R062.datum196 hm0) ⟨12613, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R062.datum197 (mem063 Elkies28.K28R062.datum197 hm1) ⟨12614, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R062.datum198 (mem063 Elkies28.K28R062.datum198 hm2) ⟨12615, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135725

namespace Row135726
local instance : Fact (Nat.Prime 135391) := ⟨Elkies28.K28R063.datum002.prime⟩
noncomputable def split : SplitData 135391 where
  t0 := Elkies28.K28R063.datum002.translatedRoot
  t1 := Elkies28.K28R063.datum003.translatedRoot
  t2 := Elkies28.K28R063.datum004.translatedRoot
  exponent := Elkies28.K28R063.datum002.exponent
  root0 := Elkies28.K28R063.datum002.root
  root1 := Elkies28.K28R063.datum003.root
  root2 := Elkies28.K28R063.datum004.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135726)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12619, by decide⟩ ⟨12620, by decide⟩ ⟨12621, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135726) = [(12619, 2), (12620, 2), (12621, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum002 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum003 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum004 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R063.datum002 (mem063 Elkies28.K28R063.datum002 hm0) ⟨12619, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R063.datum003 (mem063 Elkies28.K28R063.datum003 hm1) ⟨12620, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R063.datum004 (mem063 Elkies28.K28R063.datum004 hm2) ⟨12621, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135726

namespace Row135727
local instance : Fact (Nat.Prime 135403) := ⟨Elkies28.K28R063.datum005.prime⟩
noncomputable def split : SplitData 135403 where
  t0 := Elkies28.K28R063.datum005.translatedRoot
  t1 := Elkies28.K28R063.datum006.translatedRoot
  t2 := Elkies28.K28R063.datum007.translatedRoot
  exponent := Elkies28.K28R063.datum005.exponent
  root0 := Elkies28.K28R063.datum005.root
  root1 := Elkies28.K28R063.datum006.root
  root2 := Elkies28.K28R063.datum007.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135727)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12622, by decide⟩ ⟨12623, by decide⟩ ⟨12624, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135727) = [(12622, 2), (12623, 2), (12624, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum005 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum006 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum007 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R063.datum005 (mem063 Elkies28.K28R063.datum005 hm0) ⟨12622, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R063.datum006 (mem063 Elkies28.K28R063.datum006 hm1) ⟨12623, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R063.datum007 (mem063 Elkies28.K28R063.datum007 hm2) ⟨12624, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135727

namespace Row135728
local instance : Fact (Nat.Prime 135409) := ⟨Elkies28.K28R063.datum008.prime⟩
noncomputable def split : SplitData 135409 where
  t0 := Elkies28.K28R063.datum008.translatedRoot
  t1 := Elkies28.K28R063.datum009.translatedRoot
  t2 := Elkies28.K28R063.datum010.translatedRoot
  exponent := Elkies28.K28R063.datum008.exponent
  root0 := Elkies28.K28R063.datum008.root
  root1 := Elkies28.K28R063.datum009.root
  root2 := Elkies28.K28R063.datum010.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135728)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12625, by decide⟩ ⟨12626, by decide⟩ ⟨12627, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135728) = [(12625, 2), (12626, 2), (12627, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum008 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum009 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum010 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R063.datum008 (mem063 Elkies28.K28R063.datum008 hm0) ⟨12625, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R063.datum009 (mem063 Elkies28.K28R063.datum009 hm1) ⟨12626, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R063.datum010 (mem063 Elkies28.K28R063.datum010 hm2) ⟨12627, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135728

namespace Row135729
local instance : Fact (Nat.Prime 135511) := ⟨Elkies28.K28R063.datum016.prime⟩
noncomputable def split : SplitData 135511 where
  t0 := Elkies28.K28R063.datum016.translatedRoot
  t1 := Elkies28.K28R063.datum017.translatedRoot
  t2 := Elkies28.K28R063.datum018.translatedRoot
  exponent := Elkies28.K28R063.datum016.exponent
  root0 := Elkies28.K28R063.datum016.root
  root1 := Elkies28.K28R063.datum017.root
  root2 := Elkies28.K28R063.datum018.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135729)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12633, by decide⟩ ⟨12634, by decide⟩ ⟨12635, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135729) = [(12633, 2), (12634, 2), (12635, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum016 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum017 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum018 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R063.datum016 (mem063 Elkies28.K28R063.datum016 hm0) ⟨12633, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R063.datum017 (mem063 Elkies28.K28R063.datum017 hm1) ⟨12634, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R063.datum018 (mem063 Elkies28.K28R063.datum018 hm2) ⟨12635, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135729

namespace Row135730
local instance : Fact (Nat.Prime 135623) := ⟨Elkies28.K28R063.datum026.prime⟩
noncomputable def split : SplitData 135623 where
  t0 := Elkies28.K28R063.datum026.translatedRoot
  t1 := Elkies28.K28R063.datum027.translatedRoot
  t2 := Elkies28.K28R063.datum028.translatedRoot
  exponent := Elkies28.K28R063.datum026.exponent
  root0 := Elkies28.K28R063.datum026.root
  root1 := Elkies28.K28R063.datum027.root
  root2 := Elkies28.K28R063.datum028.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135730)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12643, by decide⟩ ⟨12644, by decide⟩ ⟨12645, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135730) = [(12643, 2), (12644, 2), (12645, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum026 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum027 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum028 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R063.datum026 (mem063 Elkies28.K28R063.datum026 hm0) ⟨12643, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R063.datum027 (mem063 Elkies28.K28R063.datum027 hm1) ⟨12644, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R063.datum028 (mem063 Elkies28.K28R063.datum028 hm2) ⟨12645, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135730

namespace Row135731
local instance : Fact (Nat.Prime 135697) := ⟨Elkies28.K28R063.datum032.prime⟩
noncomputable def split : SplitData 135697 where
  t0 := Elkies28.K28R063.datum032.translatedRoot
  t1 := Elkies28.K28R063.datum033.translatedRoot
  t2 := Elkies28.K28R063.datum034.translatedRoot
  exponent := Elkies28.K28R063.datum032.exponent
  root0 := Elkies28.K28R063.datum032.root
  root1 := Elkies28.K28R063.datum033.root
  root2 := Elkies28.K28R063.datum034.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135731)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12649, by decide⟩ ⟨12650, by decide⟩ ⟨12651, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135731) = [(12649, 2), (12650, 2), (12651, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum032 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum033 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum034 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R063.datum032 (mem063 Elkies28.K28R063.datum032 hm0) ⟨12649, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R063.datum033 (mem063 Elkies28.K28R063.datum033 hm1) ⟨12650, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R063.datum034 (mem063 Elkies28.K28R063.datum034 hm2) ⟨12651, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135731

namespace Row135732
local instance : Fact (Nat.Prime 135727) := ⟨Elkies28.K28R063.datum037.prime⟩
noncomputable def split : SplitData 135727 where
  t0 := Elkies28.K28R063.datum037.translatedRoot
  t1 := Elkies28.K28R063.datum038.translatedRoot
  t2 := Elkies28.K28R063.datum039.translatedRoot
  exponent := Elkies28.K28R063.datum037.exponent
  root0 := Elkies28.K28R063.datum037.root
  root1 := Elkies28.K28R063.datum038.root
  root2 := Elkies28.K28R063.datum039.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135732)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12654, by decide⟩ ⟨12655, by decide⟩ ⟨12656, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135732) = [(12654, 2), (12655, 2), (12656, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum037 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum038 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum039 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R063.datum037 (mem063 Elkies28.K28R063.datum037 hm0) ⟨12654, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R063.datum038 (mem063 Elkies28.K28R063.datum038 hm1) ⟨12655, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R063.datum039 (mem063 Elkies28.K28R063.datum039 hm2) ⟨12656, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135732

namespace Row135733
local instance : Fact (Nat.Prime 135743) := ⟨Elkies28.K28R063.datum041.prime⟩
noncomputable def split : SplitData 135743 where
  t0 := Elkies28.K28R063.datum041.translatedRoot
  t1 := Elkies28.K28R063.datum042.translatedRoot
  t2 := Elkies28.K28R063.datum043.translatedRoot
  exponent := Elkies28.K28R063.datum041.exponent
  root0 := Elkies28.K28R063.datum041.root
  root1 := Elkies28.K28R063.datum042.root
  root2 := Elkies28.K28R063.datum043.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135733)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12658, by decide⟩ ⟨12659, by decide⟩ ⟨12660, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135733) = [(12658, 2), (12659, 2), (12660, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum041 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum042 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum043 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R063.datum041 (mem063 Elkies28.K28R063.datum041 hm0) ⟨12658, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R063.datum042 (mem063 Elkies28.K28R063.datum042 hm1) ⟨12659, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R063.datum043 (mem063 Elkies28.K28R063.datum043 hm2) ⟨12660, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135733

namespace Row135734
local instance : Fact (Nat.Prime 135799) := ⟨Elkies28.K28R063.datum044.prime⟩
noncomputable def split : SplitData 135799 where
  t0 := Elkies28.K28R063.datum044.translatedRoot
  t1 := Elkies28.K28R063.datum045.translatedRoot
  t2 := Elkies28.K28R063.datum046.translatedRoot
  exponent := Elkies28.K28R063.datum044.exponent
  root0 := Elkies28.K28R063.datum044.root
  root1 := Elkies28.K28R063.datum045.root
  root2 := Elkies28.K28R063.datum046.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135734)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12661, by decide⟩ ⟨12662, by decide⟩ ⟨12663, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135734) = [(12661, 2), (12662, 2), (12663, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum044 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum045 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum046 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R063.datum044 (mem063 Elkies28.K28R063.datum044 hm0) ⟨12661, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R063.datum045 (mem063 Elkies28.K28R063.datum045 hm1) ⟨12662, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R063.datum046 (mem063 Elkies28.K28R063.datum046 hm2) ⟨12663, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135734

namespace Row135735
local instance : Fact (Nat.Prime 135841) := ⟨Elkies28.K28R063.datum048.prime⟩
noncomputable def split : SplitData 135841 where
  t0 := Elkies28.K28R063.datum048.translatedRoot
  t1 := Elkies28.K28R063.datum049.translatedRoot
  t2 := Elkies28.K28R063.datum050.translatedRoot
  exponent := Elkies28.K28R063.datum048.exponent
  root0 := Elkies28.K28R063.datum048.root
  root1 := Elkies28.K28R063.datum049.root
  root2 := Elkies28.K28R063.datum050.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135735)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12665, by decide⟩ ⟨12666, by decide⟩ ⟨12667, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135735) = [(12665, 2), (12666, 2), (12667, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum048 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum049 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum050 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R063.datum048 (mem063 Elkies28.K28R063.datum048 hm0) ⟨12665, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R063.datum049 (mem063 Elkies28.K28R063.datum049 hm1) ⟨12666, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R063.datum050 (mem063 Elkies28.K28R063.datum050 hm2) ⟨12667, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135735

namespace Row135736
local instance : Fact (Nat.Prime 135887) := ⟨Elkies28.K28R063.datum052.prime⟩
noncomputable def split : SplitData 135887 where
  t0 := Elkies28.K28R063.datum052.translatedRoot
  t1 := Elkies28.K28R063.datum053.translatedRoot
  t2 := Elkies28.K28R063.datum054.translatedRoot
  exponent := Elkies28.K28R063.datum052.exponent
  root0 := Elkies28.K28R063.datum052.root
  root1 := Elkies28.K28R063.datum053.root
  root2 := Elkies28.K28R063.datum054.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135736)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12669, by decide⟩ ⟨12670, by decide⟩ ⟨12671, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135736) = [(12669, 2), (12670, 2), (12671, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum052 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum053 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum054 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R063.datum052 (mem063 Elkies28.K28R063.datum052 hm0) ⟨12669, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R063.datum053 (mem063 Elkies28.K28R063.datum053 hm1) ⟨12670, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R063.datum054 (mem063 Elkies28.K28R063.datum054 hm2) ⟨12671, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135736

namespace Row135737
local instance : Fact (Nat.Prime 135899) := ⟨Elkies28.K28R063.datum055.prime⟩
noncomputable def split : SplitData 135899 where
  t0 := Elkies28.K28R063.datum055.translatedRoot
  t1 := Elkies28.K28R063.datum056.translatedRoot
  t2 := Elkies28.K28R063.datum057.translatedRoot
  exponent := Elkies28.K28R063.datum055.exponent
  root0 := Elkies28.K28R063.datum055.root
  root1 := Elkies28.K28R063.datum056.root
  root2 := Elkies28.K28R063.datum057.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135737)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12672, by decide⟩ ⟨12673, by decide⟩ ⟨12674, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135737) = [(12672, 2), (12673, 2), (12674, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum055 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum056 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum057 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R063.datum055 (mem063 Elkies28.K28R063.datum055 hm0) ⟨12672, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R063.datum056 (mem063 Elkies28.K28R063.datum056 hm1) ⟨12673, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R063.datum057 (mem063 Elkies28.K28R063.datum057 hm2) ⟨12674, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135737

namespace Row135738
local instance : Fact (Nat.Prime 135913) := ⟨Elkies28.K28R063.datum058.prime⟩
noncomputable def split : SplitData 135913 where
  t0 := Elkies28.K28R063.datum058.translatedRoot
  t1 := Elkies28.K28R063.datum059.translatedRoot
  t2 := Elkies28.K28R063.datum060.translatedRoot
  exponent := Elkies28.K28R063.datum058.exponent
  root0 := Elkies28.K28R063.datum058.root
  root1 := Elkies28.K28R063.datum059.root
  root2 := Elkies28.K28R063.datum060.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135738)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12675, by decide⟩ ⟨12676, by decide⟩ ⟨12677, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135738) = [(12675, 2), (12676, 2), (12677, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum058 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum059 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum060 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R063.datum058 (mem063 Elkies28.K28R063.datum058 hm0) ⟨12675, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R063.datum059 (mem063 Elkies28.K28R063.datum059 hm1) ⟨12676, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R063.datum060 (mem063 Elkies28.K28R063.datum060 hm2) ⟨12677, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135738

namespace Row135739
local instance : Fact (Nat.Prime 136043) := ⟨Elkies28.K28R063.datum063.prime⟩
noncomputable def split : SplitData 136043 where
  t0 := Elkies28.K28R063.datum063.translatedRoot
  t1 := Elkies28.K28R063.datum064.translatedRoot
  t2 := Elkies28.K28R063.datum065.translatedRoot
  exponent := Elkies28.K28R063.datum063.exponent
  root0 := Elkies28.K28R063.datum063.root
  root1 := Elkies28.K28R063.datum064.root
  root2 := Elkies28.K28R063.datum065.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135739)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12680, by decide⟩ ⟨12681, by decide⟩ ⟨12682, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135739) = [(12680, 2), (12681, 2), (12682, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum063 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum064 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum065 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R063.datum063 (mem063 Elkies28.K28R063.datum063 hm0) ⟨12680, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R063.datum064 (mem063 Elkies28.K28R063.datum064 hm1) ⟨12681, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R063.datum065 (mem063 Elkies28.K28R063.datum065 hm2) ⟨12682, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135739

namespace Row135740
local instance : Fact (Nat.Prime 136067) := ⟨Elkies28.K28R063.datum067.prime⟩
noncomputable def split : SplitData 136067 where
  t0 := Elkies28.K28R063.datum067.translatedRoot
  t1 := Elkies28.K28R063.datum068.translatedRoot
  t2 := Elkies28.K28R063.datum069.translatedRoot
  exponent := Elkies28.K28R063.datum067.exponent
  root0 := Elkies28.K28R063.datum067.root
  root1 := Elkies28.K28R063.datum068.root
  root2 := Elkies28.K28R063.datum069.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135740)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12684, by decide⟩ ⟨12685, by decide⟩ ⟨12686, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135740) = [(12684, 2), (12685, 2), (12686, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum067 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum068 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum069 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R063.datum067 (mem063 Elkies28.K28R063.datum067 hm0) ⟨12684, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R063.datum068 (mem063 Elkies28.K28R063.datum068 hm1) ⟨12685, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R063.datum069 (mem063 Elkies28.K28R063.datum069 hm2) ⟨12686, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135740

namespace Row135741
local instance : Fact (Nat.Prime 136099) := ⟨Elkies28.K28R063.datum072.prime⟩
noncomputable def split : SplitData 136099 where
  t0 := Elkies28.K28R063.datum072.translatedRoot
  t1 := Elkies28.K28R063.datum073.translatedRoot
  t2 := Elkies28.K28R063.datum074.translatedRoot
  exponent := Elkies28.K28R063.datum072.exponent
  root0 := Elkies28.K28R063.datum072.root
  root1 := Elkies28.K28R063.datum073.root
  root2 := Elkies28.K28R063.datum074.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135741)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12689, by decide⟩ ⟨12690, by decide⟩ ⟨12691, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135741) = [(12689, 2), (12690, 2), (12691, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum072 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum073 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum074 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R063.datum072 (mem063 Elkies28.K28R063.datum072 hm0) ⟨12689, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R063.datum073 (mem063 Elkies28.K28R063.datum073 hm1) ⟨12690, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R063.datum074 (mem063 Elkies28.K28R063.datum074 hm2) ⟨12691, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135741

namespace Row135742
local instance : Fact (Nat.Prime 136237) := ⟨Elkies28.K28R063.datum080.prime⟩
noncomputable def split : SplitData 136237 where
  t0 := Elkies28.K28R063.datum080.translatedRoot
  t1 := Elkies28.K28R063.datum081.translatedRoot
  t2 := Elkies28.K28R063.datum082.translatedRoot
  exponent := Elkies28.K28R063.datum080.exponent
  root0 := Elkies28.K28R063.datum080.root
  root1 := Elkies28.K28R063.datum081.root
  root2 := Elkies28.K28R063.datum082.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135742)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12697, by decide⟩ ⟨12698, by decide⟩ ⟨12699, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135742) = [(12697, 2), (12698, 2), (12699, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum080 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum081 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum082 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R063.datum080 (mem063 Elkies28.K28R063.datum080 hm0) ⟨12697, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R063.datum081 (mem063 Elkies28.K28R063.datum081 hm1) ⟨12698, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R063.datum082 (mem063 Elkies28.K28R063.datum082 hm2) ⟨12699, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135742

namespace Row135743
local instance : Fact (Nat.Prime 136247) := ⟨Elkies28.K28R063.datum083.prime⟩
noncomputable def split : SplitData 136247 where
  t0 := Elkies28.K28R063.datum083.translatedRoot
  t1 := Elkies28.K28R063.datum084.translatedRoot
  t2 := Elkies28.K28R063.datum085.translatedRoot
  exponent := Elkies28.K28R063.datum083.exponent
  root0 := Elkies28.K28R063.datum083.root
  root1 := Elkies28.K28R063.datum084.root
  root2 := Elkies28.K28R063.datum085.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135743)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12700, by decide⟩ ⟨12701, by decide⟩ ⟨12702, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135743) = [(12700, 2), (12701, 2), (12702, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum083 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum084 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum085 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R063.datum083 (mem063 Elkies28.K28R063.datum083 hm0) ⟨12700, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R063.datum084 (mem063 Elkies28.K28R063.datum084 hm1) ⟨12701, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R063.datum085 (mem063 Elkies28.K28R063.datum085 hm2) ⟨12702, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135743

namespace Row135744
local instance : Fact (Nat.Prime 136327) := ⟨Elkies28.K28R063.datum090.prime⟩
noncomputable def split : SplitData 136327 where
  t0 := Elkies28.K28R063.datum090.translatedRoot
  t1 := Elkies28.K28R063.datum091.translatedRoot
  t2 := Elkies28.K28R063.datum092.translatedRoot
  exponent := Elkies28.K28R063.datum090.exponent
  root0 := Elkies28.K28R063.datum090.root
  root1 := Elkies28.K28R063.datum091.root
  root2 := Elkies28.K28R063.datum092.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135744)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12707, by decide⟩ ⟨12708, by decide⟩ ⟨12709, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135744) = [(12707, 2), (12708, 2), (12709, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum090 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum091 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum092 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R063.datum090 (mem063 Elkies28.K28R063.datum090 hm0) ⟨12707, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R063.datum091 (mem063 Elkies28.K28R063.datum091 hm1) ⟨12708, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R063.datum092 (mem063 Elkies28.K28R063.datum092 hm2) ⟨12709, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135744

namespace Row135745
local instance : Fact (Nat.Prime 136373) := ⟨Elkies28.K28R063.datum094.prime⟩
noncomputable def split : SplitData 136373 where
  t0 := Elkies28.K28R063.datum094.translatedRoot
  t1 := Elkies28.K28R063.datum095.translatedRoot
  t2 := Elkies28.K28R063.datum096.translatedRoot
  exponent := Elkies28.K28R063.datum094.exponent
  root0 := Elkies28.K28R063.datum094.root
  root1 := Elkies28.K28R063.datum095.root
  root2 := Elkies28.K28R063.datum096.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135745)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12711, by decide⟩ ⟨12712, by decide⟩ ⟨12713, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135745) = [(12711, 2), (12712, 2), (12713, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum094 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum095 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum096 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R063.datum094 (mem063 Elkies28.K28R063.datum094 hm0) ⟨12711, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R063.datum095 (mem063 Elkies28.K28R063.datum095 hm1) ⟨12712, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R063.datum096 (mem063 Elkies28.K28R063.datum096 hm2) ⟨12713, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135745

namespace Row135746
local instance : Fact (Nat.Prime 136417) := ⟨Elkies28.K28R063.datum099.prime⟩
noncomputable def split : SplitData 136417 where
  t0 := Elkies28.K28R063.datum099.translatedRoot
  t1 := Elkies28.K28R063.datum100.translatedRoot
  t2 := Elkies28.K28R063.datum101.translatedRoot
  exponent := Elkies28.K28R063.datum099.exponent
  root0 := Elkies28.K28R063.datum099.root
  root1 := Elkies28.K28R063.datum100.root
  root2 := Elkies28.K28R063.datum101.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135746)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12716, by decide⟩ ⟨12717, by decide⟩ ⟨12718, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135746) = [(12716, 2), (12717, 2), (12718, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum099 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum100 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum101 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R063.datum099 (mem063 Elkies28.K28R063.datum099 hm0) ⟨12716, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R063.datum100 (mem063 Elkies28.K28R063.datum100 hm1) ⟨12717, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R063.datum101 (mem063 Elkies28.K28R063.datum101 hm2) ⟨12718, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135746

namespace Row135747
local instance : Fact (Nat.Prime 136463) := ⟨Elkies28.K28R063.datum103.prime⟩
noncomputable def split : SplitData 136463 where
  t0 := Elkies28.K28R063.datum103.translatedRoot
  t1 := Elkies28.K28R063.datum104.translatedRoot
  t2 := Elkies28.K28R063.datum105.translatedRoot
  exponent := Elkies28.K28R063.datum103.exponent
  root0 := Elkies28.K28R063.datum103.root
  root1 := Elkies28.K28R063.datum104.root
  root2 := Elkies28.K28R063.datum105.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135747)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨12720, by decide⟩ ⟨12721, by decide⟩ ⟨12722, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135747) = [(12720, 2), (12721, 2), (12722, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum103 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum104 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum105 ∈ Elkies28.K28C063.rawData := by simp [Elkies28.K28C063.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R063.datum103 (mem063 Elkies28.K28R063.datum103 hm0) ⟨12720, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R063.datum104 (mem063 Elkies28.K28R063.datum104 hm1) ⟨12721, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R063.datum105 (mem063 Elkies28.K28R063.datum105 hm2) ⟨12722, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135747

def part000 : List (Fin 149155) := [rowFin 135648, rowFin 135649, rowFin 135650, rowFin 135651, rowFin 135652, rowFin 135653, rowFin 135654, rowFin 135655, rowFin 135656, rowFin 135657]

def part001 : List (Fin 149155) := [rowFin 135658, rowFin 135659, rowFin 135660, rowFin 135661, rowFin 135662, rowFin 135663, rowFin 135664, rowFin 135665, rowFin 135666, rowFin 135667]

def part002 : List (Fin 149155) := [rowFin 135668, rowFin 135669, rowFin 135670, rowFin 135671, rowFin 135672, rowFin 135673, rowFin 135674, rowFin 135675, rowFin 135676, rowFin 135677]

def part003 : List (Fin 149155) := [rowFin 135678, rowFin 135679, rowFin 135680, rowFin 135681, rowFin 135682, rowFin 135683, rowFin 135684, rowFin 135685, rowFin 135686, rowFin 135687]

def part004 : List (Fin 149155) := [rowFin 135688, rowFin 135689, rowFin 135690, rowFin 135691, rowFin 135692, rowFin 135693, rowFin 135694, rowFin 135695, rowFin 135696, rowFin 135697]

def part005 : List (Fin 149155) := [rowFin 135698, rowFin 135699, rowFin 135700, rowFin 135701, rowFin 135702, rowFin 135703, rowFin 135704, rowFin 135705, rowFin 135706, rowFin 135707]

def part006 : List (Fin 149155) := [rowFin 135708, rowFin 135709, rowFin 135710, rowFin 135711, rowFin 135712, rowFin 135713, rowFin 135714, rowFin 135715, rowFin 135716, rowFin 135717]

def part007 : List (Fin 149155) := [rowFin 135718, rowFin 135719, rowFin 135720, rowFin 135721, rowFin 135722, rowFin 135723, rowFin 135724, rowFin 135725, rowFin 135726, rowFin 135727]

def part008 : List (Fin 149155) := [rowFin 135728, rowFin 135729, rowFin 135730, rowFin 135731, rowFin 135732, rowFin 135733, rowFin 135734, rowFin 135735, rowFin 135736, rowFin 135737]

def part009 : List (Fin 149155) := [rowFin 135738, rowFin 135739, rowFin 135740, rowFin 135741, rowFin 135742, rowFin 135743, rowFin 135744, rowFin 135745, rowFin 135746, rowFin 135747]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135648.done (And.intro Row135649.done (And.intro Row135650.done (And.intro Row135651.done (And.intro Row135652.done (And.intro Row135653.done (And.intro Row135654.done (And.intro Row135655.done (And.intro Row135656.done (Row135657.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135658.done (And.intro Row135659.done (And.intro Row135660.done (And.intro Row135661.done (And.intro Row135662.done (And.intro Row135663.done (And.intro Row135664.done (And.intro Row135665.done (And.intro Row135666.done (Row135667.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135668.done (And.intro Row135669.done (And.intro Row135670.done (And.intro Row135671.done (And.intro Row135672.done (And.intro Row135673.done (And.intro Row135674.done (And.intro Row135675.done (And.intro Row135676.done (Row135677.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135678.done (And.intro Row135679.done (And.intro Row135680.done (And.intro Row135681.done (And.intro Row135682.done (And.intro Row135683.done (And.intro Row135684.done (And.intro Row135685.done (And.intro Row135686.done (Row135687.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135688.done (And.intro Row135689.done (And.intro Row135690.done (And.intro Row135691.done (And.intro Row135692.done (And.intro Row135693.done (And.intro Row135694.done (And.intro Row135695.done (And.intro Row135696.done (Row135697.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135698.done (And.intro Row135699.done (And.intro Row135700.done (And.intro Row135701.done (And.intro Row135702.done (And.intro Row135703.done (And.intro Row135704.done (And.intro Row135705.done (And.intro Row135706.done (Row135707.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135708.done (And.intro Row135709.done (And.intro Row135710.done (And.intro Row135711.done (And.intro Row135712.done (And.intro Row135713.done (And.intro Row135714.done (And.intro Row135715.done (And.intro Row135716.done (Row135717.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135718.done (And.intro Row135719.done (And.intro Row135720.done (And.intro Row135721.done (And.intro Row135722.done (And.intro Row135723.done (And.intro Row135724.done (And.intro Row135725.done (And.intro Row135726.done (Row135727.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135728.done (And.intro Row135729.done (And.intro Row135730.done (And.intro Row135731.done (And.intro Row135732.done (And.intro Row135733.done (And.intro Row135734.done (And.intro Row135735.done (And.intro Row135736.done (Row135737.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135738.done (And.intro Row135739.done (And.intro Row135740.done (And.intro Row135741.done (And.intro Row135742.done (And.intro Row135743.done (And.intro Row135744.done (And.intro Row135745.done (And.intro Row135746.done (Row135747.done)))))))))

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
end Elkies28.ScalarShards.G021
