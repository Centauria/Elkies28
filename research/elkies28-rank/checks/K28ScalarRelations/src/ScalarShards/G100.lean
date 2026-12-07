import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Z012

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G100
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem297 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C297.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N004.rawData,
    Elkies28.K28T00N037.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))

private lemma mem298 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C298.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N004.rawData,
    Elkies28.K28T00N037.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))

private lemma mem299 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C299.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N004.rawData,
    Elkies28.K28T00N037.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))

private lemma mem300 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C300.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N004.rawData,
    Elkies28.K28T00N037.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))

namespace Row143548
local instance : Fact (Nat.Prime 742409) := ⟨Elkies28.K28Z012.datum074.prime⟩
noncomputable def split : SplitData 742409 where
  t0 := Elkies28.K28Z012.datum074.translatedRoot
  t1 := Elkies28.K28Z012.datum075.translatedRoot
  t2 := Elkies28.K28Z012.datum076.translatedRoot
  exponent := Elkies28.K28Z012.datum074.exponent
  root0 := Elkies28.K28Z012.datum074.root
  root1 := Elkies28.K28Z012.datum075.root
  root2 := Elkies28.K28Z012.datum076.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143548)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59491, by decide⟩ ⟨59492, by decide⟩ ⟨59493, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143548) = [(59491, 2), (59492, 2), (59493, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum074 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum075 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum076 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum074 (mem297 Elkies28.K28Z012.datum074 hm0) ⟨59491, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum075 (mem297 Elkies28.K28Z012.datum075 hm1) ⟨59492, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum076 (mem297 Elkies28.K28Z012.datum076 hm2) ⟨59493, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143548

namespace Row143549
local instance : Fact (Nat.Prime 742541) := ⟨Elkies28.K28Z012.datum080.prime⟩
noncomputable def split : SplitData 742541 where
  t0 := Elkies28.K28Z012.datum080.translatedRoot
  t1 := Elkies28.K28Z012.datum081.translatedRoot
  t2 := Elkies28.K28Z012.datum082.translatedRoot
  exponent := Elkies28.K28Z012.datum080.exponent
  root0 := Elkies28.K28Z012.datum080.root
  root1 := Elkies28.K28Z012.datum081.root
  root2 := Elkies28.K28Z012.datum082.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143549)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59497, by decide⟩ ⟨59498, by decide⟩ ⟨59499, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143549) = [(59497, 2), (59498, 2), (59499, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum080 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum081 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum082 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum080 (mem297 Elkies28.K28Z012.datum080 hm0) ⟨59497, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum081 (mem297 Elkies28.K28Z012.datum081 hm1) ⟨59498, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum082 (mem297 Elkies28.K28Z012.datum082 hm2) ⟨59499, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143549

namespace Row143550
local instance : Fact (Nat.Prime 742619) := ⟨Elkies28.K28Z012.datum087.prime⟩
noncomputable def split : SplitData 742619 where
  t0 := Elkies28.K28Z012.datum087.translatedRoot
  t1 := Elkies28.K28Z012.datum088.translatedRoot
  t2 := Elkies28.K28Z012.datum089.translatedRoot
  exponent := Elkies28.K28Z012.datum087.exponent
  root0 := Elkies28.K28Z012.datum087.root
  root1 := Elkies28.K28Z012.datum088.root
  root2 := Elkies28.K28Z012.datum089.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143550)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59504, by decide⟩ ⟨59505, by decide⟩ ⟨59506, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143550) = [(59504, 2), (59505, 2), (59506, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum087 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum088 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum089 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum087 (mem297 Elkies28.K28Z012.datum087 hm0) ⟨59504, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum088 (mem297 Elkies28.K28Z012.datum088 hm1) ⟨59505, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum089 (mem297 Elkies28.K28Z012.datum089 hm2) ⟨59506, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143550

namespace Row143551
local instance : Fact (Nat.Prime 742681) := ⟨Elkies28.K28Z012.datum090.prime⟩
noncomputable def split : SplitData 742681 where
  t0 := Elkies28.K28Z012.datum090.translatedRoot
  t1 := Elkies28.K28Z012.datum091.translatedRoot
  t2 := Elkies28.K28Z012.datum092.translatedRoot
  exponent := Elkies28.K28Z012.datum090.exponent
  root0 := Elkies28.K28Z012.datum090.root
  root1 := Elkies28.K28Z012.datum091.root
  root2 := Elkies28.K28Z012.datum092.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143551)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59507, by decide⟩ ⟨59508, by decide⟩ ⟨59509, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143551) = [(59507, 2), (59508, 2), (59509, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum090 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum091 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum092 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum090 (mem297 Elkies28.K28Z012.datum090 hm0) ⟨59507, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum091 (mem297 Elkies28.K28Z012.datum091 hm1) ⟨59508, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum092 (mem297 Elkies28.K28Z012.datum092 hm2) ⟨59509, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143551

namespace Row143552
local instance : Fact (Nat.Prime 742711) := ⟨Elkies28.K28Z012.datum094.prime⟩
noncomputable def split : SplitData 742711 where
  t0 := Elkies28.K28Z012.datum094.translatedRoot
  t1 := Elkies28.K28Z012.datum095.translatedRoot
  t2 := Elkies28.K28Z012.datum096.translatedRoot
  exponent := Elkies28.K28Z012.datum094.exponent
  root0 := Elkies28.K28Z012.datum094.root
  root1 := Elkies28.K28Z012.datum095.root
  root2 := Elkies28.K28Z012.datum096.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143552)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59511, by decide⟩ ⟨59512, by decide⟩ ⟨59513, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143552) = [(59511, 2), (59512, 2), (59513, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum094 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum095 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum096 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum094 (mem297 Elkies28.K28Z012.datum094 hm0) ⟨59511, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum095 (mem297 Elkies28.K28Z012.datum095 hm1) ⟨59512, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum096 (mem297 Elkies28.K28Z012.datum096 hm2) ⟨59513, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143552

namespace Row143553
local instance : Fact (Nat.Prime 742783) := ⟨Elkies28.K28Z012.datum097.prime⟩
noncomputable def split : SplitData 742783 where
  t0 := Elkies28.K28Z012.datum097.translatedRoot
  t1 := Elkies28.K28Z012.datum098.translatedRoot
  t2 := Elkies28.K28Z012.datum099.translatedRoot
  exponent := Elkies28.K28Z012.datum097.exponent
  root0 := Elkies28.K28Z012.datum097.root
  root1 := Elkies28.K28Z012.datum098.root
  root2 := Elkies28.K28Z012.datum099.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143553)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59514, by decide⟩ ⟨59515, by decide⟩ ⟨59516, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143553) = [(59514, 2), (59515, 2), (59516, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum097 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum098 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum099 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum097 (mem297 Elkies28.K28Z012.datum097 hm0) ⟨59514, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum098 (mem297 Elkies28.K28Z012.datum098 hm1) ⟨59515, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum099 (mem297 Elkies28.K28Z012.datum099 hm2) ⟨59516, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143553

namespace Row143554
local instance : Fact (Nat.Prime 742909) := ⟨Elkies28.K28Z012.datum104.prime⟩
noncomputable def split : SplitData 742909 where
  t0 := Elkies28.K28Z012.datum104.translatedRoot
  t1 := Elkies28.K28Z012.datum105.translatedRoot
  t2 := Elkies28.K28Z012.datum106.translatedRoot
  exponent := Elkies28.K28Z012.datum104.exponent
  root0 := Elkies28.K28Z012.datum104.root
  root1 := Elkies28.K28Z012.datum105.root
  root2 := Elkies28.K28Z012.datum106.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143554)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59521, by decide⟩ ⟨59522, by decide⟩ ⟨59523, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143554) = [(59521, 2), (59522, 2), (59523, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum104 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum105 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum106 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum104 (mem297 Elkies28.K28Z012.datum104 hm0) ⟨59521, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum105 (mem297 Elkies28.K28Z012.datum105 hm1) ⟨59522, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum106 (mem297 Elkies28.K28Z012.datum106 hm2) ⟨59523, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143554

namespace Row143555
local instance : Fact (Nat.Prime 742913) := ⟨Elkies28.K28Z012.datum107.prime⟩
noncomputable def split : SplitData 742913 where
  t0 := Elkies28.K28Z012.datum107.translatedRoot
  t1 := Elkies28.K28Z012.datum108.translatedRoot
  t2 := Elkies28.K28Z012.datum109.translatedRoot
  exponent := Elkies28.K28Z012.datum107.exponent
  root0 := Elkies28.K28Z012.datum107.root
  root1 := Elkies28.K28Z012.datum108.root
  root2 := Elkies28.K28Z012.datum109.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143555)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59524, by decide⟩ ⟨59525, by decide⟩ ⟨59526, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143555) = [(59524, 2), (59525, 2), (59526, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum107 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum108 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum109 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum107 (mem297 Elkies28.K28Z012.datum107 hm0) ⟨59524, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum108 (mem297 Elkies28.K28Z012.datum108 hm1) ⟨59525, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum109 (mem297 Elkies28.K28Z012.datum109 hm2) ⟨59526, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143555

namespace Row143556
local instance : Fact (Nat.Prime 742943) := ⟨Elkies28.K28Z012.datum110.prime⟩
noncomputable def split : SplitData 742943 where
  t0 := Elkies28.K28Z012.datum110.translatedRoot
  t1 := Elkies28.K28Z012.datum111.translatedRoot
  t2 := Elkies28.K28Z012.datum112.translatedRoot
  exponent := Elkies28.K28Z012.datum110.exponent
  root0 := Elkies28.K28Z012.datum110.root
  root1 := Elkies28.K28Z012.datum111.root
  root2 := Elkies28.K28Z012.datum112.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143556)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59527, by decide⟩ ⟨59528, by decide⟩ ⟨59529, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143556) = [(59527, 2), (59528, 2), (59529, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum110 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum111 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum112 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum110 (mem297 Elkies28.K28Z012.datum110 hm0) ⟨59527, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum111 (mem297 Elkies28.K28Z012.datum111 hm1) ⟨59528, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum112 (mem297 Elkies28.K28Z012.datum112 hm2) ⟨59529, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143556

namespace Row143557
local instance : Fact (Nat.Prime 742991) := ⟨Elkies28.K28Z012.datum115.prime⟩
noncomputable def split : SplitData 742991 where
  t0 := Elkies28.K28Z012.datum115.translatedRoot
  t1 := Elkies28.K28Z012.datum116.translatedRoot
  t2 := Elkies28.K28Z012.datum117.translatedRoot
  exponent := Elkies28.K28Z012.datum115.exponent
  root0 := Elkies28.K28Z012.datum115.root
  root1 := Elkies28.K28Z012.datum116.root
  root2 := Elkies28.K28Z012.datum117.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143557)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59532, by decide⟩ ⟨59533, by decide⟩ ⟨59534, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143557) = [(59532, 2), (59533, 2), (59534, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum115 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum116 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum117 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum115 (mem297 Elkies28.K28Z012.datum115 hm0) ⟨59532, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum116 (mem297 Elkies28.K28Z012.datum116 hm1) ⟨59533, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum117 (mem297 Elkies28.K28Z012.datum117 hm2) ⟨59534, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143557

namespace Row143558
local instance : Fact (Nat.Prime 743047) := ⟨Elkies28.K28Z012.datum119.prime⟩
noncomputable def split : SplitData 743047 where
  t0 := Elkies28.K28Z012.datum119.translatedRoot
  t1 := Elkies28.K28Z012.datum120.translatedRoot
  t2 := Elkies28.K28Z012.datum121.translatedRoot
  exponent := Elkies28.K28Z012.datum119.exponent
  root0 := Elkies28.K28Z012.datum119.root
  root1 := Elkies28.K28Z012.datum120.root
  root2 := Elkies28.K28Z012.datum121.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143558)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59536, by decide⟩ ⟨59537, by decide⟩ ⟨59538, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143558) = [(59536, 2), (59537, 2), (59538, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum119 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum120 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum121 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum119 (mem297 Elkies28.K28Z012.datum119 hm0) ⟨59536, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum120 (mem297 Elkies28.K28Z012.datum120 hm1) ⟨59537, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum121 (mem297 Elkies28.K28Z012.datum121 hm2) ⟨59538, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143558

namespace Row143559
local instance : Fact (Nat.Prime 743069) := ⟨Elkies28.K28Z012.datum123.prime⟩
noncomputable def split : SplitData 743069 where
  t0 := Elkies28.K28Z012.datum123.translatedRoot
  t1 := Elkies28.K28Z012.datum124.translatedRoot
  t2 := Elkies28.K28Z012.datum125.translatedRoot
  exponent := Elkies28.K28Z012.datum123.exponent
  root0 := Elkies28.K28Z012.datum123.root
  root1 := Elkies28.K28Z012.datum124.root
  root2 := Elkies28.K28Z012.datum125.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143559)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59540, by decide⟩ ⟨59541, by decide⟩ ⟨59542, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143559) = [(59540, 2), (59541, 2), (59542, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum123 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum124 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum125 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum123 (mem297 Elkies28.K28Z012.datum123 hm0) ⟨59540, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum124 (mem297 Elkies28.K28Z012.datum124 hm1) ⟨59541, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum125 (mem297 Elkies28.K28Z012.datum125 hm2) ⟨59542, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143559

namespace Row143560
local instance : Fact (Nat.Prime 743129) := ⟨Elkies28.K28Z012.datum127.prime⟩
noncomputable def split : SplitData 743129 where
  t0 := Elkies28.K28Z012.datum127.translatedRoot
  t1 := Elkies28.K28Z012.datum128.translatedRoot
  t2 := Elkies28.K28Z012.datum129.translatedRoot
  exponent := Elkies28.K28Z012.datum127.exponent
  root0 := Elkies28.K28Z012.datum127.root
  root1 := Elkies28.K28Z012.datum128.root
  root2 := Elkies28.K28Z012.datum129.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143560)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59544, by decide⟩ ⟨59545, by decide⟩ ⟨59546, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143560) = [(59544, 2), (59545, 2), (59546, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum127 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum128 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum129 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum127 (mem297 Elkies28.K28Z012.datum127 hm0) ⟨59544, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum128 (mem297 Elkies28.K28Z012.datum128 hm1) ⟨59545, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum129 (mem297 Elkies28.K28Z012.datum129 hm2) ⟨59546, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143560

namespace Row143561
local instance : Fact (Nat.Prime 743131) := ⟨Elkies28.K28Z012.datum130.prime⟩
noncomputable def split : SplitData 743131 where
  t0 := Elkies28.K28Z012.datum130.translatedRoot
  t1 := Elkies28.K28Z012.datum131.translatedRoot
  t2 := Elkies28.K28Z012.datum132.translatedRoot
  exponent := Elkies28.K28Z012.datum130.exponent
  root0 := Elkies28.K28Z012.datum130.root
  root1 := Elkies28.K28Z012.datum131.root
  root2 := Elkies28.K28Z012.datum132.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143561)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59547, by decide⟩ ⟨59548, by decide⟩ ⟨59549, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143561) = [(59547, 2), (59548, 2), (59549, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum130 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum131 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum132 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum130 (mem297 Elkies28.K28Z012.datum130 hm0) ⟨59547, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum131 (mem297 Elkies28.K28Z012.datum131 hm1) ⟨59548, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum132 (mem297 Elkies28.K28Z012.datum132 hm2) ⟨59549, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143561

namespace Row143562
local instance : Fact (Nat.Prime 743137) := ⟨Elkies28.K28Z012.datum133.prime⟩
noncomputable def split : SplitData 743137 where
  t0 := Elkies28.K28Z012.datum133.translatedRoot
  t1 := Elkies28.K28Z012.datum134.translatedRoot
  t2 := Elkies28.K28Z012.datum135.translatedRoot
  exponent := Elkies28.K28Z012.datum133.exponent
  root0 := Elkies28.K28Z012.datum133.root
  root1 := Elkies28.K28Z012.datum134.root
  root2 := Elkies28.K28Z012.datum135.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143562)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59550, by decide⟩ ⟨59551, by decide⟩ ⟨59552, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143562) = [(59550, 2), (59551, 2), (59552, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum133 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum134 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum135 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum133 (mem297 Elkies28.K28Z012.datum133 hm0) ⟨59550, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum134 (mem297 Elkies28.K28Z012.datum134 hm1) ⟨59551, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum135 (mem297 Elkies28.K28Z012.datum135 hm2) ⟨59552, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143562

namespace Row143563
local instance : Fact (Nat.Prime 743177) := ⟨Elkies28.K28Z012.datum139.prime⟩
noncomputable def split : SplitData 743177 where
  t0 := Elkies28.K28Z012.datum139.translatedRoot
  t1 := Elkies28.K28Z012.datum140.translatedRoot
  t2 := Elkies28.K28Z012.datum141.translatedRoot
  exponent := Elkies28.K28Z012.datum139.exponent
  root0 := Elkies28.K28Z012.datum139.root
  root1 := Elkies28.K28Z012.datum140.root
  root2 := Elkies28.K28Z012.datum141.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143563)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59556, by decide⟩ ⟨59557, by decide⟩ ⟨59558, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143563) = [(59556, 2), (59557, 2), (59558, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum139 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum140 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum141 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum139 (mem297 Elkies28.K28Z012.datum139 hm0) ⟨59556, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum140 (mem297 Elkies28.K28Z012.datum140 hm1) ⟨59557, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum141 (mem297 Elkies28.K28Z012.datum141 hm2) ⟨59558, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143563

namespace Row143564
local instance : Fact (Nat.Prime 743251) := ⟨Elkies28.K28Z012.datum143.prime⟩
noncomputable def split : SplitData 743251 where
  t0 := Elkies28.K28Z012.datum143.translatedRoot
  t1 := Elkies28.K28Z012.datum144.translatedRoot
  t2 := Elkies28.K28Z012.datum145.translatedRoot
  exponent := Elkies28.K28Z012.datum143.exponent
  root0 := Elkies28.K28Z012.datum143.root
  root1 := Elkies28.K28Z012.datum144.root
  root2 := Elkies28.K28Z012.datum145.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143564)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59560, by decide⟩ ⟨59561, by decide⟩ ⟨59562, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143564) = [(59560, 2), (59561, 2), (59562, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum143 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum144 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum145 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum143 (mem297 Elkies28.K28Z012.datum143 hm0) ⟨59560, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum144 (mem297 Elkies28.K28Z012.datum144 hm1) ⟨59561, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum145 (mem297 Elkies28.K28Z012.datum145 hm2) ⟨59562, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143564

namespace Row143565
local instance : Fact (Nat.Prime 743333) := ⟨Elkies28.K28Z012.datum148.prime⟩
noncomputable def split : SplitData 743333 where
  t0 := Elkies28.K28Z012.datum148.translatedRoot
  t1 := Elkies28.K28Z012.datum149.translatedRoot
  t2 := Elkies28.K28Z012.datum150.translatedRoot
  exponent := Elkies28.K28Z012.datum148.exponent
  root0 := Elkies28.K28Z012.datum148.root
  root1 := Elkies28.K28Z012.datum149.root
  root2 := Elkies28.K28Z012.datum150.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143565)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59565, by decide⟩ ⟨59566, by decide⟩ ⟨59567, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143565) = [(59565, 2), (59566, 2), (59567, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum148 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum149 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum150 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum148 (mem297 Elkies28.K28Z012.datum148 hm0) ⟨59565, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum149 (mem297 Elkies28.K28Z012.datum149 hm1) ⟨59566, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum150 (mem297 Elkies28.K28Z012.datum150 hm2) ⟨59567, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143565

namespace Row143566
local instance : Fact (Nat.Prime 743447) := ⟨Elkies28.K28Z012.datum154.prime⟩
noncomputable def split : SplitData 743447 where
  t0 := Elkies28.K28Z012.datum154.translatedRoot
  t1 := Elkies28.K28Z012.datum155.translatedRoot
  t2 := Elkies28.K28Z012.datum156.translatedRoot
  exponent := Elkies28.K28Z012.datum154.exponent
  root0 := Elkies28.K28Z012.datum154.root
  root1 := Elkies28.K28Z012.datum155.root
  root2 := Elkies28.K28Z012.datum156.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143566)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59571, by decide⟩ ⟨59572, by decide⟩ ⟨59573, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143566) = [(59571, 2), (59572, 2), (59573, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum154 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum155 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum156 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum154 (mem297 Elkies28.K28Z012.datum154 hm0) ⟨59571, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum155 (mem297 Elkies28.K28Z012.datum155 hm1) ⟨59572, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum156 (mem297 Elkies28.K28Z012.datum156 hm2) ⟨59573, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143566

namespace Row143567
local instance : Fact (Nat.Prime 743507) := ⟨Elkies28.K28Z012.datum157.prime⟩
noncomputable def split : SplitData 743507 where
  t0 := Elkies28.K28Z012.datum157.translatedRoot
  t1 := Elkies28.K28Z012.datum158.translatedRoot
  t2 := Elkies28.K28Z012.datum159.translatedRoot
  exponent := Elkies28.K28Z012.datum157.exponent
  root0 := Elkies28.K28Z012.datum157.root
  root1 := Elkies28.K28Z012.datum158.root
  root2 := Elkies28.K28Z012.datum159.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143567)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59574, by decide⟩ ⟨59575, by decide⟩ ⟨59576, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143567) = [(59574, 2), (59575, 2), (59576, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum157 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum158 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum159 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum157 (mem297 Elkies28.K28Z012.datum157 hm0) ⟨59574, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum158 (mem297 Elkies28.K28Z012.datum158 hm1) ⟨59575, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum159 (mem297 Elkies28.K28Z012.datum159 hm2) ⟨59576, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143567

namespace Row143568
local instance : Fact (Nat.Prime 743669) := ⟨Elkies28.K28Z012.datum165.prime⟩
noncomputable def split : SplitData 743669 where
  t0 := Elkies28.K28Z012.datum165.translatedRoot
  t1 := Elkies28.K28Z012.datum166.translatedRoot
  t2 := Elkies28.K28Z012.datum167.translatedRoot
  exponent := Elkies28.K28Z012.datum165.exponent
  root0 := Elkies28.K28Z012.datum165.root
  root1 := Elkies28.K28Z012.datum166.root
  root2 := Elkies28.K28Z012.datum167.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143568)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59582, by decide⟩ ⟨59583, by decide⟩ ⟨59584, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143568) = [(59582, 2), (59583, 2), (59584, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum165 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum166 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum167 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum165 (mem297 Elkies28.K28Z012.datum165 hm0) ⟨59582, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum166 (mem297 Elkies28.K28Z012.datum166 hm1) ⟨59583, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum167 (mem297 Elkies28.K28Z012.datum167 hm2) ⟨59584, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143568

namespace Row143569
local instance : Fact (Nat.Prime 743791) := ⟨Elkies28.K28Z012.datum170.prime⟩
noncomputable def split : SplitData 743791 where
  t0 := Elkies28.K28Z012.datum170.translatedRoot
  t1 := Elkies28.K28Z012.datum171.translatedRoot
  t2 := Elkies28.K28Z012.datum172.translatedRoot
  exponent := Elkies28.K28Z012.datum170.exponent
  root0 := Elkies28.K28Z012.datum170.root
  root1 := Elkies28.K28Z012.datum171.root
  root2 := Elkies28.K28Z012.datum172.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143569)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59587, by decide⟩ ⟨59588, by decide⟩ ⟨59589, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143569) = [(59587, 2), (59588, 2), (59589, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum170 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum171 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum172 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum170 (mem297 Elkies28.K28Z012.datum170 hm0) ⟨59587, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum171 (mem297 Elkies28.K28Z012.datum171 hm1) ⟨59588, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum172 (mem297 Elkies28.K28Z012.datum172 hm2) ⟨59589, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143569

namespace Row143570
local instance : Fact (Nat.Prime 743881) := ⟨Elkies28.K28Z012.datum176.prime⟩
noncomputable def split : SplitData 743881 where
  t0 := Elkies28.K28Z012.datum176.translatedRoot
  t1 := Elkies28.K28Z012.datum177.translatedRoot
  t2 := Elkies28.K28Z012.datum178.translatedRoot
  exponent := Elkies28.K28Z012.datum176.exponent
  root0 := Elkies28.K28Z012.datum176.root
  root1 := Elkies28.K28Z012.datum177.root
  root2 := Elkies28.K28Z012.datum178.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143570)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59593, by decide⟩ ⟨59594, by decide⟩ ⟨59595, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143570) = [(59593, 2), (59594, 2), (59595, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum176 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum177 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum178 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum176 (mem297 Elkies28.K28Z012.datum176 hm0) ⟨59593, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum177 (mem297 Elkies28.K28Z012.datum177 hm1) ⟨59594, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum178 (mem297 Elkies28.K28Z012.datum178 hm2) ⟨59595, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143570

namespace Row143571
local instance : Fact (Nat.Prime 743921) := ⟨Elkies28.K28Z012.datum181.prime⟩
noncomputable def split : SplitData 743921 where
  t0 := Elkies28.K28Z012.datum181.translatedRoot
  t1 := Elkies28.K28Z012.datum182.translatedRoot
  t2 := Elkies28.K28Z012.datum183.translatedRoot
  exponent := Elkies28.K28Z012.datum181.exponent
  root0 := Elkies28.K28Z012.datum181.root
  root1 := Elkies28.K28Z012.datum182.root
  root2 := Elkies28.K28Z012.datum183.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143571)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59598, by decide⟩ ⟨59599, by decide⟩ ⟨59600, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143571) = [(59598, 2), (59599, 2), (59600, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum181 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum182 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum183 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum181 (mem297 Elkies28.K28Z012.datum181 hm0) ⟨59598, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum182 (mem297 Elkies28.K28Z012.datum182 hm1) ⟨59599, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum183 (mem298 Elkies28.K28Z012.datum183 hm2) ⟨59600, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143571

namespace Row143572
local instance : Fact (Nat.Prime 744083) := ⟨Elkies28.K28Z012.datum189.prime⟩
noncomputable def split : SplitData 744083 where
  t0 := Elkies28.K28Z012.datum189.translatedRoot
  t1 := Elkies28.K28Z012.datum190.translatedRoot
  t2 := Elkies28.K28Z012.datum191.translatedRoot
  exponent := Elkies28.K28Z012.datum189.exponent
  root0 := Elkies28.K28Z012.datum189.root
  root1 := Elkies28.K28Z012.datum190.root
  root2 := Elkies28.K28Z012.datum191.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143572)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59606, by decide⟩ ⟨59607, by decide⟩ ⟨59608, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143572) = [(59606, 2), (59607, 2), (59608, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum189 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum190 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum191 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum189 (mem298 Elkies28.K28Z012.datum189 hm0) ⟨59606, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum190 (mem298 Elkies28.K28Z012.datum190 hm1) ⟨59607, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum191 (mem298 Elkies28.K28Z012.datum191 hm2) ⟨59608, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143572

namespace Row143573
local instance : Fact (Nat.Prime 744137) := ⟨Elkies28.K28Z012.datum194.prime⟩
noncomputable def split : SplitData 744137 where
  t0 := Elkies28.K28Z012.datum194.translatedRoot
  t1 := Elkies28.K28Z012.datum195.translatedRoot
  t2 := Elkies28.K28Z012.datum196.translatedRoot
  exponent := Elkies28.K28Z012.datum194.exponent
  root0 := Elkies28.K28Z012.datum194.root
  root1 := Elkies28.K28Z012.datum195.root
  root2 := Elkies28.K28Z012.datum196.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143573)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59611, by decide⟩ ⟨59612, by decide⟩ ⟨59613, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143573) = [(59611, 2), (59612, 2), (59613, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum194 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum195 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum196 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum194 (mem298 Elkies28.K28Z012.datum194 hm0) ⟨59611, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum195 (mem298 Elkies28.K28Z012.datum195 hm1) ⟨59612, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum196 (mem298 Elkies28.K28Z012.datum196 hm2) ⟨59613, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143573

namespace Row143574
local instance : Fact (Nat.Prime 744199) := ⟨Elkies28.K28Z012.datum197.prime⟩
noncomputable def split : SplitData 744199 where
  t0 := Elkies28.K28Z012.datum197.translatedRoot
  t1 := Elkies28.K28Z012.datum198.translatedRoot
  t2 := Elkies28.K28Z012.datum199.translatedRoot
  exponent := Elkies28.K28Z012.datum197.exponent
  root0 := Elkies28.K28Z012.datum197.root
  root1 := Elkies28.K28Z012.datum198.root
  root2 := Elkies28.K28Z012.datum199.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143574)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59614, by decide⟩ ⟨59615, by decide⟩ ⟨59616, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143574) = [(59614, 2), (59615, 2), (59616, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum197 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum198 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum199 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum197 (mem298 Elkies28.K28Z012.datum197 hm0) ⟨59614, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum198 (mem298 Elkies28.K28Z012.datum198 hm1) ⟨59615, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum199 (mem298 Elkies28.K28Z012.datum199 hm2) ⟨59616, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143574

namespace Row143575
local instance : Fact (Nat.Prime 744221) := ⟨Elkies28.K28Z012.datum200.prime⟩
noncomputable def split : SplitData 744221 where
  t0 := Elkies28.K28Z012.datum200.translatedRoot
  t1 := Elkies28.K28Z012.datum201.translatedRoot
  t2 := Elkies28.K28Z012.datum202.translatedRoot
  exponent := Elkies28.K28Z012.datum200.exponent
  root0 := Elkies28.K28Z012.datum200.root
  root1 := Elkies28.K28Z012.datum201.root
  root2 := Elkies28.K28Z012.datum202.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143575)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59617, by decide⟩ ⟨59618, by decide⟩ ⟨59619, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143575) = [(59617, 2), (59618, 2), (59619, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum200 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum201 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum202 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum200 (mem298 Elkies28.K28Z012.datum200 hm0) ⟨59617, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum201 (mem298 Elkies28.K28Z012.datum201 hm1) ⟨59618, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum202 (mem298 Elkies28.K28Z012.datum202 hm2) ⟨59619, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143575

namespace Row143576
local instance : Fact (Nat.Prime 744253) := ⟨Elkies28.K28Z012.datum205.prime⟩
noncomputable def split : SplitData 744253 where
  t0 := Elkies28.K28Z012.datum205.translatedRoot
  t1 := Elkies28.K28Z012.datum206.translatedRoot
  t2 := Elkies28.K28Z012.datum207.translatedRoot
  exponent := Elkies28.K28Z012.datum205.exponent
  root0 := Elkies28.K28Z012.datum205.root
  root1 := Elkies28.K28Z012.datum206.root
  root2 := Elkies28.K28Z012.datum207.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143576)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59622, by decide⟩ ⟨59623, by decide⟩ ⟨59624, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143576) = [(59622, 2), (59623, 2), (59624, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum205 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum206 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum207 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum205 (mem298 Elkies28.K28Z012.datum205 hm0) ⟨59622, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum206 (mem298 Elkies28.K28Z012.datum206 hm1) ⟨59623, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum207 (mem298 Elkies28.K28Z012.datum207 hm2) ⟨59624, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143576

namespace Row143577
local instance : Fact (Nat.Prime 744503) := ⟨Elkies28.K28Z012.datum213.prime⟩
noncomputable def split : SplitData 744503 where
  t0 := Elkies28.K28Z012.datum213.translatedRoot
  t1 := Elkies28.K28Z012.datum214.translatedRoot
  t2 := Elkies28.K28Z012.datum215.translatedRoot
  exponent := Elkies28.K28Z012.datum213.exponent
  root0 := Elkies28.K28Z012.datum213.root
  root1 := Elkies28.K28Z012.datum214.root
  root2 := Elkies28.K28Z012.datum215.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143577)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59630, by decide⟩ ⟨59631, by decide⟩ ⟨59632, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143577) = [(59630, 2), (59631, 2), (59632, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum213 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum214 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum215 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum213 (mem298 Elkies28.K28Z012.datum213 hm0) ⟨59630, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum214 (mem298 Elkies28.K28Z012.datum214 hm1) ⟨59631, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum215 (mem298 Elkies28.K28Z012.datum215 hm2) ⟨59632, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143577

namespace Row143578
local instance : Fact (Nat.Prime 744547) := ⟨Elkies28.K28Z012.datum217.prime⟩
noncomputable def split : SplitData 744547 where
  t0 := Elkies28.K28Z012.datum217.translatedRoot
  t1 := Elkies28.K28Z012.datum218.translatedRoot
  t2 := Elkies28.K28Z012.datum219.translatedRoot
  exponent := Elkies28.K28Z012.datum217.exponent
  root0 := Elkies28.K28Z012.datum217.root
  root1 := Elkies28.K28Z012.datum218.root
  root2 := Elkies28.K28Z012.datum219.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143578)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59634, by decide⟩ ⟨59635, by decide⟩ ⟨59636, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143578) = [(59634, 2), (59635, 2), (59636, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum217 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum218 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum219 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum217 (mem298 Elkies28.K28Z012.datum217 hm0) ⟨59634, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum218 (mem298 Elkies28.K28Z012.datum218 hm1) ⟨59635, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum219 (mem298 Elkies28.K28Z012.datum219 hm2) ⟨59636, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143578

namespace Row143579
local instance : Fact (Nat.Prime 744661) := ⟨Elkies28.K28Z012.datum224.prime⟩
noncomputable def split : SplitData 744661 where
  t0 := Elkies28.K28Z012.datum224.translatedRoot
  t1 := Elkies28.K28Z012.datum225.translatedRoot
  t2 := Elkies28.K28Z012.datum226.translatedRoot
  exponent := Elkies28.K28Z012.datum224.exponent
  root0 := Elkies28.K28Z012.datum224.root
  root1 := Elkies28.K28Z012.datum225.root
  root2 := Elkies28.K28Z012.datum226.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143579)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59641, by decide⟩ ⟨59642, by decide⟩ ⟨59643, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143579) = [(59641, 2), (59642, 2), (59643, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum224 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum225 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum226 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum224 (mem298 Elkies28.K28Z012.datum224 hm0) ⟨59641, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum225 (mem298 Elkies28.K28Z012.datum225 hm1) ⟨59642, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum226 (mem298 Elkies28.K28Z012.datum226 hm2) ⟨59643, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143579

namespace Row143580
local instance : Fact (Nat.Prime 744767) := ⟨Elkies28.K28Z012.datum230.prime⟩
noncomputable def split : SplitData 744767 where
  t0 := Elkies28.K28Z012.datum230.translatedRoot
  t1 := Elkies28.K28Z012.datum231.translatedRoot
  t2 := Elkies28.K28Z012.datum232.translatedRoot
  exponent := Elkies28.K28Z012.datum230.exponent
  root0 := Elkies28.K28Z012.datum230.root
  root1 := Elkies28.K28Z012.datum231.root
  root2 := Elkies28.K28Z012.datum232.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143580)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59647, by decide⟩ ⟨59648, by decide⟩ ⟨59649, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143580) = [(59647, 2), (59648, 2), (59649, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum230 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum231 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum232 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum230 (mem298 Elkies28.K28Z012.datum230 hm0) ⟨59647, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum231 (mem298 Elkies28.K28Z012.datum231 hm1) ⟨59648, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum232 (mem298 Elkies28.K28Z012.datum232 hm2) ⟨59649, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143580

namespace Row143581
local instance : Fact (Nat.Prime 744941) := ⟨Elkies28.K28Z012.datum241.prime⟩
noncomputable def split : SplitData 744941 where
  t0 := Elkies28.K28Z012.datum241.translatedRoot
  t1 := Elkies28.K28Z012.datum242.translatedRoot
  t2 := Elkies28.K28Z012.datum243.translatedRoot
  exponent := Elkies28.K28Z012.datum241.exponent
  root0 := Elkies28.K28Z012.datum241.root
  root1 := Elkies28.K28Z012.datum242.root
  root2 := Elkies28.K28Z012.datum243.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143581)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59658, by decide⟩ ⟨59659, by decide⟩ ⟨59660, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143581) = [(59658, 2), (59659, 2), (59660, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum241 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum242 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum243 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum241 (mem298 Elkies28.K28Z012.datum241 hm0) ⟨59658, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum242 (mem298 Elkies28.K28Z012.datum242 hm1) ⟨59659, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum243 (mem298 Elkies28.K28Z012.datum243 hm2) ⟨59660, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143581

namespace Row143582
local instance : Fact (Nat.Prime 744959) := ⟨Elkies28.K28Z012.datum244.prime⟩
noncomputable def split : SplitData 744959 where
  t0 := Elkies28.K28Z012.datum244.translatedRoot
  t1 := Elkies28.K28Z012.datum245.translatedRoot
  t2 := Elkies28.K28Z012.datum246.translatedRoot
  exponent := Elkies28.K28Z012.datum244.exponent
  root0 := Elkies28.K28Z012.datum244.root
  root1 := Elkies28.K28Z012.datum245.root
  root2 := Elkies28.K28Z012.datum246.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143582)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59661, by decide⟩ ⟨59662, by decide⟩ ⟨59663, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143582) = [(59661, 2), (59662, 2), (59663, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum244 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum245 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum246 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum244 (mem298 Elkies28.K28Z012.datum244 hm0) ⟨59661, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum245 (mem298 Elkies28.K28Z012.datum245 hm1) ⟨59662, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum246 (mem298 Elkies28.K28Z012.datum246 hm2) ⟨59663, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143582

namespace Row143583
local instance : Fact (Nat.Prime 745001) := ⟨Elkies28.K28Z012.datum247.prime⟩
noncomputable def split : SplitData 745001 where
  t0 := Elkies28.K28Z012.datum247.translatedRoot
  t1 := Elkies28.K28Z012.datum248.translatedRoot
  t2 := Elkies28.K28Z012.datum249.translatedRoot
  exponent := Elkies28.K28Z012.datum247.exponent
  root0 := Elkies28.K28Z012.datum247.root
  root1 := Elkies28.K28Z012.datum248.root
  root2 := Elkies28.K28Z012.datum249.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143583)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59664, by decide⟩ ⟨59665, by decide⟩ ⟨59666, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143583) = [(59664, 2), (59665, 2), (59666, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum247 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum248 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum249 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum247 (mem298 Elkies28.K28Z012.datum247 hm0) ⟨59664, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum248 (mem298 Elkies28.K28Z012.datum248 hm1) ⟨59665, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum249 (mem298 Elkies28.K28Z012.datum249 hm2) ⟨59666, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143583

namespace Row143584
local instance : Fact (Nat.Prime 745033) := ⟨Elkies28.K28Z012.datum252.prime⟩
noncomputable def split : SplitData 745033 where
  t0 := Elkies28.K28Z012.datum252.translatedRoot
  t1 := Elkies28.K28Z012.datum253.translatedRoot
  t2 := Elkies28.K28Z012.datum254.translatedRoot
  exponent := Elkies28.K28Z012.datum252.exponent
  root0 := Elkies28.K28Z012.datum252.root
  root1 := Elkies28.K28Z012.datum253.root
  root2 := Elkies28.K28Z012.datum254.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143584)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59669, by decide⟩ ⟨59670, by decide⟩ ⟨59671, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143584) = [(59669, 2), (59670, 2), (59671, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum252 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum253 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum254 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum252 (mem298 Elkies28.K28Z012.datum252 hm0) ⟨59669, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum253 (mem298 Elkies28.K28Z012.datum253 hm1) ⟨59670, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum254 (mem298 Elkies28.K28Z012.datum254 hm2) ⟨59671, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143584

namespace Row143585
local instance : Fact (Nat.Prime 745201) := ⟨Elkies28.K28Z012.datum262.prime⟩
noncomputable def split : SplitData 745201 where
  t0 := Elkies28.K28Z012.datum262.translatedRoot
  t1 := Elkies28.K28Z012.datum263.translatedRoot
  t2 := Elkies28.K28Z012.datum264.translatedRoot
  exponent := Elkies28.K28Z012.datum262.exponent
  root0 := Elkies28.K28Z012.datum262.root
  root1 := Elkies28.K28Z012.datum263.root
  root2 := Elkies28.K28Z012.datum264.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143585)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59679, by decide⟩ ⟨59680, by decide⟩ ⟨59681, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143585) = [(59679, 2), (59680, 2), (59681, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum262 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum263 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum264 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum262 (mem298 Elkies28.K28Z012.datum262 hm0) ⟨59679, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum263 (mem298 Elkies28.K28Z012.datum263 hm1) ⟨59680, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum264 (mem298 Elkies28.K28Z012.datum264 hm2) ⟨59681, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143585

namespace Row143586
local instance : Fact (Nat.Prime 745357) := ⟨Elkies28.K28Z012.datum271.prime⟩
noncomputable def split : SplitData 745357 where
  t0 := Elkies28.K28Z012.datum271.translatedRoot
  t1 := Elkies28.K28Z012.datum272.translatedRoot
  t2 := Elkies28.K28Z012.datum273.translatedRoot
  exponent := Elkies28.K28Z012.datum271.exponent
  root0 := Elkies28.K28Z012.datum271.root
  root1 := Elkies28.K28Z012.datum272.root
  root2 := Elkies28.K28Z012.datum273.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143586)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59688, by decide⟩ ⟨59689, by decide⟩ ⟨59690, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143586) = [(59688, 2), (59689, 2), (59690, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum271 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum272 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum273 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum271 (mem298 Elkies28.K28Z012.datum271 hm0) ⟨59688, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum272 (mem298 Elkies28.K28Z012.datum272 hm1) ⟨59689, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum273 (mem298 Elkies28.K28Z012.datum273 hm2) ⟨59690, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143586

namespace Row143587
local instance : Fact (Nat.Prime 745397) := ⟨Elkies28.K28Z012.datum276.prime⟩
noncomputable def split : SplitData 745397 where
  t0 := Elkies28.K28Z012.datum276.translatedRoot
  t1 := Elkies28.K28Z012.datum277.translatedRoot
  t2 := Elkies28.K28Z012.datum278.translatedRoot
  exponent := Elkies28.K28Z012.datum276.exponent
  root0 := Elkies28.K28Z012.datum276.root
  root1 := Elkies28.K28Z012.datum277.root
  root2 := Elkies28.K28Z012.datum278.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143587)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59693, by decide⟩ ⟨59694, by decide⟩ ⟨59695, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143587) = [(59693, 2), (59694, 2), (59695, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum276 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum277 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum278 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum276 (mem298 Elkies28.K28Z012.datum276 hm0) ⟨59693, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum277 (mem298 Elkies28.K28Z012.datum277 hm1) ⟨59694, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum278 (mem298 Elkies28.K28Z012.datum278 hm2) ⟨59695, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143587

namespace Row143588
local instance : Fact (Nat.Prime 745517) := ⟨Elkies28.K28Z012.datum281.prime⟩
noncomputable def split : SplitData 745517 where
  t0 := Elkies28.K28Z012.datum281.translatedRoot
  t1 := Elkies28.K28Z012.datum282.translatedRoot
  t2 := Elkies28.K28Z012.datum283.translatedRoot
  exponent := Elkies28.K28Z012.datum281.exponent
  root0 := Elkies28.K28Z012.datum281.root
  root1 := Elkies28.K28Z012.datum282.root
  root2 := Elkies28.K28Z012.datum283.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143588)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59698, by decide⟩ ⟨59699, by decide⟩ ⟨59700, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143588) = [(59698, 2), (59699, 2), (59700, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum281 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum282 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum283 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum281 (mem298 Elkies28.K28Z012.datum281 hm0) ⟨59698, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum282 (mem298 Elkies28.K28Z012.datum282 hm1) ⟨59699, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum283 (mem298 Elkies28.K28Z012.datum283 hm2) ⟨59700, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143588

namespace Row143589
local instance : Fact (Nat.Prime 745697) := ⟨Elkies28.K28Z012.datum288.prime⟩
noncomputable def split : SplitData 745697 where
  t0 := Elkies28.K28Z012.datum288.translatedRoot
  t1 := Elkies28.K28Z012.datum289.translatedRoot
  t2 := Elkies28.K28Z012.datum290.translatedRoot
  exponent := Elkies28.K28Z012.datum288.exponent
  root0 := Elkies28.K28Z012.datum288.root
  root1 := Elkies28.K28Z012.datum289.root
  root2 := Elkies28.K28Z012.datum290.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143589)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59705, by decide⟩ ⟨59706, by decide⟩ ⟨59707, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143589) = [(59705, 2), (59706, 2), (59707, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum288 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum289 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum290 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum288 (mem298 Elkies28.K28Z012.datum288 hm0) ⟨59705, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum289 (mem298 Elkies28.K28Z012.datum289 hm1) ⟨59706, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum290 (mem298 Elkies28.K28Z012.datum290 hm2) ⟨59707, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143589

namespace Row143590
local instance : Fact (Nat.Prime 745733) := ⟨Elkies28.K28Z012.datum293.prime⟩
noncomputable def split : SplitData 745733 where
  t0 := Elkies28.K28Z012.datum293.translatedRoot
  t1 := Elkies28.K28Z012.datum294.translatedRoot
  t2 := Elkies28.K28Z012.datum295.translatedRoot
  exponent := Elkies28.K28Z012.datum293.exponent
  root0 := Elkies28.K28Z012.datum293.root
  root1 := Elkies28.K28Z012.datum294.root
  root2 := Elkies28.K28Z012.datum295.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143590)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59710, by decide⟩ ⟨59711, by decide⟩ ⟨59712, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143590) = [(59710, 2), (59711, 2), (59712, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum293 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum294 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum295 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum293 (mem298 Elkies28.K28Z012.datum293 hm0) ⟨59710, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum294 (mem298 Elkies28.K28Z012.datum294 hm1) ⟨59711, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum295 (mem298 Elkies28.K28Z012.datum295 hm2) ⟨59712, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143590

namespace Row143591
local instance : Fact (Nat.Prime 745753) := ⟨Elkies28.K28Z012.datum298.prime⟩
noncomputable def split : SplitData 745753 where
  t0 := Elkies28.K28Z012.datum298.translatedRoot
  t1 := Elkies28.K28Z012.datum299.translatedRoot
  t2 := Elkies28.K28Z012.datum300.translatedRoot
  exponent := Elkies28.K28Z012.datum298.exponent
  root0 := Elkies28.K28Z012.datum298.root
  root1 := Elkies28.K28Z012.datum299.root
  root2 := Elkies28.K28Z012.datum300.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143591)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59715, by decide⟩ ⟨59716, by decide⟩ ⟨59717, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143591) = [(59715, 2), (59716, 2), (59717, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum298 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum299 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum300 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum298 (mem298 Elkies28.K28Z012.datum298 hm0) ⟨59715, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum299 (mem298 Elkies28.K28Z012.datum299 hm1) ⟨59716, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum300 (mem298 Elkies28.K28Z012.datum300 hm2) ⟨59717, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143591

namespace Row143592
local instance : Fact (Nat.Prime 745859) := ⟨Elkies28.K28Z012.datum302.prime⟩
noncomputable def split : SplitData 745859 where
  t0 := Elkies28.K28Z012.datum302.translatedRoot
  t1 := Elkies28.K28Z012.datum303.translatedRoot
  t2 := Elkies28.K28Z012.datum304.translatedRoot
  exponent := Elkies28.K28Z012.datum302.exponent
  root0 := Elkies28.K28Z012.datum302.root
  root1 := Elkies28.K28Z012.datum303.root
  root2 := Elkies28.K28Z012.datum304.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143592)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59719, by decide⟩ ⟨59720, by decide⟩ ⟨59721, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143592) = [(59719, 2), (59720, 2), (59721, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum302 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum303 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum304 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum302 (mem298 Elkies28.K28Z012.datum302 hm0) ⟨59719, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum303 (mem298 Elkies28.K28Z012.datum303 hm1) ⟨59720, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum304 (mem298 Elkies28.K28Z012.datum304 hm2) ⟨59721, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143592

namespace Row143593
local instance : Fact (Nat.Prime 745873) := ⟨Elkies28.K28Z012.datum305.prime⟩
noncomputable def split : SplitData 745873 where
  t0 := Elkies28.K28Z012.datum305.translatedRoot
  t1 := Elkies28.K28Z012.datum306.translatedRoot
  t2 := Elkies28.K28Z012.datum307.translatedRoot
  exponent := Elkies28.K28Z012.datum305.exponent
  root0 := Elkies28.K28Z012.datum305.root
  root1 := Elkies28.K28Z012.datum306.root
  root2 := Elkies28.K28Z012.datum307.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143593)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59722, by decide⟩ ⟨59723, by decide⟩ ⟨59724, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143593) = [(59722, 2), (59723, 2), (59724, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum305 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum306 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum307 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum305 (mem298 Elkies28.K28Z012.datum305 hm0) ⟨59722, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum306 (mem298 Elkies28.K28Z012.datum306 hm1) ⟨59723, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum307 (mem298 Elkies28.K28Z012.datum307 hm2) ⟨59724, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143593

namespace Row143594
local instance : Fact (Nat.Prime 746167) := ⟨Elkies28.K28Z012.datum321.prime⟩
noncomputable def split : SplitData 746167 where
  t0 := Elkies28.K28Z012.datum321.translatedRoot
  t1 := Elkies28.K28Z012.datum322.translatedRoot
  t2 := Elkies28.K28Z012.datum323.translatedRoot
  exponent := Elkies28.K28Z012.datum321.exponent
  root0 := Elkies28.K28Z012.datum321.root
  root1 := Elkies28.K28Z012.datum322.root
  root2 := Elkies28.K28Z012.datum323.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143594)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59738, by decide⟩ ⟨59739, by decide⟩ ⟨59740, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143594) = [(59738, 2), (59739, 2), (59740, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum321 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum322 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum323 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum321 (mem298 Elkies28.K28Z012.datum321 hm0) ⟨59738, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum322 (mem298 Elkies28.K28Z012.datum322 hm1) ⟨59739, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum323 (mem298 Elkies28.K28Z012.datum323 hm2) ⟨59740, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143594

namespace Row143595
local instance : Fact (Nat.Prime 746231) := ⟨Elkies28.K28Z012.datum330.prime⟩
noncomputable def split : SplitData 746231 where
  t0 := Elkies28.K28Z012.datum330.translatedRoot
  t1 := Elkies28.K28Z012.datum331.translatedRoot
  t2 := Elkies28.K28Z012.datum332.translatedRoot
  exponent := Elkies28.K28Z012.datum330.exponent
  root0 := Elkies28.K28Z012.datum330.root
  root1 := Elkies28.K28Z012.datum331.root
  root2 := Elkies28.K28Z012.datum332.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143595)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59747, by decide⟩ ⟨59748, by decide⟩ ⟨59749, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143595) = [(59747, 2), (59748, 2), (59749, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum330 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum331 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum332 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum330 (mem298 Elkies28.K28Z012.datum330 hm0) ⟨59747, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum331 (mem298 Elkies28.K28Z012.datum331 hm1) ⟨59748, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum332 (mem298 Elkies28.K28Z012.datum332 hm2) ⟨59749, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143595

namespace Row143596
local instance : Fact (Nat.Prime 746329) := ⟨Elkies28.K28Z012.datum337.prime⟩
noncomputable def split : SplitData 746329 where
  t0 := Elkies28.K28Z012.datum337.translatedRoot
  t1 := Elkies28.K28Z012.datum338.translatedRoot
  t2 := Elkies28.K28Z012.datum339.translatedRoot
  exponent := Elkies28.K28Z012.datum337.exponent
  root0 := Elkies28.K28Z012.datum337.root
  root1 := Elkies28.K28Z012.datum338.root
  root2 := Elkies28.K28Z012.datum339.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143596)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59754, by decide⟩ ⟨59755, by decide⟩ ⟨59756, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143596) = [(59754, 2), (59755, 2), (59756, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum337 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum338 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum339 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum337 (mem298 Elkies28.K28Z012.datum337 hm0) ⟨59754, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum338 (mem298 Elkies28.K28Z012.datum338 hm1) ⟨59755, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum339 (mem298 Elkies28.K28Z012.datum339 hm2) ⟨59756, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143596

namespace Row143597
local instance : Fact (Nat.Prime 746411) := ⟨Elkies28.K28Z012.datum342.prime⟩
noncomputable def split : SplitData 746411 where
  t0 := Elkies28.K28Z012.datum342.translatedRoot
  t1 := Elkies28.K28Z012.datum343.translatedRoot
  t2 := Elkies28.K28Z012.datum344.translatedRoot
  exponent := Elkies28.K28Z012.datum342.exponent
  root0 := Elkies28.K28Z012.datum342.root
  root1 := Elkies28.K28Z012.datum343.root
  root2 := Elkies28.K28Z012.datum344.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143597)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59759, by decide⟩ ⟨59760, by decide⟩ ⟨59761, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143597) = [(59759, 2), (59760, 2), (59761, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum342 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum343 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum344 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum342 (mem298 Elkies28.K28Z012.datum342 hm0) ⟨59759, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum343 (mem298 Elkies28.K28Z012.datum343 hm1) ⟨59760, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum344 (mem298 Elkies28.K28Z012.datum344 hm2) ⟨59761, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143597

namespace Row143598
local instance : Fact (Nat.Prime 746429) := ⟨Elkies28.K28Z012.datum346.prime⟩
noncomputable def split : SplitData 746429 where
  t0 := Elkies28.K28Z012.datum346.translatedRoot
  t1 := Elkies28.K28Z012.datum347.translatedRoot
  t2 := Elkies28.K28Z012.datum348.translatedRoot
  exponent := Elkies28.K28Z012.datum346.exponent
  root0 := Elkies28.K28Z012.datum346.root
  root1 := Elkies28.K28Z012.datum347.root
  root2 := Elkies28.K28Z012.datum348.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143598)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59763, by decide⟩ ⟨59764, by decide⟩ ⟨59765, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143598) = [(59763, 2), (59764, 2), (59765, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum346 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum347 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum348 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum346 (mem298 Elkies28.K28Z012.datum346 hm0) ⟨59763, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum347 (mem298 Elkies28.K28Z012.datum347 hm1) ⟨59764, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum348 (mem298 Elkies28.K28Z012.datum348 hm2) ⟨59765, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143598

namespace Row143599
local instance : Fact (Nat.Prime 746483) := ⟨Elkies28.K28Z012.datum351.prime⟩
noncomputable def split : SplitData 746483 where
  t0 := Elkies28.K28Z012.datum351.translatedRoot
  t1 := Elkies28.K28Z012.datum352.translatedRoot
  t2 := Elkies28.K28Z012.datum353.translatedRoot
  exponent := Elkies28.K28Z012.datum351.exponent
  root0 := Elkies28.K28Z012.datum351.root
  root1 := Elkies28.K28Z012.datum352.root
  root2 := Elkies28.K28Z012.datum353.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143599)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59768, by decide⟩ ⟨59769, by decide⟩ ⟨59770, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143599) = [(59768, 2), (59769, 2), (59770, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum351 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum352 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum353 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum351 (mem298 Elkies28.K28Z012.datum351 hm0) ⟨59768, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum352 (mem298 Elkies28.K28Z012.datum352 hm1) ⟨59769, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum353 (mem298 Elkies28.K28Z012.datum353 hm2) ⟨59770, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143599

namespace Row143600
local instance : Fact (Nat.Prime 746507) := ⟨Elkies28.K28Z012.datum355.prime⟩
noncomputable def split : SplitData 746507 where
  t0 := Elkies28.K28Z012.datum355.translatedRoot
  t1 := Elkies28.K28Z012.datum356.translatedRoot
  t2 := Elkies28.K28Z012.datum357.translatedRoot
  exponent := Elkies28.K28Z012.datum355.exponent
  root0 := Elkies28.K28Z012.datum355.root
  root1 := Elkies28.K28Z012.datum356.root
  root2 := Elkies28.K28Z012.datum357.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143600)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59772, by decide⟩ ⟨59773, by decide⟩ ⟨59774, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143600) = [(59772, 2), (59773, 2), (59774, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum355 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum356 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum357 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum355 (mem298 Elkies28.K28Z012.datum355 hm0) ⟨59772, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum356 (mem298 Elkies28.K28Z012.datum356 hm1) ⟨59773, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum357 (mem298 Elkies28.K28Z012.datum357 hm2) ⟨59774, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143600

namespace Row143601
local instance : Fact (Nat.Prime 746563) := ⟨Elkies28.K28Z012.datum362.prime⟩
noncomputable def split : SplitData 746563 where
  t0 := Elkies28.K28Z012.datum362.translatedRoot
  t1 := Elkies28.K28Z012.datum363.translatedRoot
  t2 := Elkies28.K28Z012.datum364.translatedRoot
  exponent := Elkies28.K28Z012.datum362.exponent
  root0 := Elkies28.K28Z012.datum362.root
  root1 := Elkies28.K28Z012.datum363.root
  root2 := Elkies28.K28Z012.datum364.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143601)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59779, by decide⟩ ⟨59780, by decide⟩ ⟨59781, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143601) = [(59779, 2), (59780, 2), (59781, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum362 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum363 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum364 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum362 (mem298 Elkies28.K28Z012.datum362 hm0) ⟨59779, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum363 (mem298 Elkies28.K28Z012.datum363 hm1) ⟨59780, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum364 (mem298 Elkies28.K28Z012.datum364 hm2) ⟨59781, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143601

namespace Row143602
local instance : Fact (Nat.Prime 746747) := ⟨Elkies28.K28Z012.datum371.prime⟩
noncomputable def split : SplitData 746747 where
  t0 := Elkies28.K28Z012.datum371.translatedRoot
  t1 := Elkies28.K28Z012.datum372.translatedRoot
  t2 := Elkies28.K28Z012.datum373.translatedRoot
  exponent := Elkies28.K28Z012.datum371.exponent
  root0 := Elkies28.K28Z012.datum371.root
  root1 := Elkies28.K28Z012.datum372.root
  root2 := Elkies28.K28Z012.datum373.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143602)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59788, by decide⟩ ⟨59789, by decide⟩ ⟨59790, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143602) = [(59788, 2), (59789, 2), (59790, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum371 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum372 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum373 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum371 (mem298 Elkies28.K28Z012.datum371 hm0) ⟨59788, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum372 (mem298 Elkies28.K28Z012.datum372 hm1) ⟨59789, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum373 (mem298 Elkies28.K28Z012.datum373 hm2) ⟨59790, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143602

namespace Row143603
local instance : Fact (Nat.Prime 746749) := ⟨Elkies28.K28Z012.datum374.prime⟩
noncomputable def split : SplitData 746749 where
  t0 := Elkies28.K28Z012.datum374.translatedRoot
  t1 := Elkies28.K28Z012.datum375.translatedRoot
  t2 := Elkies28.K28Z012.datum376.translatedRoot
  exponent := Elkies28.K28Z012.datum374.exponent
  root0 := Elkies28.K28Z012.datum374.root
  root1 := Elkies28.K28Z012.datum375.root
  root2 := Elkies28.K28Z012.datum376.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143603)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59791, by decide⟩ ⟨59792, by decide⟩ ⟨59793, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143603) = [(59791, 2), (59792, 2), (59793, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum374 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum375 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum376 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum374 (mem298 Elkies28.K28Z012.datum374 hm0) ⟨59791, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum375 (mem298 Elkies28.K28Z012.datum375 hm1) ⟨59792, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum376 (mem298 Elkies28.K28Z012.datum376 hm2) ⟨59793, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143603

namespace Row143604
local instance : Fact (Nat.Prime 746797) := ⟨Elkies28.K28Z012.datum378.prime⟩
noncomputable def split : SplitData 746797 where
  t0 := Elkies28.K28Z012.datum378.translatedRoot
  t1 := Elkies28.K28Z012.datum379.translatedRoot
  t2 := Elkies28.K28Z012.datum380.translatedRoot
  exponent := Elkies28.K28Z012.datum378.exponent
  root0 := Elkies28.K28Z012.datum378.root
  root1 := Elkies28.K28Z012.datum379.root
  root2 := Elkies28.K28Z012.datum380.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143604)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59795, by decide⟩ ⟨59796, by decide⟩ ⟨59797, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143604) = [(59795, 2), (59796, 2), (59797, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum378 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum379 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum380 ∈ Elkies28.K28C298.rawData := by simp [Elkies28.K28C298.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum378 (mem298 Elkies28.K28Z012.datum378 hm0) ⟨59795, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum379 (mem298 Elkies28.K28Z012.datum379 hm1) ⟨59796, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum380 (mem298 Elkies28.K28Z012.datum380 hm2) ⟨59797, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143604

namespace Row143605
local instance : Fact (Nat.Prime 746869) := ⟨Elkies28.K28Z012.datum384.prime⟩
noncomputable def split : SplitData 746869 where
  t0 := Elkies28.K28Z012.datum384.translatedRoot
  t1 := Elkies28.K28Z012.datum385.translatedRoot
  t2 := Elkies28.K28Z012.datum386.translatedRoot
  exponent := Elkies28.K28Z012.datum384.exponent
  root0 := Elkies28.K28Z012.datum384.root
  root1 := Elkies28.K28Z012.datum385.root
  root2 := Elkies28.K28Z012.datum386.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143605)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59801, by decide⟩ ⟨59802, by decide⟩ ⟨59803, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143605) = [(59801, 2), (59802, 2), (59803, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum384 ∈ Elkies28.K28C299.rawData := by simp [Elkies28.K28C299.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum385 ∈ Elkies28.K28C299.rawData := by simp [Elkies28.K28C299.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum386 ∈ Elkies28.K28C299.rawData := by simp [Elkies28.K28C299.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum384 (mem299 Elkies28.K28Z012.datum384 hm0) ⟨59801, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum385 (mem299 Elkies28.K28Z012.datum385 hm1) ⟨59802, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum386 (mem299 Elkies28.K28Z012.datum386 hm2) ⟨59803, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143605

namespace Row143606
local instance : Fact (Nat.Prime 746989) := ⟨Elkies28.K28Z012.datum393.prime⟩
noncomputable def split : SplitData 746989 where
  t0 := Elkies28.K28Z012.datum393.translatedRoot
  t1 := Elkies28.K28Z012.datum394.translatedRoot
  t2 := Elkies28.K28Z012.datum395.translatedRoot
  exponent := Elkies28.K28Z012.datum393.exponent
  root0 := Elkies28.K28Z012.datum393.root
  root1 := Elkies28.K28Z012.datum394.root
  root2 := Elkies28.K28Z012.datum395.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143606)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59810, by decide⟩ ⟨59811, by decide⟩ ⟨59812, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143606) = [(59810, 2), (59811, 2), (59812, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum393 ∈ Elkies28.K28C299.rawData := by simp [Elkies28.K28C299.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum394 ∈ Elkies28.K28C299.rawData := by simp [Elkies28.K28C299.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum395 ∈ Elkies28.K28C299.rawData := by simp [Elkies28.K28C299.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum393 (mem299 Elkies28.K28Z012.datum393 hm0) ⟨59810, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum394 (mem299 Elkies28.K28Z012.datum394 hm1) ⟨59811, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum395 (mem299 Elkies28.K28Z012.datum395 hm2) ⟨59812, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143606

namespace Row143607
local instance : Fact (Nat.Prime 747107) := ⟨Elkies28.K28Z012.datum398.prime⟩
noncomputable def split : SplitData 747107 where
  t0 := Elkies28.K28Z012.datum398.translatedRoot
  t1 := Elkies28.K28Z012.datum399.translatedRoot
  t2 := Elkies28.K28Z012.datum400.translatedRoot
  exponent := Elkies28.K28Z012.datum398.exponent
  root0 := Elkies28.K28Z012.datum398.root
  root1 := Elkies28.K28Z012.datum399.root
  root2 := Elkies28.K28Z012.datum400.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143607)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59815, by decide⟩ ⟨59816, by decide⟩ ⟨59817, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143607) = [(59815, 2), (59816, 2), (59817, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum398 ∈ Elkies28.K28C299.rawData := by simp [Elkies28.K28C299.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum399 ∈ Elkies28.K28C299.rawData := by simp [Elkies28.K28C299.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum400 ∈ Elkies28.K28C299.rawData := by simp [Elkies28.K28C299.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum398 (mem299 Elkies28.K28Z012.datum398 hm0) ⟨59815, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum399 (mem299 Elkies28.K28Z012.datum399 hm1) ⟨59816, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum400 (mem299 Elkies28.K28Z012.datum400 hm2) ⟨59817, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143607

namespace Row143608
local instance : Fact (Nat.Prime 747203) := ⟨Elkies28.K28Z012.datum405.prime⟩
noncomputable def split : SplitData 747203 where
  t0 := Elkies28.K28Z012.datum405.translatedRoot
  t1 := Elkies28.K28Z012.datum406.translatedRoot
  t2 := Elkies28.K28Z012.datum407.translatedRoot
  exponent := Elkies28.K28Z012.datum405.exponent
  root0 := Elkies28.K28Z012.datum405.root
  root1 := Elkies28.K28Z012.datum406.root
  root2 := Elkies28.K28Z012.datum407.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143608)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59822, by decide⟩ ⟨59823, by decide⟩ ⟨59824, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143608) = [(59822, 2), (59823, 2), (59824, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum405 ∈ Elkies28.K28C299.rawData := by simp [Elkies28.K28C299.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum406 ∈ Elkies28.K28C299.rawData := by simp [Elkies28.K28C299.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum407 ∈ Elkies28.K28C299.rawData := by simp [Elkies28.K28C299.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum405 (mem299 Elkies28.K28Z012.datum405 hm0) ⟨59822, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum406 (mem299 Elkies28.K28Z012.datum406 hm1) ⟨59823, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum407 (mem299 Elkies28.K28Z012.datum407 hm2) ⟨59824, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143608

namespace Row143609
local instance : Fact (Nat.Prime 747259) := ⟨Elkies28.K28Z012.datum410.prime⟩
noncomputable def split : SplitData 747259 where
  t0 := Elkies28.K28Z012.datum410.translatedRoot
  t1 := Elkies28.K28Z012.datum411.translatedRoot
  t2 := Elkies28.K28Z012.datum412.translatedRoot
  exponent := Elkies28.K28Z012.datum410.exponent
  root0 := Elkies28.K28Z012.datum410.root
  root1 := Elkies28.K28Z012.datum411.root
  root2 := Elkies28.K28Z012.datum412.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143609)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59827, by decide⟩ ⟨59828, by decide⟩ ⟨59829, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143609) = [(59827, 2), (59828, 2), (59829, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum410 ∈ Elkies28.K28C299.rawData := by simp [Elkies28.K28C299.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum411 ∈ Elkies28.K28C299.rawData := by simp [Elkies28.K28C299.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum412 ∈ Elkies28.K28C299.rawData := by simp [Elkies28.K28C299.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum410 (mem299 Elkies28.K28Z012.datum410 hm0) ⟨59827, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum411 (mem299 Elkies28.K28Z012.datum411 hm1) ⟨59828, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum412 (mem299 Elkies28.K28Z012.datum412 hm2) ⟨59829, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143609

namespace Row143610
local instance : Fact (Nat.Prime 747287) := ⟨Elkies28.K28Z012.datum413.prime⟩
noncomputable def split : SplitData 747287 where
  t0 := Elkies28.K28Z012.datum413.translatedRoot
  t1 := Elkies28.K28Z012.datum414.translatedRoot
  t2 := Elkies28.K28Z012.datum415.translatedRoot
  exponent := Elkies28.K28Z012.datum413.exponent
  root0 := Elkies28.K28Z012.datum413.root
  root1 := Elkies28.K28Z012.datum414.root
  root2 := Elkies28.K28Z012.datum415.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143610)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59830, by decide⟩ ⟨59831, by decide⟩ ⟨59832, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143610) = [(59830, 2), (59831, 2), (59832, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum413 ∈ Elkies28.K28C299.rawData := by simp [Elkies28.K28C299.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum414 ∈ Elkies28.K28C299.rawData := by simp [Elkies28.K28C299.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum415 ∈ Elkies28.K28C299.rawData := by simp [Elkies28.K28C299.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum413 (mem299 Elkies28.K28Z012.datum413 hm0) ⟨59830, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum414 (mem299 Elkies28.K28Z012.datum414 hm1) ⟨59831, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum415 (mem299 Elkies28.K28Z012.datum415 hm2) ⟨59832, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143610

namespace Row143611
local instance : Fact (Nat.Prime 747619) := ⟨Elkies28.K28Z012.datum431.prime⟩
noncomputable def split : SplitData 747619 where
  t0 := Elkies28.K28Z012.datum431.translatedRoot
  t1 := Elkies28.K28Z012.datum432.translatedRoot
  t2 := Elkies28.K28Z012.datum433.translatedRoot
  exponent := Elkies28.K28Z012.datum431.exponent
  root0 := Elkies28.K28Z012.datum431.root
  root1 := Elkies28.K28Z012.datum432.root
  root2 := Elkies28.K28Z012.datum433.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143611)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59848, by decide⟩ ⟨59849, by decide⟩ ⟨59850, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143611) = [(59848, 2), (59849, 2), (59850, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum431 ∈ Elkies28.K28C299.rawData := by simp [Elkies28.K28C299.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum432 ∈ Elkies28.K28C299.rawData := by simp [Elkies28.K28C299.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum433 ∈ Elkies28.K28C299.rawData := by simp [Elkies28.K28C299.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum431 (mem299 Elkies28.K28Z012.datum431 hm0) ⟨59848, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum432 (mem299 Elkies28.K28Z012.datum432 hm1) ⟨59849, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum433 (mem299 Elkies28.K28Z012.datum433 hm2) ⟨59850, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143611

namespace Row143612
local instance : Fact (Nat.Prime 747673) := ⟨Elkies28.K28Z012.datum434.prime⟩
noncomputable def split : SplitData 747673 where
  t0 := Elkies28.K28Z012.datum434.translatedRoot
  t1 := Elkies28.K28Z012.datum435.translatedRoot
  t2 := Elkies28.K28Z012.datum436.translatedRoot
  exponent := Elkies28.K28Z012.datum434.exponent
  root0 := Elkies28.K28Z012.datum434.root
  root1 := Elkies28.K28Z012.datum435.root
  root2 := Elkies28.K28Z012.datum436.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143612)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59851, by decide⟩ ⟨59852, by decide⟩ ⟨59853, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143612) = [(59851, 2), (59852, 2), (59853, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum434 ∈ Elkies28.K28C299.rawData := by simp [Elkies28.K28C299.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum435 ∈ Elkies28.K28C299.rawData := by simp [Elkies28.K28C299.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum436 ∈ Elkies28.K28C299.rawData := by simp [Elkies28.K28C299.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum434 (mem299 Elkies28.K28Z012.datum434 hm0) ⟨59851, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum435 (mem299 Elkies28.K28Z012.datum435 hm1) ⟨59852, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum436 (mem299 Elkies28.K28Z012.datum436 hm2) ⟨59853, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143612

namespace Row143613
local instance : Fact (Nat.Prime 747811) := ⟨Elkies28.K28Z012.datum441.prime⟩
noncomputable def split : SplitData 747811 where
  t0 := Elkies28.K28Z012.datum441.translatedRoot
  t1 := Elkies28.K28Z012.datum442.translatedRoot
  t2 := Elkies28.K28Z012.datum443.translatedRoot
  exponent := Elkies28.K28Z012.datum441.exponent
  root0 := Elkies28.K28Z012.datum441.root
  root1 := Elkies28.K28Z012.datum442.root
  root2 := Elkies28.K28Z012.datum443.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143613)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59858, by decide⟩ ⟨59859, by decide⟩ ⟨59860, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143613) = [(59858, 2), (59859, 2), (59860, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum441 ∈ Elkies28.K28C299.rawData := by simp [Elkies28.K28C299.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum442 ∈ Elkies28.K28C299.rawData := by simp [Elkies28.K28C299.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum443 ∈ Elkies28.K28C299.rawData := by simp [Elkies28.K28C299.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum441 (mem299 Elkies28.K28Z012.datum441 hm0) ⟨59858, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum442 (mem299 Elkies28.K28Z012.datum442 hm1) ⟨59859, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum443 (mem299 Elkies28.K28Z012.datum443 hm2) ⟨59860, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143613

namespace Row143614
local instance : Fact (Nat.Prime 747827) := ⟨Elkies28.K28Z012.datum444.prime⟩
noncomputable def split : SplitData 747827 where
  t0 := Elkies28.K28Z012.datum444.translatedRoot
  t1 := Elkies28.K28Z012.datum445.translatedRoot
  t2 := Elkies28.K28Z012.datum446.translatedRoot
  exponent := Elkies28.K28Z012.datum444.exponent
  root0 := Elkies28.K28Z012.datum444.root
  root1 := Elkies28.K28Z012.datum445.root
  root2 := Elkies28.K28Z012.datum446.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143614)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59861, by decide⟩ ⟨59862, by decide⟩ ⟨59863, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143614) = [(59861, 2), (59862, 2), (59863, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum444 ∈ Elkies28.K28C299.rawData := by simp [Elkies28.K28C299.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum445 ∈ Elkies28.K28C299.rawData := by simp [Elkies28.K28C299.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum446 ∈ Elkies28.K28C299.rawData := by simp [Elkies28.K28C299.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum444 (mem299 Elkies28.K28Z012.datum444 hm0) ⟨59861, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum445 (mem299 Elkies28.K28Z012.datum445 hm1) ⟨59862, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum446 (mem299 Elkies28.K28Z012.datum446 hm2) ⟨59863, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143614

namespace Row143615
local instance : Fact (Nat.Prime 747919) := ⟨Elkies28.K28Z012.datum451.prime⟩
noncomputable def split : SplitData 747919 where
  t0 := Elkies28.K28Z012.datum451.translatedRoot
  t1 := Elkies28.K28Z012.datum452.translatedRoot
  t2 := Elkies28.K28Z012.datum453.translatedRoot
  exponent := Elkies28.K28Z012.datum451.exponent
  root0 := Elkies28.K28Z012.datum451.root
  root1 := Elkies28.K28Z012.datum452.root
  root2 := Elkies28.K28Z012.datum453.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143615)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59868, by decide⟩ ⟨59869, by decide⟩ ⟨59870, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143615) = [(59868, 2), (59869, 2), (59870, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum451 ∈ Elkies28.K28C299.rawData := by simp [Elkies28.K28C299.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum452 ∈ Elkies28.K28C299.rawData := by simp [Elkies28.K28C299.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum453 ∈ Elkies28.K28C299.rawData := by simp [Elkies28.K28C299.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum451 (mem299 Elkies28.K28Z012.datum451 hm0) ⟨59868, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum452 (mem299 Elkies28.K28Z012.datum452 hm1) ⟨59869, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum453 (mem299 Elkies28.K28Z012.datum453 hm2) ⟨59870, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143615

namespace Row143616
local instance : Fact (Nat.Prime 747979) := ⟨Elkies28.K28Z012.datum455.prime⟩
noncomputable def split : SplitData 747979 where
  t0 := Elkies28.K28Z012.datum455.translatedRoot
  t1 := Elkies28.K28Z012.datum456.translatedRoot
  t2 := Elkies28.K28Z012.datum457.translatedRoot
  exponent := Elkies28.K28Z012.datum455.exponent
  root0 := Elkies28.K28Z012.datum455.root
  root1 := Elkies28.K28Z012.datum456.root
  root2 := Elkies28.K28Z012.datum457.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143616)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59872, by decide⟩ ⟨59873, by decide⟩ ⟨59874, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143616) = [(59872, 2), (59873, 2), (59874, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum455 ∈ Elkies28.K28C299.rawData := by simp [Elkies28.K28C299.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum456 ∈ Elkies28.K28C299.rawData := by simp [Elkies28.K28C299.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum457 ∈ Elkies28.K28C299.rawData := by simp [Elkies28.K28C299.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum455 (mem299 Elkies28.K28Z012.datum455 hm0) ⟨59872, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum456 (mem299 Elkies28.K28Z012.datum456 hm1) ⟨59873, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum457 (mem299 Elkies28.K28Z012.datum457 hm2) ⟨59874, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143616

namespace Row143617
local instance : Fact (Nat.Prime 748019) := ⟨Elkies28.K28Z012.datum458.prime⟩
noncomputable def split : SplitData 748019 where
  t0 := Elkies28.K28Z012.datum458.translatedRoot
  t1 := Elkies28.K28Z012.datum459.translatedRoot
  t2 := Elkies28.K28Z012.datum460.translatedRoot
  exponent := Elkies28.K28Z012.datum458.exponent
  root0 := Elkies28.K28Z012.datum458.root
  root1 := Elkies28.K28Z012.datum459.root
  root2 := Elkies28.K28Z012.datum460.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143617)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59875, by decide⟩ ⟨59876, by decide⟩ ⟨59877, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143617) = [(59875, 2), (59876, 2), (59877, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum458 ∈ Elkies28.K28C299.rawData := by simp [Elkies28.K28C299.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum459 ∈ Elkies28.K28C299.rawData := by simp [Elkies28.K28C299.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum460 ∈ Elkies28.K28C299.rawData := by simp [Elkies28.K28C299.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum458 (mem299 Elkies28.K28Z012.datum458 hm0) ⟨59875, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum459 (mem299 Elkies28.K28Z012.datum459 hm1) ⟨59876, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum460 (mem299 Elkies28.K28Z012.datum460 hm2) ⟨59877, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143617

namespace Row143618
local instance : Fact (Nat.Prime 748471) := ⟨Elkies28.K28Z012.datum477.prime⟩
noncomputable def split : SplitData 748471 where
  t0 := Elkies28.K28Z012.datum477.translatedRoot
  t1 := Elkies28.K28Z012.datum478.translatedRoot
  t2 := Elkies28.K28Z012.datum479.translatedRoot
  exponent := Elkies28.K28Z012.datum477.exponent
  root0 := Elkies28.K28Z012.datum477.root
  root1 := Elkies28.K28Z012.datum478.root
  root2 := Elkies28.K28Z012.datum479.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143618)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59894, by decide⟩ ⟨59895, by decide⟩ ⟨59896, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143618) = [(59894, 2), (59895, 2), (59896, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum477 ∈ Elkies28.K28C299.rawData := by simp [Elkies28.K28C299.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum478 ∈ Elkies28.K28C299.rawData := by simp [Elkies28.K28C299.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum479 ∈ Elkies28.K28C299.rawData := by simp [Elkies28.K28C299.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum477 (mem299 Elkies28.K28Z012.datum477 hm0) ⟨59894, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum478 (mem299 Elkies28.K28Z012.datum478 hm1) ⟨59895, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum479 (mem299 Elkies28.K28Z012.datum479 hm2) ⟨59896, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143618

namespace Row143619
local instance : Fact (Nat.Prime 748711) := ⟨Elkies28.K28Z012.datum490.prime⟩
noncomputable def split : SplitData 748711 where
  t0 := Elkies28.K28Z012.datum490.translatedRoot
  t1 := Elkies28.K28Z012.datum491.translatedRoot
  t2 := Elkies28.K28Z012.datum492.translatedRoot
  exponent := Elkies28.K28Z012.datum490.exponent
  root0 := Elkies28.K28Z012.datum490.root
  root1 := Elkies28.K28Z012.datum491.root
  root2 := Elkies28.K28Z012.datum492.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143619)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59907, by decide⟩ ⟨59908, by decide⟩ ⟨59909, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143619) = [(59907, 2), (59908, 2), (59909, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum490 ∈ Elkies28.K28C299.rawData := by simp [Elkies28.K28C299.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum491 ∈ Elkies28.K28C299.rawData := by simp [Elkies28.K28C299.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum492 ∈ Elkies28.K28C299.rawData := by simp [Elkies28.K28C299.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum490 (mem299 Elkies28.K28Z012.datum490 hm0) ⟨59907, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum491 (mem299 Elkies28.K28Z012.datum491 hm1) ⟨59908, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum492 (mem299 Elkies28.K28Z012.datum492 hm2) ⟨59909, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143619

namespace Row143620
local instance : Fact (Nat.Prime 748717) := ⟨Elkies28.K28Z012.datum493.prime⟩
noncomputable def split : SplitData 748717 where
  t0 := Elkies28.K28Z012.datum493.translatedRoot
  t1 := Elkies28.K28Z012.datum494.translatedRoot
  t2 := Elkies28.K28Z012.datum495.translatedRoot
  exponent := Elkies28.K28Z012.datum493.exponent
  root0 := Elkies28.K28Z012.datum493.root
  root1 := Elkies28.K28Z012.datum494.root
  root2 := Elkies28.K28Z012.datum495.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143620)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59910, by decide⟩ ⟨59911, by decide⟩ ⟨59912, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143620) = [(59910, 2), (59911, 2), (59912, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum493 ∈ Elkies28.K28C299.rawData := by simp [Elkies28.K28C299.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum494 ∈ Elkies28.K28C299.rawData := by simp [Elkies28.K28C299.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum495 ∈ Elkies28.K28C299.rawData := by simp [Elkies28.K28C299.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum493 (mem299 Elkies28.K28Z012.datum493 hm0) ⟨59910, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum494 (mem299 Elkies28.K28Z012.datum494 hm1) ⟨59911, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum495 (mem299 Elkies28.K28Z012.datum495 hm2) ⟨59912, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143620

namespace Row143621
local instance : Fact (Nat.Prime 748723) := ⟨Elkies28.K28Z012.datum496.prime⟩
noncomputable def split : SplitData 748723 where
  t0 := Elkies28.K28Z012.datum496.translatedRoot
  t1 := Elkies28.K28Z012.datum497.translatedRoot
  t2 := Elkies28.K28Z012.datum498.translatedRoot
  exponent := Elkies28.K28Z012.datum496.exponent
  root0 := Elkies28.K28Z012.datum496.root
  root1 := Elkies28.K28Z012.datum497.root
  root2 := Elkies28.K28Z012.datum498.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143621)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59913, by decide⟩ ⟨59914, by decide⟩ ⟨59915, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143621) = [(59913, 2), (59914, 2), (59915, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum496 ∈ Elkies28.K28C299.rawData := by simp [Elkies28.K28C299.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum497 ∈ Elkies28.K28C299.rawData := by simp [Elkies28.K28C299.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum498 ∈ Elkies28.K28C299.rawData := by simp [Elkies28.K28C299.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum496 (mem299 Elkies28.K28Z012.datum496 hm0) ⟨59913, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum497 (mem299 Elkies28.K28Z012.datum497 hm1) ⟨59914, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum498 (mem299 Elkies28.K28Z012.datum498 hm2) ⟨59915, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143621

namespace Row143622
local instance : Fact (Nat.Prime 748801) := ⟨Elkies28.K28Z012.datum501.prime⟩
noncomputable def split : SplitData 748801 where
  t0 := Elkies28.K28Z012.datum501.translatedRoot
  t1 := Elkies28.K28Z012.datum502.translatedRoot
  t2 := Elkies28.K28Z012.datum503.translatedRoot
  exponent := Elkies28.K28Z012.datum501.exponent
  root0 := Elkies28.K28Z012.datum501.root
  root1 := Elkies28.K28Z012.datum502.root
  root2 := Elkies28.K28Z012.datum503.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143622)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59918, by decide⟩ ⟨59919, by decide⟩ ⟨59920, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143622) = [(59918, 2), (59919, 2), (59920, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum501 ∈ Elkies28.K28C299.rawData := by simp [Elkies28.K28C299.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum502 ∈ Elkies28.K28C299.rawData := by simp [Elkies28.K28C299.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum503 ∈ Elkies28.K28C299.rawData := by simp [Elkies28.K28C299.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum501 (mem299 Elkies28.K28Z012.datum501 hm0) ⟨59918, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum502 (mem299 Elkies28.K28Z012.datum502 hm1) ⟨59919, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum503 (mem299 Elkies28.K28Z012.datum503 hm2) ⟨59920, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143622

namespace Row143623
local instance : Fact (Nat.Prime 748823) := ⟨Elkies28.K28Z012.datum506.prime⟩
noncomputable def split : SplitData 748823 where
  t0 := Elkies28.K28Z012.datum506.translatedRoot
  t1 := Elkies28.K28Z012.datum507.translatedRoot
  t2 := Elkies28.K28Z012.datum508.translatedRoot
  exponent := Elkies28.K28Z012.datum506.exponent
  root0 := Elkies28.K28Z012.datum506.root
  root1 := Elkies28.K28Z012.datum507.root
  root2 := Elkies28.K28Z012.datum508.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143623)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59923, by decide⟩ ⟨59924, by decide⟩ ⟨59925, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143623) = [(59923, 2), (59924, 2), (59925, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum506 ∈ Elkies28.K28C299.rawData := by simp [Elkies28.K28C299.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum507 ∈ Elkies28.K28C299.rawData := by simp [Elkies28.K28C299.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum508 ∈ Elkies28.K28C299.rawData := by simp [Elkies28.K28C299.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum506 (mem299 Elkies28.K28Z012.datum506 hm0) ⟨59923, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum507 (mem299 Elkies28.K28Z012.datum507 hm1) ⟨59924, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum508 (mem299 Elkies28.K28Z012.datum508 hm2) ⟨59925, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143623

namespace Row143624
local instance : Fact (Nat.Prime 748981) := ⟨Elkies28.K28Z012.datum515.prime⟩
noncomputable def split : SplitData 748981 where
  t0 := Elkies28.K28Z012.datum515.translatedRoot
  t1 := Elkies28.K28Z012.datum516.translatedRoot
  t2 := Elkies28.K28Z012.datum517.translatedRoot
  exponent := Elkies28.K28Z012.datum515.exponent
  root0 := Elkies28.K28Z012.datum515.root
  root1 := Elkies28.K28Z012.datum516.root
  root2 := Elkies28.K28Z012.datum517.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143624)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59932, by decide⟩ ⟨59933, by decide⟩ ⟨59934, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143624) = [(59932, 2), (59933, 2), (59934, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum515 ∈ Elkies28.K28C299.rawData := by simp [Elkies28.K28C299.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum516 ∈ Elkies28.K28C299.rawData := by simp [Elkies28.K28C299.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum517 ∈ Elkies28.K28C299.rawData := by simp [Elkies28.K28C299.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum515 (mem299 Elkies28.K28Z012.datum515 hm0) ⟨59932, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum516 (mem299 Elkies28.K28Z012.datum516 hm1) ⟨59933, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum517 (mem299 Elkies28.K28Z012.datum517 hm2) ⟨59934, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143624

namespace Row143625
local instance : Fact (Nat.Prime 749149) := ⟨Elkies28.K28Z012.datum525.prime⟩
noncomputable def split : SplitData 749149 where
  t0 := Elkies28.K28Z012.datum525.translatedRoot
  t1 := Elkies28.K28Z012.datum526.translatedRoot
  t2 := Elkies28.K28Z012.datum527.translatedRoot
  exponent := Elkies28.K28Z012.datum525.exponent
  root0 := Elkies28.K28Z012.datum525.root
  root1 := Elkies28.K28Z012.datum526.root
  root2 := Elkies28.K28Z012.datum527.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143625)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59942, by decide⟩ ⟨59943, by decide⟩ ⟨59944, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143625) = [(59942, 2), (59943, 2), (59944, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum525 ∈ Elkies28.K28C299.rawData := by simp [Elkies28.K28C299.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum526 ∈ Elkies28.K28C299.rawData := by simp [Elkies28.K28C299.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum527 ∈ Elkies28.K28C299.rawData := by simp [Elkies28.K28C299.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum525 (mem299 Elkies28.K28Z012.datum525 hm0) ⟨59942, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum526 (mem299 Elkies28.K28Z012.datum526 hm1) ⟨59943, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum527 (mem299 Elkies28.K28Z012.datum527 hm2) ⟨59944, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143625

namespace Row143626
local instance : Fact (Nat.Prime 749171) := ⟨Elkies28.K28Z012.datum530.prime⟩
noncomputable def split : SplitData 749171 where
  t0 := Elkies28.K28Z012.datum530.translatedRoot
  t1 := Elkies28.K28Z012.datum531.translatedRoot
  t2 := Elkies28.K28Z012.datum532.translatedRoot
  exponent := Elkies28.K28Z012.datum530.exponent
  root0 := Elkies28.K28Z012.datum530.root
  root1 := Elkies28.K28Z012.datum531.root
  root2 := Elkies28.K28Z012.datum532.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143626)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59947, by decide⟩ ⟨59948, by decide⟩ ⟨59949, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143626) = [(59947, 2), (59948, 2), (59949, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum530 ∈ Elkies28.K28C299.rawData := by simp [Elkies28.K28C299.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum531 ∈ Elkies28.K28C299.rawData := by simp [Elkies28.K28C299.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum532 ∈ Elkies28.K28C299.rawData := by simp [Elkies28.K28C299.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum530 (mem299 Elkies28.K28Z012.datum530 hm0) ⟨59947, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum531 (mem299 Elkies28.K28Z012.datum531 hm1) ⟨59948, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum532 (mem299 Elkies28.K28Z012.datum532 hm2) ⟨59949, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143626

namespace Row143627
local instance : Fact (Nat.Prime 749267) := ⟨Elkies28.K28Z012.datum537.prime⟩
noncomputable def split : SplitData 749267 where
  t0 := Elkies28.K28Z012.datum537.translatedRoot
  t1 := Elkies28.K28Z012.datum538.translatedRoot
  t2 := Elkies28.K28Z012.datum539.translatedRoot
  exponent := Elkies28.K28Z012.datum537.exponent
  root0 := Elkies28.K28Z012.datum537.root
  root1 := Elkies28.K28Z012.datum538.root
  root2 := Elkies28.K28Z012.datum539.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143627)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59954, by decide⟩ ⟨59955, by decide⟩ ⟨59956, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143627) = [(59954, 2), (59955, 2), (59956, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum537 ∈ Elkies28.K28C299.rawData := by simp [Elkies28.K28C299.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum538 ∈ Elkies28.K28C299.rawData := by simp [Elkies28.K28C299.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum539 ∈ Elkies28.K28C299.rawData := by simp [Elkies28.K28C299.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum537 (mem299 Elkies28.K28Z012.datum537 hm0) ⟨59954, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum538 (mem299 Elkies28.K28Z012.datum538 hm1) ⟨59955, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum539 (mem299 Elkies28.K28Z012.datum539 hm2) ⟨59956, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143627

namespace Row143628
local instance : Fact (Nat.Prime 749339) := ⟨Elkies28.K28Z012.datum544.prime⟩
noncomputable def split : SplitData 749339 where
  t0 := Elkies28.K28Z012.datum544.translatedRoot
  t1 := Elkies28.K28Z012.datum545.translatedRoot
  t2 := Elkies28.K28Z012.datum546.translatedRoot
  exponent := Elkies28.K28Z012.datum544.exponent
  root0 := Elkies28.K28Z012.datum544.root
  root1 := Elkies28.K28Z012.datum545.root
  root2 := Elkies28.K28Z012.datum546.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143628)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59961, by decide⟩ ⟨59962, by decide⟩ ⟨59963, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143628) = [(59961, 2), (59962, 2), (59963, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum544 ∈ Elkies28.K28C299.rawData := by simp [Elkies28.K28C299.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum545 ∈ Elkies28.K28C299.rawData := by simp [Elkies28.K28C299.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum546 ∈ Elkies28.K28C299.rawData := by simp [Elkies28.K28C299.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum544 (mem299 Elkies28.K28Z012.datum544 hm0) ⟨59961, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum545 (mem299 Elkies28.K28Z012.datum545 hm1) ⟨59962, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum546 (mem299 Elkies28.K28Z012.datum546 hm2) ⟨59963, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143628

namespace Row143629
local instance : Fact (Nat.Prime 749557) := ⟨Elkies28.K28Z012.datum555.prime⟩
noncomputable def split : SplitData 749557 where
  t0 := Elkies28.K28Z012.datum555.translatedRoot
  t1 := Elkies28.K28Z012.datum556.translatedRoot
  t2 := Elkies28.K28Z012.datum557.translatedRoot
  exponent := Elkies28.K28Z012.datum555.exponent
  root0 := Elkies28.K28Z012.datum555.root
  root1 := Elkies28.K28Z012.datum556.root
  root2 := Elkies28.K28Z012.datum557.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143629)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59972, by decide⟩ ⟨59973, by decide⟩ ⟨59974, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143629) = [(59972, 2), (59973, 2), (59974, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum555 ∈ Elkies28.K28C299.rawData := by simp [Elkies28.K28C299.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum556 ∈ Elkies28.K28C299.rawData := by simp [Elkies28.K28C299.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum557 ∈ Elkies28.K28C299.rawData := by simp [Elkies28.K28C299.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum555 (mem299 Elkies28.K28Z012.datum555 hm0) ⟨59972, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum556 (mem299 Elkies28.K28Z012.datum556 hm1) ⟨59973, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum557 (mem299 Elkies28.K28Z012.datum557 hm2) ⟨59974, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143629

namespace Row143630
local instance : Fact (Nat.Prime 749653) := ⟨Elkies28.K28Z012.datum559.prime⟩
noncomputable def split : SplitData 749653 where
  t0 := Elkies28.K28Z012.datum559.translatedRoot
  t1 := Elkies28.K28Z012.datum560.translatedRoot
  t2 := Elkies28.K28Z012.datum561.translatedRoot
  exponent := Elkies28.K28Z012.datum559.exponent
  root0 := Elkies28.K28Z012.datum559.root
  root1 := Elkies28.K28Z012.datum560.root
  root2 := Elkies28.K28Z012.datum561.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143630)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59976, by decide⟩ ⟨59977, by decide⟩ ⟨59978, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143630) = [(59976, 2), (59977, 2), (59978, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum559 ∈ Elkies28.K28C299.rawData := by simp [Elkies28.K28C299.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum560 ∈ Elkies28.K28C299.rawData := by simp [Elkies28.K28C299.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum561 ∈ Elkies28.K28C299.rawData := by simp [Elkies28.K28C299.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum559 (mem299 Elkies28.K28Z012.datum559 hm0) ⟨59976, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum560 (mem299 Elkies28.K28Z012.datum560 hm1) ⟨59977, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum561 (mem299 Elkies28.K28Z012.datum561 hm2) ⟨59978, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143630

namespace Row143631
local instance : Fact (Nat.Prime 749851) := ⟨Elkies28.K28Z012.datum570.prime⟩
noncomputable def split : SplitData 749851 where
  t0 := Elkies28.K28Z012.datum570.translatedRoot
  t1 := Elkies28.K28Z012.datum571.translatedRoot
  t2 := Elkies28.K28Z012.datum572.translatedRoot
  exponent := Elkies28.K28Z012.datum570.exponent
  root0 := Elkies28.K28Z012.datum570.root
  root1 := Elkies28.K28Z012.datum571.root
  root2 := Elkies28.K28Z012.datum572.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143631)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59987, by decide⟩ ⟨59988, by decide⟩ ⟨59989, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143631) = [(59987, 2), (59988, 2), (59989, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum570 ∈ Elkies28.K28C299.rawData := by simp [Elkies28.K28C299.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum571 ∈ Elkies28.K28C299.rawData := by simp [Elkies28.K28C299.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum572 ∈ Elkies28.K28C299.rawData := by simp [Elkies28.K28C299.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum570 (mem299 Elkies28.K28Z012.datum570 hm0) ⟨59987, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum571 (mem299 Elkies28.K28Z012.datum571 hm1) ⟨59988, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum572 (mem299 Elkies28.K28Z012.datum572 hm2) ⟨59989, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143631

namespace Row143632
local instance : Fact (Nat.Prime 749941) := ⟨Elkies28.K28Z012.datum576.prime⟩
noncomputable def split : SplitData 749941 where
  t0 := Elkies28.K28Z012.datum576.translatedRoot
  t1 := Elkies28.K28Z012.datum577.translatedRoot
  t2 := Elkies28.K28Z012.datum578.translatedRoot
  exponent := Elkies28.K28Z012.datum576.exponent
  root0 := Elkies28.K28Z012.datum576.root
  root1 := Elkies28.K28Z012.datum577.root
  root2 := Elkies28.K28Z012.datum578.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143632)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59993, by decide⟩ ⟨59994, by decide⟩ ⟨59995, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143632) = [(59993, 2), (59994, 2), (59995, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum576 ∈ Elkies28.K28C299.rawData := by simp [Elkies28.K28C299.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum577 ∈ Elkies28.K28C299.rawData := by simp [Elkies28.K28C299.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum578 ∈ Elkies28.K28C299.rawData := by simp [Elkies28.K28C299.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum576 (mem299 Elkies28.K28Z012.datum576 hm0) ⟨59993, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum577 (mem299 Elkies28.K28Z012.datum577 hm1) ⟨59994, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum578 (mem299 Elkies28.K28Z012.datum578 hm2) ⟨59995, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143632

namespace Row143633
local instance : Fact (Nat.Prime 750077) := ⟨Elkies28.K28Z012.datum582.prime⟩
noncomputable def split : SplitData 750077 where
  t0 := Elkies28.K28Z012.datum582.translatedRoot
  t1 := Elkies28.K28Z012.datum583.translatedRoot
  t2 := Elkies28.K28Z012.datum584.translatedRoot
  exponent := Elkies28.K28Z012.datum582.exponent
  root0 := Elkies28.K28Z012.datum582.root
  root1 := Elkies28.K28Z012.datum583.root
  root2 := Elkies28.K28Z012.datum584.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143633)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59999, by decide⟩ ⟨60000, by decide⟩ ⟨60001, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143633) = [(59999, 2), (60000, 2), (60001, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum582 ∈ Elkies28.K28C299.rawData := by simp [Elkies28.K28C299.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum583 ∈ Elkies28.K28C300.rawData := by simp [Elkies28.K28C300.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum584 ∈ Elkies28.K28C300.rawData := by simp [Elkies28.K28C300.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum582 (mem299 Elkies28.K28Z012.datum582 hm0) ⟨59999, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum583 (mem300 Elkies28.K28Z012.datum583 hm1) ⟨60000, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum584 (mem300 Elkies28.K28Z012.datum584 hm2) ⟨60001, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143633

namespace Row143634
local instance : Fact (Nat.Prime 750223) := ⟨Elkies28.K28Z012.datum595.prime⟩
noncomputable def split : SplitData 750223 where
  t0 := Elkies28.K28Z012.datum595.translatedRoot
  t1 := Elkies28.K28Z012.datum596.translatedRoot
  t2 := Elkies28.K28Z012.datum597.translatedRoot
  exponent := Elkies28.K28Z012.datum595.exponent
  root0 := Elkies28.K28Z012.datum595.root
  root1 := Elkies28.K28Z012.datum596.root
  root2 := Elkies28.K28Z012.datum597.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143634)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60012, by decide⟩ ⟨60013, by decide⟩ ⟨60014, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143634) = [(60012, 2), (60013, 2), (60014, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum595 ∈ Elkies28.K28C300.rawData := by simp [Elkies28.K28C300.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum596 ∈ Elkies28.K28C300.rawData := by simp [Elkies28.K28C300.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum597 ∈ Elkies28.K28C300.rawData := by simp [Elkies28.K28C300.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum595 (mem300 Elkies28.K28Z012.datum595 hm0) ⟨60012, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum596 (mem300 Elkies28.K28Z012.datum596 hm1) ⟨60013, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum597 (mem300 Elkies28.K28Z012.datum597 hm2) ⟨60014, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143634

namespace Row143635
local instance : Fact (Nat.Prime 750383) := ⟨Elkies28.K28Z012.datum601.prime⟩
noncomputable def split : SplitData 750383 where
  t0 := Elkies28.K28Z012.datum601.translatedRoot
  t1 := Elkies28.K28Z012.datum602.translatedRoot
  t2 := Elkies28.K28Z012.datum603.translatedRoot
  exponent := Elkies28.K28Z012.datum601.exponent
  root0 := Elkies28.K28Z012.datum601.root
  root1 := Elkies28.K28Z012.datum602.root
  root2 := Elkies28.K28Z012.datum603.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143635)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60018, by decide⟩ ⟨60019, by decide⟩ ⟨60020, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143635) = [(60018, 2), (60019, 2), (60020, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum601 ∈ Elkies28.K28C300.rawData := by simp [Elkies28.K28C300.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum602 ∈ Elkies28.K28C300.rawData := by simp [Elkies28.K28C300.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum603 ∈ Elkies28.K28C300.rawData := by simp [Elkies28.K28C300.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum601 (mem300 Elkies28.K28Z012.datum601 hm0) ⟨60018, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum602 (mem300 Elkies28.K28Z012.datum602 hm1) ⟨60019, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum603 (mem300 Elkies28.K28Z012.datum603 hm2) ⟨60020, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143635

namespace Row143636
local instance : Fact (Nat.Prime 750437) := ⟨Elkies28.K28Z012.datum606.prime⟩
noncomputable def split : SplitData 750437 where
  t0 := Elkies28.K28Z012.datum606.translatedRoot
  t1 := Elkies28.K28Z012.datum607.translatedRoot
  t2 := Elkies28.K28Z012.datum608.translatedRoot
  exponent := Elkies28.K28Z012.datum606.exponent
  root0 := Elkies28.K28Z012.datum606.root
  root1 := Elkies28.K28Z012.datum607.root
  root2 := Elkies28.K28Z012.datum608.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143636)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60023, by decide⟩ ⟨60024, by decide⟩ ⟨60025, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143636) = [(60023, 2), (60024, 2), (60025, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum606 ∈ Elkies28.K28C300.rawData := by simp [Elkies28.K28C300.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum607 ∈ Elkies28.K28C300.rawData := by simp [Elkies28.K28C300.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum608 ∈ Elkies28.K28C300.rawData := by simp [Elkies28.K28C300.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum606 (mem300 Elkies28.K28Z012.datum606 hm0) ⟨60023, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum607 (mem300 Elkies28.K28Z012.datum607 hm1) ⟨60024, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum608 (mem300 Elkies28.K28Z012.datum608 hm2) ⟨60025, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143636

namespace Row143637
local instance : Fact (Nat.Prime 750571) := ⟨Elkies28.K28Z012.datum615.prime⟩
noncomputable def split : SplitData 750571 where
  t0 := Elkies28.K28Z012.datum615.translatedRoot
  t1 := Elkies28.K28Z012.datum616.translatedRoot
  t2 := Elkies28.K28Z012.datum617.translatedRoot
  exponent := Elkies28.K28Z012.datum615.exponent
  root0 := Elkies28.K28Z012.datum615.root
  root1 := Elkies28.K28Z012.datum616.root
  root2 := Elkies28.K28Z012.datum617.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143637)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60032, by decide⟩ ⟨60033, by decide⟩ ⟨60034, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143637) = [(60032, 2), (60033, 2), (60034, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum615 ∈ Elkies28.K28C300.rawData := by simp [Elkies28.K28C300.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum616 ∈ Elkies28.K28C300.rawData := by simp [Elkies28.K28C300.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum617 ∈ Elkies28.K28C300.rawData := by simp [Elkies28.K28C300.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum615 (mem300 Elkies28.K28Z012.datum615 hm0) ⟨60032, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum616 (mem300 Elkies28.K28Z012.datum616 hm1) ⟨60033, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum617 (mem300 Elkies28.K28Z012.datum617 hm2) ⟨60034, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143637

namespace Row143638
local instance : Fact (Nat.Prime 750613) := ⟨Elkies28.K28Z012.datum618.prime⟩
noncomputable def split : SplitData 750613 where
  t0 := Elkies28.K28Z012.datum618.translatedRoot
  t1 := Elkies28.K28Z012.datum619.translatedRoot
  t2 := Elkies28.K28Z012.datum620.translatedRoot
  exponent := Elkies28.K28Z012.datum618.exponent
  root0 := Elkies28.K28Z012.datum618.root
  root1 := Elkies28.K28Z012.datum619.root
  root2 := Elkies28.K28Z012.datum620.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143638)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60035, by decide⟩ ⟨60036, by decide⟩ ⟨60037, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143638) = [(60035, 2), (60036, 2), (60037, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum618 ∈ Elkies28.K28C300.rawData := by simp [Elkies28.K28C300.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum619 ∈ Elkies28.K28C300.rawData := by simp [Elkies28.K28C300.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum620 ∈ Elkies28.K28C300.rawData := by simp [Elkies28.K28C300.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum618 (mem300 Elkies28.K28Z012.datum618 hm0) ⟨60035, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum619 (mem300 Elkies28.K28Z012.datum619 hm1) ⟨60036, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum620 (mem300 Elkies28.K28Z012.datum620 hm2) ⟨60037, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143638

namespace Row143639
local instance : Fact (Nat.Prime 750653) := ⟨Elkies28.K28Z012.datum622.prime⟩
noncomputable def split : SplitData 750653 where
  t0 := Elkies28.K28Z012.datum622.translatedRoot
  t1 := Elkies28.K28Z012.datum623.translatedRoot
  t2 := Elkies28.K28Z012.datum624.translatedRoot
  exponent := Elkies28.K28Z012.datum622.exponent
  root0 := Elkies28.K28Z012.datum622.root
  root1 := Elkies28.K28Z012.datum623.root
  root2 := Elkies28.K28Z012.datum624.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143639)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60039, by decide⟩ ⟨60040, by decide⟩ ⟨60041, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143639) = [(60039, 2), (60040, 2), (60041, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum622 ∈ Elkies28.K28C300.rawData := by simp [Elkies28.K28C300.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum623 ∈ Elkies28.K28C300.rawData := by simp [Elkies28.K28C300.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum624 ∈ Elkies28.K28C300.rawData := by simp [Elkies28.K28C300.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum622 (mem300 Elkies28.K28Z012.datum622 hm0) ⟨60039, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum623 (mem300 Elkies28.K28Z012.datum623 hm1) ⟨60040, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum624 (mem300 Elkies28.K28Z012.datum624 hm2) ⟨60041, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143639

namespace Row143640
local instance : Fact (Nat.Prime 750749) := ⟨Elkies28.K28Z012.datum631.prime⟩
noncomputable def split : SplitData 750749 where
  t0 := Elkies28.K28Z012.datum631.translatedRoot
  t1 := Elkies28.K28Z012.datum632.translatedRoot
  t2 := Elkies28.K28Z012.datum633.translatedRoot
  exponent := Elkies28.K28Z012.datum631.exponent
  root0 := Elkies28.K28Z012.datum631.root
  root1 := Elkies28.K28Z012.datum632.root
  root2 := Elkies28.K28Z012.datum633.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143640)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60048, by decide⟩ ⟨60049, by decide⟩ ⟨60050, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143640) = [(60048, 2), (60049, 2), (60050, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum631 ∈ Elkies28.K28C300.rawData := by simp [Elkies28.K28C300.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum632 ∈ Elkies28.K28C300.rawData := by simp [Elkies28.K28C300.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum633 ∈ Elkies28.K28C300.rawData := by simp [Elkies28.K28C300.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum631 (mem300 Elkies28.K28Z012.datum631 hm0) ⟨60048, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum632 (mem300 Elkies28.K28Z012.datum632 hm1) ⟨60049, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum633 (mem300 Elkies28.K28Z012.datum633 hm2) ⟨60050, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143640

namespace Row143641
local instance : Fact (Nat.Prime 750787) := ⟨Elkies28.K28Z012.datum634.prime⟩
noncomputable def split : SplitData 750787 where
  t0 := Elkies28.K28Z012.datum634.translatedRoot
  t1 := Elkies28.K28Z012.datum635.translatedRoot
  t2 := Elkies28.K28Z012.datum636.translatedRoot
  exponent := Elkies28.K28Z012.datum634.exponent
  root0 := Elkies28.K28Z012.datum634.root
  root1 := Elkies28.K28Z012.datum635.root
  root2 := Elkies28.K28Z012.datum636.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143641)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60051, by decide⟩ ⟨60052, by decide⟩ ⟨60053, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143641) = [(60051, 2), (60052, 2), (60053, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum634 ∈ Elkies28.K28C300.rawData := by simp [Elkies28.K28C300.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum635 ∈ Elkies28.K28C300.rawData := by simp [Elkies28.K28C300.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum636 ∈ Elkies28.K28C300.rawData := by simp [Elkies28.K28C300.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum634 (mem300 Elkies28.K28Z012.datum634 hm0) ⟨60051, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum635 (mem300 Elkies28.K28Z012.datum635 hm1) ⟨60052, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum636 (mem300 Elkies28.K28Z012.datum636 hm2) ⟨60053, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143641

namespace Row143642
local instance : Fact (Nat.Prime 750829) := ⟨Elkies28.K28Z012.datum641.prime⟩
noncomputable def split : SplitData 750829 where
  t0 := Elkies28.K28Z012.datum641.translatedRoot
  t1 := Elkies28.K28Z012.datum642.translatedRoot
  t2 := Elkies28.K28Z012.datum643.translatedRoot
  exponent := Elkies28.K28Z012.datum641.exponent
  root0 := Elkies28.K28Z012.datum641.root
  root1 := Elkies28.K28Z012.datum642.root
  root2 := Elkies28.K28Z012.datum643.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143642)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60058, by decide⟩ ⟨60059, by decide⟩ ⟨60060, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143642) = [(60058, 2), (60059, 2), (60060, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum641 ∈ Elkies28.K28C300.rawData := by simp [Elkies28.K28C300.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum642 ∈ Elkies28.K28C300.rawData := by simp [Elkies28.K28C300.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum643 ∈ Elkies28.K28C300.rawData := by simp [Elkies28.K28C300.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum641 (mem300 Elkies28.K28Z012.datum641 hm0) ⟨60058, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum642 (mem300 Elkies28.K28Z012.datum642 hm1) ⟨60059, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum643 (mem300 Elkies28.K28Z012.datum643 hm2) ⟨60060, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143642

namespace Row143643
local instance : Fact (Nat.Prime 750983) := ⟨Elkies28.K28Z012.datum649.prime⟩
noncomputable def split : SplitData 750983 where
  t0 := Elkies28.K28Z012.datum649.translatedRoot
  t1 := Elkies28.K28Z012.datum650.translatedRoot
  t2 := Elkies28.K28Z012.datum651.translatedRoot
  exponent := Elkies28.K28Z012.datum649.exponent
  root0 := Elkies28.K28Z012.datum649.root
  root1 := Elkies28.K28Z012.datum650.root
  root2 := Elkies28.K28Z012.datum651.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143643)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60066, by decide⟩ ⟨60067, by decide⟩ ⟨60068, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143643) = [(60066, 2), (60067, 2), (60068, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum649 ∈ Elkies28.K28C300.rawData := by simp [Elkies28.K28C300.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum650 ∈ Elkies28.K28C300.rawData := by simp [Elkies28.K28C300.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum651 ∈ Elkies28.K28C300.rawData := by simp [Elkies28.K28C300.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum649 (mem300 Elkies28.K28Z012.datum649 hm0) ⟨60066, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum650 (mem300 Elkies28.K28Z012.datum650 hm1) ⟨60067, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum651 (mem300 Elkies28.K28Z012.datum651 hm2) ⟨60068, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143643

namespace Row143644
local instance : Fact (Nat.Prime 751061) := ⟨Elkies28.K28Z012.datum656.prime⟩
noncomputable def split : SplitData 751061 where
  t0 := Elkies28.K28Z012.datum656.translatedRoot
  t1 := Elkies28.K28Z012.datum657.translatedRoot
  t2 := Elkies28.K28Z012.datum658.translatedRoot
  exponent := Elkies28.K28Z012.datum656.exponent
  root0 := Elkies28.K28Z012.datum656.root
  root1 := Elkies28.K28Z012.datum657.root
  root2 := Elkies28.K28Z012.datum658.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143644)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60073, by decide⟩ ⟨60074, by decide⟩ ⟨60075, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143644) = [(60073, 2), (60074, 2), (60075, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum656 ∈ Elkies28.K28C300.rawData := by simp [Elkies28.K28C300.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum657 ∈ Elkies28.K28C300.rawData := by simp [Elkies28.K28C300.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum658 ∈ Elkies28.K28C300.rawData := by simp [Elkies28.K28C300.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum656 (mem300 Elkies28.K28Z012.datum656 hm0) ⟨60073, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum657 (mem300 Elkies28.K28Z012.datum657 hm1) ⟨60074, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum658 (mem300 Elkies28.K28Z012.datum658 hm2) ⟨60075, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143644

namespace Row143645
local instance : Fact (Nat.Prime 751123) := ⟨Elkies28.K28Z012.datum660.prime⟩
noncomputable def split : SplitData 751123 where
  t0 := Elkies28.K28Z012.datum660.translatedRoot
  t1 := Elkies28.K28Z012.datum661.translatedRoot
  t2 := Elkies28.K28Z012.datum662.translatedRoot
  exponent := Elkies28.K28Z012.datum660.exponent
  root0 := Elkies28.K28Z012.datum660.root
  root1 := Elkies28.K28Z012.datum661.root
  root2 := Elkies28.K28Z012.datum662.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143645)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60077, by decide⟩ ⟨60078, by decide⟩ ⟨60079, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143645) = [(60077, 2), (60078, 2), (60079, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum660 ∈ Elkies28.K28C300.rawData := by simp [Elkies28.K28C300.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum661 ∈ Elkies28.K28C300.rawData := by simp [Elkies28.K28C300.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum662 ∈ Elkies28.K28C300.rawData := by simp [Elkies28.K28C300.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum660 (mem300 Elkies28.K28Z012.datum660 hm0) ⟨60077, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum661 (mem300 Elkies28.K28Z012.datum661 hm1) ⟨60078, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum662 (mem300 Elkies28.K28Z012.datum662 hm2) ⟨60079, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143645

namespace Row143646
local instance : Fact (Nat.Prime 751277) := ⟨Elkies28.K28Z012.datum671.prime⟩
noncomputable def split : SplitData 751277 where
  t0 := Elkies28.K28Z012.datum671.translatedRoot
  t1 := Elkies28.K28Z012.datum672.translatedRoot
  t2 := Elkies28.K28Z012.datum673.translatedRoot
  exponent := Elkies28.K28Z012.datum671.exponent
  root0 := Elkies28.K28Z012.datum671.root
  root1 := Elkies28.K28Z012.datum672.root
  root2 := Elkies28.K28Z012.datum673.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143646)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60088, by decide⟩ ⟨60089, by decide⟩ ⟨60090, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143646) = [(60088, 2), (60089, 2), (60090, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum671 ∈ Elkies28.K28C300.rawData := by simp [Elkies28.K28C300.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum672 ∈ Elkies28.K28C300.rawData := by simp [Elkies28.K28C300.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum673 ∈ Elkies28.K28C300.rawData := by simp [Elkies28.K28C300.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum671 (mem300 Elkies28.K28Z012.datum671 hm0) ⟨60088, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum672 (mem300 Elkies28.K28Z012.datum672 hm1) ⟨60089, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum673 (mem300 Elkies28.K28Z012.datum673 hm2) ⟨60090, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143646

namespace Row143647
local instance : Fact (Nat.Prime 751321) := ⟨Elkies28.K28Z012.datum678.prime⟩
noncomputable def split : SplitData 751321 where
  t0 := Elkies28.K28Z012.datum678.translatedRoot
  t1 := Elkies28.K28Z012.datum679.translatedRoot
  t2 := Elkies28.K28Z012.datum680.translatedRoot
  exponent := Elkies28.K28Z012.datum678.exponent
  root0 := Elkies28.K28Z012.datum678.root
  root1 := Elkies28.K28Z012.datum679.root
  root2 := Elkies28.K28Z012.datum680.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143647)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60095, by decide⟩ ⟨60096, by decide⟩ ⟨60097, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143647) = [(60095, 2), (60096, 2), (60097, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum678 ∈ Elkies28.K28C300.rawData := by simp [Elkies28.K28C300.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum679 ∈ Elkies28.K28C300.rawData := by simp [Elkies28.K28C300.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum680 ∈ Elkies28.K28C300.rawData := by simp [Elkies28.K28C300.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum678 (mem300 Elkies28.K28Z012.datum678 hm0) ⟨60095, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum679 (mem300 Elkies28.K28Z012.datum679 hm1) ⟨60096, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum680 (mem300 Elkies28.K28Z012.datum680 hm2) ⟨60097, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143647

def part000 : List (Fin 149155) := [rowFin 143548, rowFin 143549, rowFin 143550, rowFin 143551, rowFin 143552, rowFin 143553, rowFin 143554, rowFin 143555, rowFin 143556, rowFin 143557]

def part001 : List (Fin 149155) := [rowFin 143558, rowFin 143559, rowFin 143560, rowFin 143561, rowFin 143562, rowFin 143563, rowFin 143564, rowFin 143565, rowFin 143566, rowFin 143567]

def part002 : List (Fin 149155) := [rowFin 143568, rowFin 143569, rowFin 143570, rowFin 143571, rowFin 143572, rowFin 143573, rowFin 143574, rowFin 143575, rowFin 143576, rowFin 143577]

def part003 : List (Fin 149155) := [rowFin 143578, rowFin 143579, rowFin 143580, rowFin 143581, rowFin 143582, rowFin 143583, rowFin 143584, rowFin 143585, rowFin 143586, rowFin 143587]

def part004 : List (Fin 149155) := [rowFin 143588, rowFin 143589, rowFin 143590, rowFin 143591, rowFin 143592, rowFin 143593, rowFin 143594, rowFin 143595, rowFin 143596, rowFin 143597]

def part005 : List (Fin 149155) := [rowFin 143598, rowFin 143599, rowFin 143600, rowFin 143601, rowFin 143602, rowFin 143603, rowFin 143604, rowFin 143605, rowFin 143606, rowFin 143607]

def part006 : List (Fin 149155) := [rowFin 143608, rowFin 143609, rowFin 143610, rowFin 143611, rowFin 143612, rowFin 143613, rowFin 143614, rowFin 143615, rowFin 143616, rowFin 143617]

def part007 : List (Fin 149155) := [rowFin 143618, rowFin 143619, rowFin 143620, rowFin 143621, rowFin 143622, rowFin 143623, rowFin 143624, rowFin 143625, rowFin 143626, rowFin 143627]

def part008 : List (Fin 149155) := [rowFin 143628, rowFin 143629, rowFin 143630, rowFin 143631, rowFin 143632, rowFin 143633, rowFin 143634, rowFin 143635, rowFin 143636, rowFin 143637]

def part009 : List (Fin 149155) := [rowFin 143638, rowFin 143639, rowFin 143640, rowFin 143641, rowFin 143642, rowFin 143643, rowFin 143644, rowFin 143645, rowFin 143646, rowFin 143647]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143548.done (And.intro Row143549.done (And.intro Row143550.done (And.intro Row143551.done (And.intro Row143552.done (And.intro Row143553.done (And.intro Row143554.done (And.intro Row143555.done (And.intro Row143556.done (Row143557.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143558.done (And.intro Row143559.done (And.intro Row143560.done (And.intro Row143561.done (And.intro Row143562.done (And.intro Row143563.done (And.intro Row143564.done (And.intro Row143565.done (And.intro Row143566.done (Row143567.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143568.done (And.intro Row143569.done (And.intro Row143570.done (And.intro Row143571.done (And.intro Row143572.done (And.intro Row143573.done (And.intro Row143574.done (And.intro Row143575.done (And.intro Row143576.done (Row143577.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143578.done (And.intro Row143579.done (And.intro Row143580.done (And.intro Row143581.done (And.intro Row143582.done (And.intro Row143583.done (And.intro Row143584.done (And.intro Row143585.done (And.intro Row143586.done (Row143587.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143588.done (And.intro Row143589.done (And.intro Row143590.done (And.intro Row143591.done (And.intro Row143592.done (And.intro Row143593.done (And.intro Row143594.done (And.intro Row143595.done (And.intro Row143596.done (Row143597.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143598.done (And.intro Row143599.done (And.intro Row143600.done (And.intro Row143601.done (And.intro Row143602.done (And.intro Row143603.done (And.intro Row143604.done (And.intro Row143605.done (And.intro Row143606.done (Row143607.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143608.done (And.intro Row143609.done (And.intro Row143610.done (And.intro Row143611.done (And.intro Row143612.done (And.intro Row143613.done (And.intro Row143614.done (And.intro Row143615.done (And.intro Row143616.done (Row143617.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143618.done (And.intro Row143619.done (And.intro Row143620.done (And.intro Row143621.done (And.intro Row143622.done (And.intro Row143623.done (And.intro Row143624.done (And.intro Row143625.done (And.intro Row143626.done (Row143627.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143628.done (And.intro Row143629.done (And.intro Row143630.done (And.intro Row143631.done (And.intro Row143632.done (And.intro Row143633.done (And.intro Row143634.done (And.intro Row143635.done (And.intro Row143636.done (Row143637.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143638.done (And.intro Row143639.done (And.intro Row143640.done (And.intro Row143641.done (And.intro Row143642.done (And.intro Row143643.done (And.intro Row143644.done (And.intro Row143645.done (And.intro Row143646.done (Row143647.done)))))))))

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
end Elkies28.ScalarShards.G100
