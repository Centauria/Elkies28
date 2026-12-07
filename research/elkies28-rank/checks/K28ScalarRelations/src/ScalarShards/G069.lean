import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Q058
import roots.K28Q059

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G069
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem203 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C203.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N003.rawData,
    Elkies28.K28T00N025.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))))

private lemma mem204 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C204.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N003.rawData,
    Elkies28.K28T00N025.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))

private lemma mem205 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C205.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N003.rawData,
    Elkies28.K28T00N025.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))

private lemma mem206 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C206.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N003.rawData,
    Elkies28.K28T00N025.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr h)))))))))))))))))

namespace Row140448
local instance : Fact (Nat.Prime 490003) := ⟨Elkies28.K28Q058.datum066.prime⟩
noncomputable def split : SplitData 490003 where
  t0 := Elkies28.K28Q058.datum066.translatedRoot
  t1 := Elkies28.K28Q058.datum067.translatedRoot
  t2 := Elkies28.K28Q058.datum068.translatedRoot
  exponent := Elkies28.K28Q058.datum066.exponent
  root0 := Elkies28.K28Q058.datum066.root
  root1 := Elkies28.K28Q058.datum067.root
  root2 := Elkies28.K28Q058.datum068.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140448)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40683, by decide⟩ ⟨40684, by decide⟩ ⟨40685, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140448) = [(40683, 2), (40684, 2), (40685, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum066 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum067 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum068 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q058.datum066 (mem203 Elkies28.K28Q058.datum066 hm0) ⟨40683, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum067 (mem203 Elkies28.K28Q058.datum067 hm1) ⟨40684, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum068 (mem203 Elkies28.K28Q058.datum068 hm2) ⟨40685, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140448

namespace Row140449
local instance : Fact (Nat.Prime 490249) := ⟨Elkies28.K28Q058.datum081.prime⟩
noncomputable def split : SplitData 490249 where
  t0 := Elkies28.K28Q058.datum081.translatedRoot
  t1 := Elkies28.K28Q058.datum082.translatedRoot
  t2 := Elkies28.K28Q058.datum083.translatedRoot
  exponent := Elkies28.K28Q058.datum081.exponent
  root0 := Elkies28.K28Q058.datum081.root
  root1 := Elkies28.K28Q058.datum082.root
  root2 := Elkies28.K28Q058.datum083.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140449)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40698, by decide⟩ ⟨40699, by decide⟩ ⟨40700, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140449) = [(40698, 2), (40699, 2), (40700, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum081 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum082 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum083 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q058.datum081 (mem203 Elkies28.K28Q058.datum081 hm0) ⟨40698, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum082 (mem203 Elkies28.K28Q058.datum082 hm1) ⟨40699, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum083 (mem203 Elkies28.K28Q058.datum083 hm2) ⟨40700, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140449

namespace Row140450
local instance : Fact (Nat.Prime 490283) := ⟨Elkies28.K28Q058.datum087.prime⟩
noncomputable def split : SplitData 490283 where
  t0 := Elkies28.K28Q058.datum087.translatedRoot
  t1 := Elkies28.K28Q058.datum088.translatedRoot
  t2 := Elkies28.K28Q058.datum089.translatedRoot
  exponent := Elkies28.K28Q058.datum087.exponent
  root0 := Elkies28.K28Q058.datum087.root
  root1 := Elkies28.K28Q058.datum088.root
  root2 := Elkies28.K28Q058.datum089.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140450)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40704, by decide⟩ ⟨40705, by decide⟩ ⟨40706, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140450) = [(40704, 2), (40705, 2), (40706, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum087 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum088 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum089 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q058.datum087 (mem203 Elkies28.K28Q058.datum087 hm0) ⟨40704, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum088 (mem203 Elkies28.K28Q058.datum088 hm1) ⟨40705, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum089 (mem203 Elkies28.K28Q058.datum089 hm2) ⟨40706, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140450

namespace Row140451
local instance : Fact (Nat.Prime 490493) := ⟨Elkies28.K28Q058.datum095.prime⟩
noncomputable def split : SplitData 490493 where
  t0 := Elkies28.K28Q058.datum095.translatedRoot
  t1 := Elkies28.K28Q058.datum096.translatedRoot
  t2 := Elkies28.K28Q058.datum097.translatedRoot
  exponent := Elkies28.K28Q058.datum095.exponent
  root0 := Elkies28.K28Q058.datum095.root
  root1 := Elkies28.K28Q058.datum096.root
  root2 := Elkies28.K28Q058.datum097.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140451)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40712, by decide⟩ ⟨40713, by decide⟩ ⟨40714, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140451) = [(40712, 2), (40713, 2), (40714, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum095 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum096 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum097 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q058.datum095 (mem203 Elkies28.K28Q058.datum095 hm0) ⟨40712, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum096 (mem203 Elkies28.K28Q058.datum096 hm1) ⟨40713, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum097 (mem203 Elkies28.K28Q058.datum097 hm2) ⟨40714, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140451

namespace Row140452
local instance : Fact (Nat.Prime 490661) := ⟨Elkies28.K28Q058.datum106.prime⟩
noncomputable def split : SplitData 490661 where
  t0 := Elkies28.K28Q058.datum106.translatedRoot
  t1 := Elkies28.K28Q058.datum107.translatedRoot
  t2 := Elkies28.K28Q058.datum108.translatedRoot
  exponent := Elkies28.K28Q058.datum106.exponent
  root0 := Elkies28.K28Q058.datum106.root
  root1 := Elkies28.K28Q058.datum107.root
  root2 := Elkies28.K28Q058.datum108.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140452)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40723, by decide⟩ ⟨40724, by decide⟩ ⟨40725, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140452) = [(40723, 2), (40724, 2), (40725, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum106 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum107 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum108 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q058.datum106 (mem203 Elkies28.K28Q058.datum106 hm0) ⟨40723, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum107 (mem203 Elkies28.K28Q058.datum107 hm1) ⟨40724, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum108 (mem203 Elkies28.K28Q058.datum108 hm2) ⟨40725, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140452

namespace Row140453
local instance : Fact (Nat.Prime 490697) := ⟨Elkies28.K28Q058.datum110.prime⟩
noncomputable def split : SplitData 490697 where
  t0 := Elkies28.K28Q058.datum110.translatedRoot
  t1 := Elkies28.K28Q058.datum111.translatedRoot
  t2 := Elkies28.K28Q058.datum112.translatedRoot
  exponent := Elkies28.K28Q058.datum110.exponent
  root0 := Elkies28.K28Q058.datum110.root
  root1 := Elkies28.K28Q058.datum111.root
  root2 := Elkies28.K28Q058.datum112.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140453)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40727, by decide⟩ ⟨40728, by decide⟩ ⟨40729, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140453) = [(40727, 2), (40728, 2), (40729, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum110 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum111 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum112 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q058.datum110 (mem203 Elkies28.K28Q058.datum110 hm0) ⟨40727, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum111 (mem203 Elkies28.K28Q058.datum111 hm1) ⟨40728, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum112 (mem203 Elkies28.K28Q058.datum112 hm2) ⟨40729, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140453

namespace Row140454
local instance : Fact (Nat.Prime 490769) := ⟨Elkies28.K28Q058.datum114.prime⟩
noncomputable def split : SplitData 490769 where
  t0 := Elkies28.K28Q058.datum114.translatedRoot
  t1 := Elkies28.K28Q058.datum115.translatedRoot
  t2 := Elkies28.K28Q058.datum116.translatedRoot
  exponent := Elkies28.K28Q058.datum114.exponent
  root0 := Elkies28.K28Q058.datum114.root
  root1 := Elkies28.K28Q058.datum115.root
  root2 := Elkies28.K28Q058.datum116.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140454)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40731, by decide⟩ ⟨40732, by decide⟩ ⟨40733, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140454) = [(40731, 2), (40732, 2), (40733, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum114 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum115 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum116 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q058.datum114 (mem203 Elkies28.K28Q058.datum114 hm0) ⟨40731, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum115 (mem203 Elkies28.K28Q058.datum115 hm1) ⟨40732, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum116 (mem203 Elkies28.K28Q058.datum116 hm2) ⟨40733, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140454

namespace Row140455
local instance : Fact (Nat.Prime 490829) := ⟨Elkies28.K28Q058.datum118.prime⟩
noncomputable def split : SplitData 490829 where
  t0 := Elkies28.K28Q058.datum118.translatedRoot
  t1 := Elkies28.K28Q058.datum119.translatedRoot
  t2 := Elkies28.K28Q058.datum120.translatedRoot
  exponent := Elkies28.K28Q058.datum118.exponent
  root0 := Elkies28.K28Q058.datum118.root
  root1 := Elkies28.K28Q058.datum119.root
  root2 := Elkies28.K28Q058.datum120.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140455)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40735, by decide⟩ ⟨40736, by decide⟩ ⟨40737, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140455) = [(40735, 2), (40736, 2), (40737, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum118 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum119 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum120 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q058.datum118 (mem203 Elkies28.K28Q058.datum118 hm0) ⟨40735, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum119 (mem203 Elkies28.K28Q058.datum119 hm1) ⟨40736, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum120 (mem203 Elkies28.K28Q058.datum120 hm2) ⟨40737, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140455

namespace Row140456
local instance : Fact (Nat.Prime 490913) := ⟨Elkies28.K28Q058.datum124.prime⟩
noncomputable def split : SplitData 490913 where
  t0 := Elkies28.K28Q058.datum124.translatedRoot
  t1 := Elkies28.K28Q058.datum125.translatedRoot
  t2 := Elkies28.K28Q058.datum126.translatedRoot
  exponent := Elkies28.K28Q058.datum124.exponent
  root0 := Elkies28.K28Q058.datum124.root
  root1 := Elkies28.K28Q058.datum125.root
  root2 := Elkies28.K28Q058.datum126.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140456)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40741, by decide⟩ ⟨40742, by decide⟩ ⟨40743, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140456) = [(40741, 2), (40742, 2), (40743, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum124 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum125 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum126 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q058.datum124 (mem203 Elkies28.K28Q058.datum124 hm0) ⟨40741, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum125 (mem203 Elkies28.K28Q058.datum125 hm1) ⟨40742, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum126 (mem203 Elkies28.K28Q058.datum126 hm2) ⟨40743, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140456

namespace Row140457
local instance : Fact (Nat.Prime 490921) := ⟨Elkies28.K28Q058.datum127.prime⟩
noncomputable def split : SplitData 490921 where
  t0 := Elkies28.K28Q058.datum127.translatedRoot
  t1 := Elkies28.K28Q058.datum128.translatedRoot
  t2 := Elkies28.K28Q058.datum129.translatedRoot
  exponent := Elkies28.K28Q058.datum127.exponent
  root0 := Elkies28.K28Q058.datum127.root
  root1 := Elkies28.K28Q058.datum128.root
  root2 := Elkies28.K28Q058.datum129.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140457)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40744, by decide⟩ ⟨40745, by decide⟩ ⟨40746, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140457) = [(40744, 2), (40745, 2), (40746, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum127 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum128 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum129 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q058.datum127 (mem203 Elkies28.K28Q058.datum127 hm0) ⟨40744, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum128 (mem203 Elkies28.K28Q058.datum128 hm1) ⟨40745, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum129 (mem203 Elkies28.K28Q058.datum129 hm2) ⟨40746, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140457

namespace Row140458
local instance : Fact (Nat.Prime 490949) := ⟨Elkies28.K28Q058.datum131.prime⟩
noncomputable def split : SplitData 490949 where
  t0 := Elkies28.K28Q058.datum131.translatedRoot
  t1 := Elkies28.K28Q058.datum132.translatedRoot
  t2 := Elkies28.K28Q058.datum133.translatedRoot
  exponent := Elkies28.K28Q058.datum131.exponent
  root0 := Elkies28.K28Q058.datum131.root
  root1 := Elkies28.K28Q058.datum132.root
  root2 := Elkies28.K28Q058.datum133.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140458)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40748, by decide⟩ ⟨40749, by decide⟩ ⟨40750, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140458) = [(40748, 2), (40749, 2), (40750, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum131 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum132 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum133 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q058.datum131 (mem203 Elkies28.K28Q058.datum131 hm0) ⟨40748, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum132 (mem203 Elkies28.K28Q058.datum132 hm1) ⟨40749, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum133 (mem203 Elkies28.K28Q058.datum133 hm2) ⟨40750, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140458

namespace Row140459
local instance : Fact (Nat.Prime 490967) := ⟨Elkies28.K28Q058.datum136.prime⟩
noncomputable def split : SplitData 490967 where
  t0 := Elkies28.K28Q058.datum136.translatedRoot
  t1 := Elkies28.K28Q058.datum137.translatedRoot
  t2 := Elkies28.K28Q058.datum138.translatedRoot
  exponent := Elkies28.K28Q058.datum136.exponent
  root0 := Elkies28.K28Q058.datum136.root
  root1 := Elkies28.K28Q058.datum137.root
  root2 := Elkies28.K28Q058.datum138.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140459)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40753, by decide⟩ ⟨40754, by decide⟩ ⟨40755, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140459) = [(40753, 2), (40754, 2), (40755, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum136 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum137 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum138 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q058.datum136 (mem203 Elkies28.K28Q058.datum136 hm0) ⟨40753, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum137 (mem203 Elkies28.K28Q058.datum137 hm1) ⟨40754, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum138 (mem203 Elkies28.K28Q058.datum138 hm2) ⟨40755, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140459

namespace Row140460
local instance : Fact (Nat.Prime 491039) := ⟨Elkies28.K28Q058.datum140.prime⟩
noncomputable def split : SplitData 491039 where
  t0 := Elkies28.K28Q058.datum140.translatedRoot
  t1 := Elkies28.K28Q058.datum141.translatedRoot
  t2 := Elkies28.K28Q058.datum142.translatedRoot
  exponent := Elkies28.K28Q058.datum140.exponent
  root0 := Elkies28.K28Q058.datum140.root
  root1 := Elkies28.K28Q058.datum141.root
  root2 := Elkies28.K28Q058.datum142.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140460)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40757, by decide⟩ ⟨40758, by decide⟩ ⟨40759, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140460) = [(40757, 2), (40758, 2), (40759, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum140 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum141 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum142 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q058.datum140 (mem203 Elkies28.K28Q058.datum140 hm0) ⟨40757, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum141 (mem203 Elkies28.K28Q058.datum141 hm1) ⟨40758, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum142 (mem203 Elkies28.K28Q058.datum142 hm2) ⟨40759, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140460

namespace Row140461
local instance : Fact (Nat.Prime 491083) := ⟨Elkies28.K28Q058.datum145.prime⟩
noncomputable def split : SplitData 491083 where
  t0 := Elkies28.K28Q058.datum145.translatedRoot
  t1 := Elkies28.K28Q058.datum146.translatedRoot
  t2 := Elkies28.K28Q058.datum147.translatedRoot
  exponent := Elkies28.K28Q058.datum145.exponent
  root0 := Elkies28.K28Q058.datum145.root
  root1 := Elkies28.K28Q058.datum146.root
  root2 := Elkies28.K28Q058.datum147.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140461)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40762, by decide⟩ ⟨40763, by decide⟩ ⟨40764, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140461) = [(40762, 2), (40763, 2), (40764, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum145 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum146 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum147 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q058.datum145 (mem203 Elkies28.K28Q058.datum145 hm0) ⟨40762, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum146 (mem203 Elkies28.K28Q058.datum146 hm1) ⟨40763, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum147 (mem203 Elkies28.K28Q058.datum147 hm2) ⟨40764, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140461

namespace Row140462
local instance : Fact (Nat.Prime 491129) := ⟨Elkies28.K28Q058.datum148.prime⟩
noncomputable def split : SplitData 491129 where
  t0 := Elkies28.K28Q058.datum148.translatedRoot
  t1 := Elkies28.K28Q058.datum149.translatedRoot
  t2 := Elkies28.K28Q058.datum150.translatedRoot
  exponent := Elkies28.K28Q058.datum148.exponent
  root0 := Elkies28.K28Q058.datum148.root
  root1 := Elkies28.K28Q058.datum149.root
  root2 := Elkies28.K28Q058.datum150.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140462)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40765, by decide⟩ ⟨40766, by decide⟩ ⟨40767, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140462) = [(40765, 2), (40766, 2), (40767, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum148 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum149 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum150 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q058.datum148 (mem203 Elkies28.K28Q058.datum148 hm0) ⟨40765, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum149 (mem203 Elkies28.K28Q058.datum149 hm1) ⟨40766, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum150 (mem203 Elkies28.K28Q058.datum150 hm2) ⟨40767, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140462

namespace Row140463
local instance : Fact (Nat.Prime 491279) := ⟨Elkies28.K28Q058.datum155.prime⟩
noncomputable def split : SplitData 491279 where
  t0 := Elkies28.K28Q058.datum155.translatedRoot
  t1 := Elkies28.K28Q058.datum156.translatedRoot
  t2 := Elkies28.K28Q058.datum157.translatedRoot
  exponent := Elkies28.K28Q058.datum155.exponent
  root0 := Elkies28.K28Q058.datum155.root
  root1 := Elkies28.K28Q058.datum156.root
  root2 := Elkies28.K28Q058.datum157.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140463)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40772, by decide⟩ ⟨40773, by decide⟩ ⟨40774, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140463) = [(40772, 2), (40773, 2), (40774, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum155 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum156 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum157 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q058.datum155 (mem203 Elkies28.K28Q058.datum155 hm0) ⟨40772, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum156 (mem203 Elkies28.K28Q058.datum156 hm1) ⟨40773, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum157 (mem203 Elkies28.K28Q058.datum157 hm2) ⟨40774, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140463

namespace Row140464
local instance : Fact (Nat.Prime 491357) := ⟨Elkies28.K28Q058.datum161.prime⟩
noncomputable def split : SplitData 491357 where
  t0 := Elkies28.K28Q058.datum161.translatedRoot
  t1 := Elkies28.K28Q058.datum162.translatedRoot
  t2 := Elkies28.K28Q058.datum163.translatedRoot
  exponent := Elkies28.K28Q058.datum161.exponent
  root0 := Elkies28.K28Q058.datum161.root
  root1 := Elkies28.K28Q058.datum162.root
  root2 := Elkies28.K28Q058.datum163.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140464)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40778, by decide⟩ ⟨40779, by decide⟩ ⟨40780, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140464) = [(40778, 2), (40779, 2), (40780, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum161 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum162 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum163 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q058.datum161 (mem203 Elkies28.K28Q058.datum161 hm0) ⟨40778, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum162 (mem203 Elkies28.K28Q058.datum162 hm1) ⟨40779, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum163 (mem203 Elkies28.K28Q058.datum163 hm2) ⟨40780, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140464

namespace Row140465
local instance : Fact (Nat.Prime 491377) := ⟨Elkies28.K28Q058.datum165.prime⟩
noncomputable def split : SplitData 491377 where
  t0 := Elkies28.K28Q058.datum165.translatedRoot
  t1 := Elkies28.K28Q058.datum166.translatedRoot
  t2 := Elkies28.K28Q058.datum167.translatedRoot
  exponent := Elkies28.K28Q058.datum165.exponent
  root0 := Elkies28.K28Q058.datum165.root
  root1 := Elkies28.K28Q058.datum166.root
  root2 := Elkies28.K28Q058.datum167.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140465)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40782, by decide⟩ ⟨40783, by decide⟩ ⟨40784, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140465) = [(40782, 2), (40783, 2), (40784, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum165 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum166 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum167 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q058.datum165 (mem203 Elkies28.K28Q058.datum165 hm0) ⟨40782, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum166 (mem203 Elkies28.K28Q058.datum166 hm1) ⟨40783, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum167 (mem203 Elkies28.K28Q058.datum167 hm2) ⟨40784, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140465

namespace Row140466
local instance : Fact (Nat.Prime 491423) := ⟨Elkies28.K28Q058.datum168.prime⟩
noncomputable def split : SplitData 491423 where
  t0 := Elkies28.K28Q058.datum168.translatedRoot
  t1 := Elkies28.K28Q058.datum169.translatedRoot
  t2 := Elkies28.K28Q058.datum170.translatedRoot
  exponent := Elkies28.K28Q058.datum168.exponent
  root0 := Elkies28.K28Q058.datum168.root
  root1 := Elkies28.K28Q058.datum169.root
  root2 := Elkies28.K28Q058.datum170.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140466)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40785, by decide⟩ ⟨40786, by decide⟩ ⟨40787, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140466) = [(40785, 2), (40786, 2), (40787, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum168 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum169 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum170 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q058.datum168 (mem203 Elkies28.K28Q058.datum168 hm0) ⟨40785, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum169 (mem203 Elkies28.K28Q058.datum169 hm1) ⟨40786, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum170 (mem203 Elkies28.K28Q058.datum170 hm2) ⟨40787, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140466

namespace Row140467
local instance : Fact (Nat.Prime 491483) := ⟨Elkies28.K28Q058.datum172.prime⟩
noncomputable def split : SplitData 491483 where
  t0 := Elkies28.K28Q058.datum172.translatedRoot
  t1 := Elkies28.K28Q058.datum173.translatedRoot
  t2 := Elkies28.K28Q058.datum174.translatedRoot
  exponent := Elkies28.K28Q058.datum172.exponent
  root0 := Elkies28.K28Q058.datum172.root
  root1 := Elkies28.K28Q058.datum173.root
  root2 := Elkies28.K28Q058.datum174.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140467)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40789, by decide⟩ ⟨40790, by decide⟩ ⟨40791, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140467) = [(40789, 2), (40790, 2), (40791, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum172 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum173 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum174 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q058.datum172 (mem203 Elkies28.K28Q058.datum172 hm0) ⟨40789, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum173 (mem203 Elkies28.K28Q058.datum173 hm1) ⟨40790, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum174 (mem203 Elkies28.K28Q058.datum174 hm2) ⟨40791, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140467

namespace Row140468
local instance : Fact (Nat.Prime 491489) := ⟨Elkies28.K28Q058.datum175.prime⟩
noncomputable def split : SplitData 491489 where
  t0 := Elkies28.K28Q058.datum175.translatedRoot
  t1 := Elkies28.K28Q058.datum176.translatedRoot
  t2 := Elkies28.K28Q058.datum177.translatedRoot
  exponent := Elkies28.K28Q058.datum175.exponent
  root0 := Elkies28.K28Q058.datum175.root
  root1 := Elkies28.K28Q058.datum176.root
  root2 := Elkies28.K28Q058.datum177.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140468)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40792, by decide⟩ ⟨40793, by decide⟩ ⟨40794, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140468) = [(40792, 2), (40793, 2), (40794, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum175 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum176 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum177 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q058.datum175 (mem203 Elkies28.K28Q058.datum175 hm0) ⟨40792, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum176 (mem203 Elkies28.K28Q058.datum176 hm1) ⟨40793, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum177 (mem203 Elkies28.K28Q058.datum177 hm2) ⟨40794, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140468

namespace Row140469
local instance : Fact (Nat.Prime 491501) := ⟨Elkies28.K28Q058.datum179.prime⟩
noncomputable def split : SplitData 491501 where
  t0 := Elkies28.K28Q058.datum179.translatedRoot
  t1 := Elkies28.K28Q058.datum180.translatedRoot
  t2 := Elkies28.K28Q058.datum181.translatedRoot
  exponent := Elkies28.K28Q058.datum179.exponent
  root0 := Elkies28.K28Q058.datum179.root
  root1 := Elkies28.K28Q058.datum180.root
  root2 := Elkies28.K28Q058.datum181.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140469)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40796, by decide⟩ ⟨40797, by decide⟩ ⟨40798, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140469) = [(40796, 2), (40797, 2), (40798, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum179 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum180 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum181 ∈ Elkies28.K28C203.rawData := by simp [Elkies28.K28C203.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q058.datum179 (mem203 Elkies28.K28Q058.datum179 hm0) ⟨40796, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum180 (mem203 Elkies28.K28Q058.datum180 hm1) ⟨40797, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum181 (mem203 Elkies28.K28Q058.datum181 hm2) ⟨40798, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140469

namespace Row140470
local instance : Fact (Nat.Prime 491633) := ⟨Elkies28.K28Q058.datum191.prime⟩
noncomputable def split : SplitData 491633 where
  t0 := Elkies28.K28Q058.datum191.translatedRoot
  t1 := Elkies28.K28Q058.datum192.translatedRoot
  t2 := Elkies28.K28Q058.datum193.translatedRoot
  exponent := Elkies28.K28Q058.datum191.exponent
  root0 := Elkies28.K28Q058.datum191.root
  root1 := Elkies28.K28Q058.datum192.root
  root2 := Elkies28.K28Q058.datum193.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140470)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40808, by decide⟩ ⟨40809, by decide⟩ ⟨40810, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140470) = [(40808, 2), (40809, 2), (40810, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum191 ∈ Elkies28.K28C204.rawData := by simp [Elkies28.K28C204.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum192 ∈ Elkies28.K28C204.rawData := by simp [Elkies28.K28C204.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum193 ∈ Elkies28.K28C204.rawData := by simp [Elkies28.K28C204.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q058.datum191 (mem204 Elkies28.K28Q058.datum191 hm0) ⟨40808, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum192 (mem204 Elkies28.K28Q058.datum192 hm1) ⟨40809, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum193 (mem204 Elkies28.K28Q058.datum193 hm2) ⟨40810, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140470

namespace Row140471
local instance : Fact (Nat.Prime 491707) := ⟨Elkies28.K28Q058.datum195.prime⟩
noncomputable def split : SplitData 491707 where
  t0 := Elkies28.K28Q058.datum195.translatedRoot
  t1 := Elkies28.K28Q058.datum196.translatedRoot
  t2 := Elkies28.K28Q058.datum197.translatedRoot
  exponent := Elkies28.K28Q058.datum195.exponent
  root0 := Elkies28.K28Q058.datum195.root
  root1 := Elkies28.K28Q058.datum196.root
  root2 := Elkies28.K28Q058.datum197.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140471)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40812, by decide⟩ ⟨40813, by decide⟩ ⟨40814, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140471) = [(40812, 2), (40813, 2), (40814, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum195 ∈ Elkies28.K28C204.rawData := by simp [Elkies28.K28C204.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum196 ∈ Elkies28.K28C204.rawData := by simp [Elkies28.K28C204.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum197 ∈ Elkies28.K28C204.rawData := by simp [Elkies28.K28C204.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q058.datum195 (mem204 Elkies28.K28Q058.datum195 hm0) ⟨40812, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum196 (mem204 Elkies28.K28Q058.datum196 hm1) ⟨40813, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum197 (mem204 Elkies28.K28Q058.datum197 hm2) ⟨40814, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140471

namespace Row140472
local instance : Fact (Nat.Prime 491797) := ⟨Elkies28.K28Q058.datum201.prime⟩
noncomputable def split : SplitData 491797 where
  t0 := Elkies28.K28Q058.datum201.translatedRoot
  t1 := Elkies28.K28Q058.datum202.translatedRoot
  t2 := Elkies28.K28Q058.datum203.translatedRoot
  exponent := Elkies28.K28Q058.datum201.exponent
  root0 := Elkies28.K28Q058.datum201.root
  root1 := Elkies28.K28Q058.datum202.root
  root2 := Elkies28.K28Q058.datum203.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140472)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40818, by decide⟩ ⟨40819, by decide⟩ ⟨40820, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140472) = [(40818, 2), (40819, 2), (40820, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum201 ∈ Elkies28.K28C204.rawData := by simp [Elkies28.K28C204.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum202 ∈ Elkies28.K28C204.rawData := by simp [Elkies28.K28C204.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum203 ∈ Elkies28.K28C204.rawData := by simp [Elkies28.K28C204.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q058.datum201 (mem204 Elkies28.K28Q058.datum201 hm0) ⟨40818, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum202 (mem204 Elkies28.K28Q058.datum202 hm1) ⟨40819, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum203 (mem204 Elkies28.K28Q058.datum203 hm2) ⟨40820, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140472

namespace Row140473
local instance : Fact (Nat.Prime 491837) := ⟨Elkies28.K28Q058.datum206.prime⟩
noncomputable def split : SplitData 491837 where
  t0 := Elkies28.K28Q058.datum206.translatedRoot
  t1 := Elkies28.K28Q058.datum207.translatedRoot
  t2 := Elkies28.K28Q058.datum208.translatedRoot
  exponent := Elkies28.K28Q058.datum206.exponent
  root0 := Elkies28.K28Q058.datum206.root
  root1 := Elkies28.K28Q058.datum207.root
  root2 := Elkies28.K28Q058.datum208.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140473)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40823, by decide⟩ ⟨40824, by decide⟩ ⟨40825, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140473) = [(40823, 2), (40824, 2), (40825, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum206 ∈ Elkies28.K28C204.rawData := by simp [Elkies28.K28C204.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum207 ∈ Elkies28.K28C204.rawData := by simp [Elkies28.K28C204.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum208 ∈ Elkies28.K28C204.rawData := by simp [Elkies28.K28C204.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q058.datum206 (mem204 Elkies28.K28Q058.datum206 hm0) ⟨40823, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum207 (mem204 Elkies28.K28Q058.datum207 hm1) ⟨40824, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum208 (mem204 Elkies28.K28Q058.datum208 hm2) ⟨40825, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140473

namespace Row140474
local instance : Fact (Nat.Prime 491923) := ⟨Elkies28.K28Q058.datum211.prime⟩
noncomputable def split : SplitData 491923 where
  t0 := Elkies28.K28Q058.datum211.translatedRoot
  t1 := Elkies28.K28Q058.datum212.translatedRoot
  t2 := Elkies28.K28Q058.datum213.translatedRoot
  exponent := Elkies28.K28Q058.datum211.exponent
  root0 := Elkies28.K28Q058.datum211.root
  root1 := Elkies28.K28Q058.datum212.root
  root2 := Elkies28.K28Q058.datum213.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140474)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40828, by decide⟩ ⟨40829, by decide⟩ ⟨40830, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140474) = [(40828, 2), (40829, 2), (40830, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum211 ∈ Elkies28.K28C204.rawData := by simp [Elkies28.K28C204.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum212 ∈ Elkies28.K28C204.rawData := by simp [Elkies28.K28C204.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum213 ∈ Elkies28.K28C204.rawData := by simp [Elkies28.K28C204.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q058.datum211 (mem204 Elkies28.K28Q058.datum211 hm0) ⟨40828, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum212 (mem204 Elkies28.K28Q058.datum212 hm1) ⟨40829, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum213 (mem204 Elkies28.K28Q058.datum213 hm2) ⟨40830, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140474

namespace Row140475
local instance : Fact (Nat.Prime 492113) := ⟨Elkies28.K28Q058.datum223.prime⟩
noncomputable def split : SplitData 492113 where
  t0 := Elkies28.K28Q058.datum223.translatedRoot
  t1 := Elkies28.K28Q058.datum224.translatedRoot
  t2 := Elkies28.K28Q058.datum225.translatedRoot
  exponent := Elkies28.K28Q058.datum223.exponent
  root0 := Elkies28.K28Q058.datum223.root
  root1 := Elkies28.K28Q058.datum224.root
  root2 := Elkies28.K28Q058.datum225.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140475)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40840, by decide⟩ ⟨40841, by decide⟩ ⟨40842, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140475) = [(40840, 2), (40841, 2), (40842, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum223 ∈ Elkies28.K28C204.rawData := by simp [Elkies28.K28C204.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum224 ∈ Elkies28.K28C204.rawData := by simp [Elkies28.K28C204.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum225 ∈ Elkies28.K28C204.rawData := by simp [Elkies28.K28C204.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q058.datum223 (mem204 Elkies28.K28Q058.datum223 hm0) ⟨40840, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum224 (mem204 Elkies28.K28Q058.datum224 hm1) ⟨40841, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum225 (mem204 Elkies28.K28Q058.datum225 hm2) ⟨40842, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140475

namespace Row140476
local instance : Fact (Nat.Prime 492227) := ⟨Elkies28.K28Q058.datum226.prime⟩
noncomputable def split : SplitData 492227 where
  t0 := Elkies28.K28Q058.datum226.translatedRoot
  t1 := Elkies28.K28Q058.datum227.translatedRoot
  t2 := Elkies28.K28Q058.datum228.translatedRoot
  exponent := Elkies28.K28Q058.datum226.exponent
  root0 := Elkies28.K28Q058.datum226.root
  root1 := Elkies28.K28Q058.datum227.root
  root2 := Elkies28.K28Q058.datum228.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140476)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40843, by decide⟩ ⟨40844, by decide⟩ ⟨40845, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140476) = [(40843, 2), (40844, 2), (40845, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum226 ∈ Elkies28.K28C204.rawData := by simp [Elkies28.K28C204.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum227 ∈ Elkies28.K28C204.rawData := by simp [Elkies28.K28C204.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum228 ∈ Elkies28.K28C204.rawData := by simp [Elkies28.K28C204.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q058.datum226 (mem204 Elkies28.K28Q058.datum226 hm0) ⟨40843, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum227 (mem204 Elkies28.K28Q058.datum227 hm1) ⟨40844, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum228 (mem204 Elkies28.K28Q058.datum228 hm2) ⟨40845, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140476

namespace Row140477
local instance : Fact (Nat.Prime 492409) := ⟨Elkies28.K28Q058.datum236.prime⟩
noncomputable def split : SplitData 492409 where
  t0 := Elkies28.K28Q058.datum236.translatedRoot
  t1 := Elkies28.K28Q058.datum237.translatedRoot
  t2 := Elkies28.K28Q058.datum238.translatedRoot
  exponent := Elkies28.K28Q058.datum236.exponent
  root0 := Elkies28.K28Q058.datum236.root
  root1 := Elkies28.K28Q058.datum237.root
  root2 := Elkies28.K28Q058.datum238.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140477)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40853, by decide⟩ ⟨40854, by decide⟩ ⟨40855, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140477) = [(40853, 2), (40854, 2), (40855, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum236 ∈ Elkies28.K28C204.rawData := by simp [Elkies28.K28C204.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum237 ∈ Elkies28.K28C204.rawData := by simp [Elkies28.K28C204.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum238 ∈ Elkies28.K28C204.rawData := by simp [Elkies28.K28C204.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q058.datum236 (mem204 Elkies28.K28Q058.datum236 hm0) ⟨40853, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum237 (mem204 Elkies28.K28Q058.datum237 hm1) ⟨40854, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum238 (mem204 Elkies28.K28Q058.datum238 hm2) ⟨40855, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140477

namespace Row140478
local instance : Fact (Nat.Prime 492467) := ⟨Elkies28.K28Q058.datum242.prime⟩
noncomputable def split : SplitData 492467 where
  t0 := Elkies28.K28Q058.datum242.translatedRoot
  t1 := Elkies28.K28Q058.datum243.translatedRoot
  t2 := Elkies28.K28Q058.datum244.translatedRoot
  exponent := Elkies28.K28Q058.datum242.exponent
  root0 := Elkies28.K28Q058.datum242.root
  root1 := Elkies28.K28Q058.datum243.root
  root2 := Elkies28.K28Q058.datum244.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140478)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40859, by decide⟩ ⟨40860, by decide⟩ ⟨40861, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140478) = [(40859, 2), (40860, 2), (40861, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum242 ∈ Elkies28.K28C204.rawData := by simp [Elkies28.K28C204.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum243 ∈ Elkies28.K28C204.rawData := by simp [Elkies28.K28C204.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum244 ∈ Elkies28.K28C204.rawData := by simp [Elkies28.K28C204.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q058.datum242 (mem204 Elkies28.K28Q058.datum242 hm0) ⟨40859, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum243 (mem204 Elkies28.K28Q058.datum243 hm1) ⟨40860, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum244 (mem204 Elkies28.K28Q058.datum244 hm2) ⟨40861, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140478

namespace Row140479
local instance : Fact (Nat.Prime 492619) := ⟨Elkies28.K28Q058.datum249.prime⟩
noncomputable def split : SplitData 492619 where
  t0 := Elkies28.K28Q058.datum249.translatedRoot
  t1 := Elkies28.K28Q058.datum250.translatedRoot
  t2 := Elkies28.K28Q058.datum251.translatedRoot
  exponent := Elkies28.K28Q058.datum249.exponent
  root0 := Elkies28.K28Q058.datum249.root
  root1 := Elkies28.K28Q058.datum250.root
  root2 := Elkies28.K28Q058.datum251.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140479)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40866, by decide⟩ ⟨40867, by decide⟩ ⟨40868, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140479) = [(40866, 2), (40867, 2), (40868, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum249 ∈ Elkies28.K28C204.rawData := by simp [Elkies28.K28C204.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum250 ∈ Elkies28.K28C204.rawData := by simp [Elkies28.K28C204.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum251 ∈ Elkies28.K28C204.rawData := by simp [Elkies28.K28C204.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q058.datum249 (mem204 Elkies28.K28Q058.datum249 hm0) ⟨40866, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum250 (mem204 Elkies28.K28Q058.datum250 hm1) ⟨40867, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum251 (mem204 Elkies28.K28Q058.datum251 hm2) ⟨40868, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140479

namespace Row140480
local instance : Fact (Nat.Prime 492671) := ⟨Elkies28.K28Q058.datum254.prime⟩
noncomputable def split : SplitData 492671 where
  t0 := Elkies28.K28Q058.datum254.translatedRoot
  t1 := Elkies28.K28Q058.datum255.translatedRoot
  t2 := Elkies28.K28Q058.datum256.translatedRoot
  exponent := Elkies28.K28Q058.datum254.exponent
  root0 := Elkies28.K28Q058.datum254.root
  root1 := Elkies28.K28Q058.datum255.root
  root2 := Elkies28.K28Q058.datum256.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140480)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40871, by decide⟩ ⟨40872, by decide⟩ ⟨40873, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140480) = [(40871, 2), (40872, 2), (40873, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum254 ∈ Elkies28.K28C204.rawData := by simp [Elkies28.K28C204.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum255 ∈ Elkies28.K28C204.rawData := by simp [Elkies28.K28C204.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum256 ∈ Elkies28.K28C204.rawData := by simp [Elkies28.K28C204.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q058.datum254 (mem204 Elkies28.K28Q058.datum254 hm0) ⟨40871, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum255 (mem204 Elkies28.K28Q058.datum255 hm1) ⟨40872, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum256 (mem204 Elkies28.K28Q058.datum256 hm2) ⟨40873, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140480

namespace Row140481
local instance : Fact (Nat.Prime 492911) := ⟨Elkies28.K28Q058.datum268.prime⟩
noncomputable def split : SplitData 492911 where
  t0 := Elkies28.K28Q058.datum268.translatedRoot
  t1 := Elkies28.K28Q058.datum269.translatedRoot
  t2 := Elkies28.K28Q058.datum270.translatedRoot
  exponent := Elkies28.K28Q058.datum268.exponent
  root0 := Elkies28.K28Q058.datum268.root
  root1 := Elkies28.K28Q058.datum269.root
  root2 := Elkies28.K28Q058.datum270.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140481)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40885, by decide⟩ ⟨40886, by decide⟩ ⟨40887, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140481) = [(40885, 2), (40886, 2), (40887, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum268 ∈ Elkies28.K28C204.rawData := by simp [Elkies28.K28C204.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum269 ∈ Elkies28.K28C204.rawData := by simp [Elkies28.K28C204.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum270 ∈ Elkies28.K28C204.rawData := by simp [Elkies28.K28C204.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q058.datum268 (mem204 Elkies28.K28Q058.datum268 hm0) ⟨40885, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum269 (mem204 Elkies28.K28Q058.datum269 hm1) ⟨40886, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum270 (mem204 Elkies28.K28Q058.datum270 hm2) ⟨40887, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140481

namespace Row140482
local instance : Fact (Nat.Prime 493027) := ⟨Elkies28.K28Q058.datum273.prime⟩
noncomputable def split : SplitData 493027 where
  t0 := Elkies28.K28Q058.datum273.translatedRoot
  t1 := Elkies28.K28Q058.datum274.translatedRoot
  t2 := Elkies28.K28Q058.datum275.translatedRoot
  exponent := Elkies28.K28Q058.datum273.exponent
  root0 := Elkies28.K28Q058.datum273.root
  root1 := Elkies28.K28Q058.datum274.root
  root2 := Elkies28.K28Q058.datum275.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140482)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40890, by decide⟩ ⟨40891, by decide⟩ ⟨40892, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140482) = [(40890, 2), (40891, 2), (40892, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum273 ∈ Elkies28.K28C204.rawData := by simp [Elkies28.K28C204.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum274 ∈ Elkies28.K28C204.rawData := by simp [Elkies28.K28C204.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum275 ∈ Elkies28.K28C204.rawData := by simp [Elkies28.K28C204.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q058.datum273 (mem204 Elkies28.K28Q058.datum273 hm0) ⟨40890, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum274 (mem204 Elkies28.K28Q058.datum274 hm1) ⟨40891, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum275 (mem204 Elkies28.K28Q058.datum275 hm2) ⟨40892, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140482

namespace Row140483
local instance : Fact (Nat.Prime 493049) := ⟨Elkies28.K28Q058.datum276.prime⟩
noncomputable def split : SplitData 493049 where
  t0 := Elkies28.K28Q058.datum276.translatedRoot
  t1 := Elkies28.K28Q058.datum277.translatedRoot
  t2 := Elkies28.K28Q058.datum278.translatedRoot
  exponent := Elkies28.K28Q058.datum276.exponent
  root0 := Elkies28.K28Q058.datum276.root
  root1 := Elkies28.K28Q058.datum277.root
  root2 := Elkies28.K28Q058.datum278.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140483)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40893, by decide⟩ ⟨40894, by decide⟩ ⟨40895, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140483) = [(40893, 2), (40894, 2), (40895, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum276 ∈ Elkies28.K28C204.rawData := by simp [Elkies28.K28C204.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum277 ∈ Elkies28.K28C204.rawData := by simp [Elkies28.K28C204.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum278 ∈ Elkies28.K28C204.rawData := by simp [Elkies28.K28C204.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q058.datum276 (mem204 Elkies28.K28Q058.datum276 hm0) ⟨40893, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum277 (mem204 Elkies28.K28Q058.datum277 hm1) ⟨40894, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum278 (mem204 Elkies28.K28Q058.datum278 hm2) ⟨40895, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140483

namespace Row140484
local instance : Fact (Nat.Prime 493243) := ⟨Elkies28.K28Q058.datum293.prime⟩
noncomputable def split : SplitData 493243 where
  t0 := Elkies28.K28Q058.datum293.translatedRoot
  t1 := Elkies28.K28Q058.datum294.translatedRoot
  t2 := Elkies28.K28Q058.datum295.translatedRoot
  exponent := Elkies28.K28Q058.datum293.exponent
  root0 := Elkies28.K28Q058.datum293.root
  root1 := Elkies28.K28Q058.datum294.root
  root2 := Elkies28.K28Q058.datum295.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140484)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40910, by decide⟩ ⟨40911, by decide⟩ ⟨40912, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140484) = [(40910, 2), (40911, 2), (40912, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum293 ∈ Elkies28.K28C204.rawData := by simp [Elkies28.K28C204.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum294 ∈ Elkies28.K28C204.rawData := by simp [Elkies28.K28C204.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum295 ∈ Elkies28.K28C204.rawData := by simp [Elkies28.K28C204.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q058.datum293 (mem204 Elkies28.K28Q058.datum293 hm0) ⟨40910, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum294 (mem204 Elkies28.K28Q058.datum294 hm1) ⟨40911, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum295 (mem204 Elkies28.K28Q058.datum295 hm2) ⟨40912, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140484

namespace Row140485
local instance : Fact (Nat.Prime 493249) := ⟨Elkies28.K28Q058.datum296.prime⟩
noncomputable def split : SplitData 493249 where
  t0 := Elkies28.K28Q058.datum296.translatedRoot
  t1 := Elkies28.K28Q058.datum297.translatedRoot
  t2 := Elkies28.K28Q058.datum298.translatedRoot
  exponent := Elkies28.K28Q058.datum296.exponent
  root0 := Elkies28.K28Q058.datum296.root
  root1 := Elkies28.K28Q058.datum297.root
  root2 := Elkies28.K28Q058.datum298.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140485)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40913, by decide⟩ ⟨40914, by decide⟩ ⟨40915, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140485) = [(40913, 2), (40914, 2), (40915, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum296 ∈ Elkies28.K28C204.rawData := by simp [Elkies28.K28C204.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum297 ∈ Elkies28.K28C204.rawData := by simp [Elkies28.K28C204.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum298 ∈ Elkies28.K28C204.rawData := by simp [Elkies28.K28C204.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q058.datum296 (mem204 Elkies28.K28Q058.datum296 hm0) ⟨40913, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum297 (mem204 Elkies28.K28Q058.datum297 hm1) ⟨40914, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum298 (mem204 Elkies28.K28Q058.datum298 hm2) ⟨40915, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140485

namespace Row140486
local instance : Fact (Nat.Prime 493333) := ⟨Elkies28.K28Q058.datum301.prime⟩
noncomputable def split : SplitData 493333 where
  t0 := Elkies28.K28Q058.datum301.translatedRoot
  t1 := Elkies28.K28Q058.datum302.translatedRoot
  t2 := Elkies28.K28Q058.datum303.translatedRoot
  exponent := Elkies28.K28Q058.datum301.exponent
  root0 := Elkies28.K28Q058.datum301.root
  root1 := Elkies28.K28Q058.datum302.root
  root2 := Elkies28.K28Q058.datum303.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140486)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40918, by decide⟩ ⟨40919, by decide⟩ ⟨40920, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140486) = [(40918, 2), (40919, 2), (40920, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum301 ∈ Elkies28.K28C204.rawData := by simp [Elkies28.K28C204.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum302 ∈ Elkies28.K28C204.rawData := by simp [Elkies28.K28C204.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum303 ∈ Elkies28.K28C204.rawData := by simp [Elkies28.K28C204.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q058.datum301 (mem204 Elkies28.K28Q058.datum301 hm0) ⟨40918, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum302 (mem204 Elkies28.K28Q058.datum302 hm1) ⟨40919, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum303 (mem204 Elkies28.K28Q058.datum303 hm2) ⟨40920, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140486

namespace Row140487
local instance : Fact (Nat.Prime 493351) := ⟨Elkies28.K28Q058.datum304.prime⟩
noncomputable def split : SplitData 493351 where
  t0 := Elkies28.K28Q058.datum304.translatedRoot
  t1 := Elkies28.K28Q058.datum305.translatedRoot
  t2 := Elkies28.K28Q058.datum306.translatedRoot
  exponent := Elkies28.K28Q058.datum304.exponent
  root0 := Elkies28.K28Q058.datum304.root
  root1 := Elkies28.K28Q058.datum305.root
  root2 := Elkies28.K28Q058.datum306.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140487)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40921, by decide⟩ ⟨40922, by decide⟩ ⟨40923, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140487) = [(40921, 2), (40922, 2), (40923, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum304 ∈ Elkies28.K28C204.rawData := by simp [Elkies28.K28C204.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum305 ∈ Elkies28.K28C204.rawData := by simp [Elkies28.K28C204.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum306 ∈ Elkies28.K28C204.rawData := by simp [Elkies28.K28C204.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q058.datum304 (mem204 Elkies28.K28Q058.datum304 hm0) ⟨40921, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum305 (mem204 Elkies28.K28Q058.datum305 hm1) ⟨40922, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum306 (mem204 Elkies28.K28Q058.datum306 hm2) ⟨40923, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140487

namespace Row140488
local instance : Fact (Nat.Prime 493403) := ⟨Elkies28.K28Q058.datum309.prime⟩
noncomputable def split : SplitData 493403 where
  t0 := Elkies28.K28Q058.datum309.translatedRoot
  t1 := Elkies28.K28Q058.datum310.translatedRoot
  t2 := Elkies28.K28Q058.datum311.translatedRoot
  exponent := Elkies28.K28Q058.datum309.exponent
  root0 := Elkies28.K28Q058.datum309.root
  root1 := Elkies28.K28Q058.datum310.root
  root2 := Elkies28.K28Q058.datum311.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140488)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40926, by decide⟩ ⟨40927, by decide⟩ ⟨40928, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140488) = [(40926, 2), (40927, 2), (40928, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum309 ∈ Elkies28.K28C204.rawData := by simp [Elkies28.K28C204.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum310 ∈ Elkies28.K28C204.rawData := by simp [Elkies28.K28C204.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum311 ∈ Elkies28.K28C204.rawData := by simp [Elkies28.K28C204.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q058.datum309 (mem204 Elkies28.K28Q058.datum309 hm0) ⟨40926, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum310 (mem204 Elkies28.K28Q058.datum310 hm1) ⟨40927, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum311 (mem204 Elkies28.K28Q058.datum311 hm2) ⟨40928, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140488

namespace Row140489
local instance : Fact (Nat.Prime 493583) := ⟨Elkies28.K28Q058.datum320.prime⟩
noncomputable def split : SplitData 493583 where
  t0 := Elkies28.K28Q058.datum320.translatedRoot
  t1 := Elkies28.K28Q058.datum321.translatedRoot
  t2 := Elkies28.K28Q058.datum322.translatedRoot
  exponent := Elkies28.K28Q058.datum320.exponent
  root0 := Elkies28.K28Q058.datum320.root
  root1 := Elkies28.K28Q058.datum321.root
  root2 := Elkies28.K28Q058.datum322.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140489)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40937, by decide⟩ ⟨40938, by decide⟩ ⟨40939, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140489) = [(40937, 2), (40938, 2), (40939, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum320 ∈ Elkies28.K28C204.rawData := by simp [Elkies28.K28C204.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum321 ∈ Elkies28.K28C204.rawData := by simp [Elkies28.K28C204.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum322 ∈ Elkies28.K28C204.rawData := by simp [Elkies28.K28C204.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q058.datum320 (mem204 Elkies28.K28Q058.datum320 hm0) ⟨40937, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum321 (mem204 Elkies28.K28Q058.datum321 hm1) ⟨40938, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum322 (mem204 Elkies28.K28Q058.datum322 hm2) ⟨40939, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140489

namespace Row140490
local instance : Fact (Nat.Prime 493709) := ⟨Elkies28.K28Q058.datum326.prime⟩
noncomputable def split : SplitData 493709 where
  t0 := Elkies28.K28Q058.datum326.translatedRoot
  t1 := Elkies28.K28Q058.datum327.translatedRoot
  t2 := Elkies28.K28Q058.datum328.translatedRoot
  exponent := Elkies28.K28Q058.datum326.exponent
  root0 := Elkies28.K28Q058.datum326.root
  root1 := Elkies28.K28Q058.datum327.root
  root2 := Elkies28.K28Q058.datum328.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140490)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40943, by decide⟩ ⟨40944, by decide⟩ ⟨40945, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140490) = [(40943, 2), (40944, 2), (40945, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum326 ∈ Elkies28.K28C204.rawData := by simp [Elkies28.K28C204.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum327 ∈ Elkies28.K28C204.rawData := by simp [Elkies28.K28C204.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum328 ∈ Elkies28.K28C204.rawData := by simp [Elkies28.K28C204.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q058.datum326 (mem204 Elkies28.K28Q058.datum326 hm0) ⟨40943, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum327 (mem204 Elkies28.K28Q058.datum327 hm1) ⟨40944, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum328 (mem204 Elkies28.K28Q058.datum328 hm2) ⟨40945, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140490

namespace Row140491
local instance : Fact (Nat.Prime 493733) := ⟨Elkies28.K28Q058.datum332.prime⟩
noncomputable def split : SplitData 493733 where
  t0 := Elkies28.K28Q058.datum332.translatedRoot
  t1 := Elkies28.K28Q058.datum333.translatedRoot
  t2 := Elkies28.K28Q058.datum334.translatedRoot
  exponent := Elkies28.K28Q058.datum332.exponent
  root0 := Elkies28.K28Q058.datum332.root
  root1 := Elkies28.K28Q058.datum333.root
  root2 := Elkies28.K28Q058.datum334.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140491)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40949, by decide⟩ ⟨40950, by decide⟩ ⟨40951, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140491) = [(40949, 2), (40950, 2), (40951, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum332 ∈ Elkies28.K28C204.rawData := by simp [Elkies28.K28C204.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum333 ∈ Elkies28.K28C204.rawData := by simp [Elkies28.K28C204.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum334 ∈ Elkies28.K28C204.rawData := by simp [Elkies28.K28C204.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q058.datum332 (mem204 Elkies28.K28Q058.datum332 hm0) ⟨40949, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum333 (mem204 Elkies28.K28Q058.datum333 hm1) ⟨40950, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum334 (mem204 Elkies28.K28Q058.datum334 hm2) ⟨40951, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140491

namespace Row140492
local instance : Fact (Nat.Prime 493853) := ⟨Elkies28.K28Q058.datum340.prime⟩
noncomputable def split : SplitData 493853 where
  t0 := Elkies28.K28Q058.datum340.translatedRoot
  t1 := Elkies28.K28Q058.datum341.translatedRoot
  t2 := Elkies28.K28Q058.datum342.translatedRoot
  exponent := Elkies28.K28Q058.datum340.exponent
  root0 := Elkies28.K28Q058.datum340.root
  root1 := Elkies28.K28Q058.datum341.root
  root2 := Elkies28.K28Q058.datum342.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140492)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40957, by decide⟩ ⟨40958, by decide⟩ ⟨40959, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140492) = [(40957, 2), (40958, 2), (40959, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum340 ∈ Elkies28.K28C204.rawData := by simp [Elkies28.K28C204.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum341 ∈ Elkies28.K28C204.rawData := by simp [Elkies28.K28C204.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum342 ∈ Elkies28.K28C204.rawData := by simp [Elkies28.K28C204.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q058.datum340 (mem204 Elkies28.K28Q058.datum340 hm0) ⟨40957, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum341 (mem204 Elkies28.K28Q058.datum341 hm1) ⟨40958, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum342 (mem204 Elkies28.K28Q058.datum342 hm2) ⟨40959, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140492

namespace Row140493
local instance : Fact (Nat.Prime 493877) := ⟨Elkies28.K28Q058.datum344.prime⟩
noncomputable def split : SplitData 493877 where
  t0 := Elkies28.K28Q058.datum344.translatedRoot
  t1 := Elkies28.K28Q058.datum345.translatedRoot
  t2 := Elkies28.K28Q058.datum346.translatedRoot
  exponent := Elkies28.K28Q058.datum344.exponent
  root0 := Elkies28.K28Q058.datum344.root
  root1 := Elkies28.K28Q058.datum345.root
  root2 := Elkies28.K28Q058.datum346.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140493)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40961, by decide⟩ ⟨40962, by decide⟩ ⟨40963, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140493) = [(40961, 2), (40962, 2), (40963, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum344 ∈ Elkies28.K28C204.rawData := by simp [Elkies28.K28C204.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum345 ∈ Elkies28.K28C204.rawData := by simp [Elkies28.K28C204.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum346 ∈ Elkies28.K28C204.rawData := by simp [Elkies28.K28C204.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q058.datum344 (mem204 Elkies28.K28Q058.datum344 hm0) ⟨40961, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum345 (mem204 Elkies28.K28Q058.datum345 hm1) ⟨40962, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum346 (mem204 Elkies28.K28Q058.datum346 hm2) ⟨40963, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140493

namespace Row140494
local instance : Fact (Nat.Prime 494023) := ⟨Elkies28.K28Q058.datum355.prime⟩
noncomputable def split : SplitData 494023 where
  t0 := Elkies28.K28Q058.datum355.translatedRoot
  t1 := Elkies28.K28Q058.datum356.translatedRoot
  t2 := Elkies28.K28Q058.datum357.translatedRoot
  exponent := Elkies28.K28Q058.datum355.exponent
  root0 := Elkies28.K28Q058.datum355.root
  root1 := Elkies28.K28Q058.datum356.root
  root2 := Elkies28.K28Q058.datum357.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140494)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40972, by decide⟩ ⟨40973, by decide⟩ ⟨40974, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140494) = [(40972, 2), (40973, 2), (40974, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum355 ∈ Elkies28.K28C204.rawData := by simp [Elkies28.K28C204.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum356 ∈ Elkies28.K28C204.rawData := by simp [Elkies28.K28C204.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum357 ∈ Elkies28.K28C204.rawData := by simp [Elkies28.K28C204.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q058.datum355 (mem204 Elkies28.K28Q058.datum355 hm0) ⟨40972, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum356 (mem204 Elkies28.K28Q058.datum356 hm1) ⟨40973, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum357 (mem204 Elkies28.K28Q058.datum357 hm2) ⟨40974, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140494

namespace Row140495
local instance : Fact (Nat.Prime 494107) := ⟨Elkies28.K28Q058.datum361.prime⟩
noncomputable def split : SplitData 494107 where
  t0 := Elkies28.K28Q058.datum361.translatedRoot
  t1 := Elkies28.K28Q058.datum362.translatedRoot
  t2 := Elkies28.K28Q058.datum363.translatedRoot
  exponent := Elkies28.K28Q058.datum361.exponent
  root0 := Elkies28.K28Q058.datum361.root
  root1 := Elkies28.K28Q058.datum362.root
  root2 := Elkies28.K28Q058.datum363.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140495)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40978, by decide⟩ ⟨40979, by decide⟩ ⟨40980, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140495) = [(40978, 2), (40979, 2), (40980, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum361 ∈ Elkies28.K28C204.rawData := by simp [Elkies28.K28C204.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum362 ∈ Elkies28.K28C204.rawData := by simp [Elkies28.K28C204.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum363 ∈ Elkies28.K28C204.rawData := by simp [Elkies28.K28C204.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q058.datum361 (mem204 Elkies28.K28Q058.datum361 hm0) ⟨40978, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum362 (mem204 Elkies28.K28Q058.datum362 hm1) ⟨40979, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum363 (mem204 Elkies28.K28Q058.datum363 hm2) ⟨40980, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140495

namespace Row140496
local instance : Fact (Nat.Prime 494267) := ⟨Elkies28.K28Q058.datum369.prime⟩
noncomputable def split : SplitData 494267 where
  t0 := Elkies28.K28Q058.datum369.translatedRoot
  t1 := Elkies28.K28Q058.datum370.translatedRoot
  t2 := Elkies28.K28Q058.datum371.translatedRoot
  exponent := Elkies28.K28Q058.datum369.exponent
  root0 := Elkies28.K28Q058.datum369.root
  root1 := Elkies28.K28Q058.datum370.root
  root2 := Elkies28.K28Q058.datum371.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140496)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40986, by decide⟩ ⟨40987, by decide⟩ ⟨40988, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140496) = [(40986, 2), (40987, 2), (40988, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum369 ∈ Elkies28.K28C204.rawData := by simp [Elkies28.K28C204.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum370 ∈ Elkies28.K28C204.rawData := by simp [Elkies28.K28C204.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum371 ∈ Elkies28.K28C204.rawData := by simp [Elkies28.K28C204.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q058.datum369 (mem204 Elkies28.K28Q058.datum369 hm0) ⟨40986, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum370 (mem204 Elkies28.K28Q058.datum370 hm1) ⟨40987, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum371 (mem204 Elkies28.K28Q058.datum371 hm2) ⟨40988, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140496

namespace Row140497
local instance : Fact (Nat.Prime 494281) := ⟨Elkies28.K28Q058.datum373.prime⟩
noncomputable def split : SplitData 494281 where
  t0 := Elkies28.K28Q058.datum373.translatedRoot
  t1 := Elkies28.K28Q058.datum374.translatedRoot
  t2 := Elkies28.K28Q058.datum375.translatedRoot
  exponent := Elkies28.K28Q058.datum373.exponent
  root0 := Elkies28.K28Q058.datum373.root
  root1 := Elkies28.K28Q058.datum374.root
  root2 := Elkies28.K28Q058.datum375.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140497)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40990, by decide⟩ ⟨40991, by decide⟩ ⟨40992, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140497) = [(40990, 2), (40991, 2), (40992, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum373 ∈ Elkies28.K28C204.rawData := by simp [Elkies28.K28C204.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum374 ∈ Elkies28.K28C204.rawData := by simp [Elkies28.K28C204.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum375 ∈ Elkies28.K28C204.rawData := by simp [Elkies28.K28C204.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q058.datum373 (mem204 Elkies28.K28Q058.datum373 hm0) ⟨40990, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum374 (mem204 Elkies28.K28Q058.datum374 hm1) ⟨40991, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum375 (mem204 Elkies28.K28Q058.datum375 hm2) ⟨40992, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140497

namespace Row140498
local instance : Fact (Nat.Prime 494413) := ⟨Elkies28.K28Q058.datum382.prime⟩
noncomputable def split : SplitData 494413 where
  t0 := Elkies28.K28Q058.datum382.translatedRoot
  t1 := Elkies28.K28Q058.datum383.translatedRoot
  t2 := Elkies28.K28Q058.datum384.translatedRoot
  exponent := Elkies28.K28Q058.datum382.exponent
  root0 := Elkies28.K28Q058.datum382.root
  root1 := Elkies28.K28Q058.datum383.root
  root2 := Elkies28.K28Q058.datum384.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140498)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨40999, by decide⟩ ⟨41000, by decide⟩ ⟨41001, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140498) = [(40999, 2), (41000, 2), (41001, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum382 ∈ Elkies28.K28C204.rawData := by simp [Elkies28.K28C204.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum383 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum384 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q058.datum382 (mem204 Elkies28.K28Q058.datum382 hm0) ⟨40999, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum383 (mem205 Elkies28.K28Q058.datum383 hm1) ⟨41000, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum384 (mem205 Elkies28.K28Q058.datum384 hm2) ⟨41001, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140498

namespace Row140499
local instance : Fact (Nat.Prime 494521) := ⟨Elkies28.K28Q058.datum388.prime⟩
noncomputable def split : SplitData 494521 where
  t0 := Elkies28.K28Q058.datum388.translatedRoot
  t1 := Elkies28.K28Q058.datum389.translatedRoot
  t2 := Elkies28.K28Q058.datum390.translatedRoot
  exponent := Elkies28.K28Q058.datum388.exponent
  root0 := Elkies28.K28Q058.datum388.root
  root1 := Elkies28.K28Q058.datum389.root
  root2 := Elkies28.K28Q058.datum390.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140499)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41005, by decide⟩ ⟨41006, by decide⟩ ⟨41007, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140499) = [(41005, 2), (41006, 2), (41007, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum388 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum389 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum390 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q058.datum388 (mem205 Elkies28.K28Q058.datum388 hm0) ⟨41005, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum389 (mem205 Elkies28.K28Q058.datum389 hm1) ⟨41006, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum390 (mem205 Elkies28.K28Q058.datum390 hm2) ⟨41007, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140499

namespace Row140500
local instance : Fact (Nat.Prime 494567) := ⟨Elkies28.K28Q058.datum393.prime⟩
noncomputable def split : SplitData 494567 where
  t0 := Elkies28.K28Q058.datum393.translatedRoot
  t1 := Elkies28.K28Q058.datum394.translatedRoot
  t2 := Elkies28.K28Q058.datum395.translatedRoot
  exponent := Elkies28.K28Q058.datum393.exponent
  root0 := Elkies28.K28Q058.datum393.root
  root1 := Elkies28.K28Q058.datum394.root
  root2 := Elkies28.K28Q058.datum395.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140500)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41010, by decide⟩ ⟨41011, by decide⟩ ⟨41012, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140500) = [(41010, 2), (41011, 2), (41012, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum393 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum394 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum395 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q058.datum393 (mem205 Elkies28.K28Q058.datum393 hm0) ⟨41010, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum394 (mem205 Elkies28.K28Q058.datum394 hm1) ⟨41011, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum395 (mem205 Elkies28.K28Q058.datum395 hm2) ⟨41012, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140500

namespace Row140501
local instance : Fact (Nat.Prime 494587) := ⟨Elkies28.K28Q058.datum396.prime⟩
noncomputable def split : SplitData 494587 where
  t0 := Elkies28.K28Q058.datum396.translatedRoot
  t1 := Elkies28.K28Q058.datum397.translatedRoot
  t2 := Elkies28.K28Q058.datum398.translatedRoot
  exponent := Elkies28.K28Q058.datum396.exponent
  root0 := Elkies28.K28Q058.datum396.root
  root1 := Elkies28.K28Q058.datum397.root
  root2 := Elkies28.K28Q058.datum398.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140501)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41013, by decide⟩ ⟨41014, by decide⟩ ⟨41015, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140501) = [(41013, 2), (41014, 2), (41015, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum396 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum397 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum398 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q058.datum396 (mem205 Elkies28.K28Q058.datum396 hm0) ⟨41013, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum397 (mem205 Elkies28.K28Q058.datum397 hm1) ⟨41014, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q058.datum398 (mem205 Elkies28.K28Q058.datum398 hm2) ⟨41015, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140501

namespace Row140502
local instance : Fact (Nat.Prime 494639) := ⟨Elkies28.K28Q059.datum001.prime⟩
noncomputable def split : SplitData 494639 where
  t0 := Elkies28.K28Q059.datum001.translatedRoot
  t1 := Elkies28.K28Q059.datum002.translatedRoot
  t2 := Elkies28.K28Q059.datum003.translatedRoot
  exponent := Elkies28.K28Q059.datum001.exponent
  root0 := Elkies28.K28Q059.datum001.root
  root1 := Elkies28.K28Q059.datum002.root
  root2 := Elkies28.K28Q059.datum003.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140502)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41018, by decide⟩ ⟨41019, by decide⟩ ⟨41020, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140502) = [(41018, 2), (41019, 2), (41020, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum001 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum002 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum003 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q059.datum001 (mem205 Elkies28.K28Q059.datum001 hm0) ⟨41018, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum002 (mem205 Elkies28.K28Q059.datum002 hm1) ⟨41019, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum003 (mem205 Elkies28.K28Q059.datum003 hm2) ⟨41020, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140502

namespace Row140503
local instance : Fact (Nat.Prime 494677) := ⟨Elkies28.K28Q059.datum005.prime⟩
noncomputable def split : SplitData 494677 where
  t0 := Elkies28.K28Q059.datum005.translatedRoot
  t1 := Elkies28.K28Q059.datum006.translatedRoot
  t2 := Elkies28.K28Q059.datum007.translatedRoot
  exponent := Elkies28.K28Q059.datum005.exponent
  root0 := Elkies28.K28Q059.datum005.root
  root1 := Elkies28.K28Q059.datum006.root
  root2 := Elkies28.K28Q059.datum007.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140503)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41022, by decide⟩ ⟨41023, by decide⟩ ⟨41024, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140503) = [(41022, 2), (41023, 2), (41024, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum005 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum006 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum007 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q059.datum005 (mem205 Elkies28.K28Q059.datum005 hm0) ⟨41022, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum006 (mem205 Elkies28.K28Q059.datum006 hm1) ⟨41023, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum007 (mem205 Elkies28.K28Q059.datum007 hm2) ⟨41024, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140503

namespace Row140504
local instance : Fact (Nat.Prime 494693) := ⟨Elkies28.K28Q059.datum009.prime⟩
noncomputable def split : SplitData 494693 where
  t0 := Elkies28.K28Q059.datum009.translatedRoot
  t1 := Elkies28.K28Q059.datum010.translatedRoot
  t2 := Elkies28.K28Q059.datum011.translatedRoot
  exponent := Elkies28.K28Q059.datum009.exponent
  root0 := Elkies28.K28Q059.datum009.root
  root1 := Elkies28.K28Q059.datum010.root
  root2 := Elkies28.K28Q059.datum011.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140504)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41026, by decide⟩ ⟨41027, by decide⟩ ⟨41028, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140504) = [(41026, 2), (41027, 2), (41028, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum009 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum010 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum011 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q059.datum009 (mem205 Elkies28.K28Q059.datum009 hm0) ⟨41026, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum010 (mem205 Elkies28.K28Q059.datum010 hm1) ⟨41027, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum011 (mem205 Elkies28.K28Q059.datum011 hm2) ⟨41028, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140504

namespace Row140505
local instance : Fact (Nat.Prime 494719) := ⟨Elkies28.K28Q059.datum014.prime⟩
noncomputable def split : SplitData 494719 where
  t0 := Elkies28.K28Q059.datum014.translatedRoot
  t1 := Elkies28.K28Q059.datum015.translatedRoot
  t2 := Elkies28.K28Q059.datum016.translatedRoot
  exponent := Elkies28.K28Q059.datum014.exponent
  root0 := Elkies28.K28Q059.datum014.root
  root1 := Elkies28.K28Q059.datum015.root
  root2 := Elkies28.K28Q059.datum016.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140505)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41031, by decide⟩ ⟨41032, by decide⟩ ⟨41033, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140505) = [(41031, 2), (41032, 2), (41033, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum014 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum015 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum016 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q059.datum014 (mem205 Elkies28.K28Q059.datum014 hm0) ⟨41031, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum015 (mem205 Elkies28.K28Q059.datum015 hm1) ⟨41032, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum016 (mem205 Elkies28.K28Q059.datum016 hm2) ⟨41033, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140505

namespace Row140506
local instance : Fact (Nat.Prime 494873) := ⟨Elkies28.K28Q059.datum027.prime⟩
noncomputable def split : SplitData 494873 where
  t0 := Elkies28.K28Q059.datum027.translatedRoot
  t1 := Elkies28.K28Q059.datum028.translatedRoot
  t2 := Elkies28.K28Q059.datum029.translatedRoot
  exponent := Elkies28.K28Q059.datum027.exponent
  root0 := Elkies28.K28Q059.datum027.root
  root1 := Elkies28.K28Q059.datum028.root
  root2 := Elkies28.K28Q059.datum029.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140506)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41044, by decide⟩ ⟨41045, by decide⟩ ⟨41046, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140506) = [(41044, 2), (41045, 2), (41046, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum027 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum028 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum029 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q059.datum027 (mem205 Elkies28.K28Q059.datum027 hm0) ⟨41044, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum028 (mem205 Elkies28.K28Q059.datum028 hm1) ⟨41045, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum029 (mem205 Elkies28.K28Q059.datum029 hm2) ⟨41046, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140506

namespace Row140507
local instance : Fact (Nat.Prime 494903) := ⟨Elkies28.K28Q059.datum030.prime⟩
noncomputable def split : SplitData 494903 where
  t0 := Elkies28.K28Q059.datum030.translatedRoot
  t1 := Elkies28.K28Q059.datum031.translatedRoot
  t2 := Elkies28.K28Q059.datum032.translatedRoot
  exponent := Elkies28.K28Q059.datum030.exponent
  root0 := Elkies28.K28Q059.datum030.root
  root1 := Elkies28.K28Q059.datum031.root
  root2 := Elkies28.K28Q059.datum032.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140507)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41047, by decide⟩ ⟨41048, by decide⟩ ⟨41049, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140507) = [(41047, 2), (41048, 2), (41049, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum030 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum031 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum032 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q059.datum030 (mem205 Elkies28.K28Q059.datum030 hm0) ⟨41047, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum031 (mem205 Elkies28.K28Q059.datum031 hm1) ⟨41048, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum032 (mem205 Elkies28.K28Q059.datum032 hm2) ⟨41049, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140507

namespace Row140508
local instance : Fact (Nat.Prime 495041) := ⟨Elkies28.K28Q059.datum038.prime⟩
noncomputable def split : SplitData 495041 where
  t0 := Elkies28.K28Q059.datum038.translatedRoot
  t1 := Elkies28.K28Q059.datum039.translatedRoot
  t2 := Elkies28.K28Q059.datum040.translatedRoot
  exponent := Elkies28.K28Q059.datum038.exponent
  root0 := Elkies28.K28Q059.datum038.root
  root1 := Elkies28.K28Q059.datum039.root
  root2 := Elkies28.K28Q059.datum040.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140508)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41055, by decide⟩ ⟨41056, by decide⟩ ⟨41057, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140508) = [(41055, 2), (41056, 2), (41057, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum038 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum039 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum040 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q059.datum038 (mem205 Elkies28.K28Q059.datum038 hm0) ⟨41055, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum039 (mem205 Elkies28.K28Q059.datum039 hm1) ⟨41056, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum040 (mem205 Elkies28.K28Q059.datum040 hm2) ⟨41057, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140508

namespace Row140509
local instance : Fact (Nat.Prime 495043) := ⟨Elkies28.K28Q059.datum041.prime⟩
noncomputable def split : SplitData 495043 where
  t0 := Elkies28.K28Q059.datum041.translatedRoot
  t1 := Elkies28.K28Q059.datum042.translatedRoot
  t2 := Elkies28.K28Q059.datum043.translatedRoot
  exponent := Elkies28.K28Q059.datum041.exponent
  root0 := Elkies28.K28Q059.datum041.root
  root1 := Elkies28.K28Q059.datum042.root
  root2 := Elkies28.K28Q059.datum043.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140509)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41058, by decide⟩ ⟨41059, by decide⟩ ⟨41060, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140509) = [(41058, 2), (41059, 2), (41060, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum041 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum042 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum043 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q059.datum041 (mem205 Elkies28.K28Q059.datum041 hm0) ⟨41058, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum042 (mem205 Elkies28.K28Q059.datum042 hm1) ⟨41059, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum043 (mem205 Elkies28.K28Q059.datum043 hm2) ⟨41060, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140509

namespace Row140510
local instance : Fact (Nat.Prime 495119) := ⟨Elkies28.K28Q059.datum047.prime⟩
noncomputable def split : SplitData 495119 where
  t0 := Elkies28.K28Q059.datum047.translatedRoot
  t1 := Elkies28.K28Q059.datum048.translatedRoot
  t2 := Elkies28.K28Q059.datum049.translatedRoot
  exponent := Elkies28.K28Q059.datum047.exponent
  root0 := Elkies28.K28Q059.datum047.root
  root1 := Elkies28.K28Q059.datum048.root
  root2 := Elkies28.K28Q059.datum049.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140510)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41064, by decide⟩ ⟨41065, by decide⟩ ⟨41066, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140510) = [(41064, 2), (41065, 2), (41066, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum047 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum048 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum049 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q059.datum047 (mem205 Elkies28.K28Q059.datum047 hm0) ⟨41064, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum048 (mem205 Elkies28.K28Q059.datum048 hm1) ⟨41065, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum049 (mem205 Elkies28.K28Q059.datum049 hm2) ⟨41066, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140510

namespace Row140511
local instance : Fact (Nat.Prime 495199) := ⟨Elkies28.K28Q059.datum053.prime⟩
noncomputable def split : SplitData 495199 where
  t0 := Elkies28.K28Q059.datum053.translatedRoot
  t1 := Elkies28.K28Q059.datum054.translatedRoot
  t2 := Elkies28.K28Q059.datum055.translatedRoot
  exponent := Elkies28.K28Q059.datum053.exponent
  root0 := Elkies28.K28Q059.datum053.root
  root1 := Elkies28.K28Q059.datum054.root
  root2 := Elkies28.K28Q059.datum055.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140511)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41070, by decide⟩ ⟨41071, by decide⟩ ⟨41072, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140511) = [(41070, 2), (41071, 2), (41072, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum053 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum054 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum055 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q059.datum053 (mem205 Elkies28.K28Q059.datum053 hm0) ⟨41070, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum054 (mem205 Elkies28.K28Q059.datum054 hm1) ⟨41071, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum055 (mem205 Elkies28.K28Q059.datum055 hm2) ⟨41072, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140511

namespace Row140512
local instance : Fact (Nat.Prime 495461) := ⟨Elkies28.K28Q059.datum067.prime⟩
noncomputable def split : SplitData 495461 where
  t0 := Elkies28.K28Q059.datum067.translatedRoot
  t1 := Elkies28.K28Q059.datum068.translatedRoot
  t2 := Elkies28.K28Q059.datum069.translatedRoot
  exponent := Elkies28.K28Q059.datum067.exponent
  root0 := Elkies28.K28Q059.datum067.root
  root1 := Elkies28.K28Q059.datum068.root
  root2 := Elkies28.K28Q059.datum069.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140512)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41084, by decide⟩ ⟨41085, by decide⟩ ⟨41086, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140512) = [(41084, 2), (41085, 2), (41086, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum067 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum068 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum069 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q059.datum067 (mem205 Elkies28.K28Q059.datum067 hm0) ⟨41084, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum068 (mem205 Elkies28.K28Q059.datum068 hm1) ⟨41085, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum069 (mem205 Elkies28.K28Q059.datum069 hm2) ⟨41086, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140512

namespace Row140513
local instance : Fact (Nat.Prime 495491) := ⟨Elkies28.K28Q059.datum070.prime⟩
noncomputable def split : SplitData 495491 where
  t0 := Elkies28.K28Q059.datum070.translatedRoot
  t1 := Elkies28.K28Q059.datum071.translatedRoot
  t2 := Elkies28.K28Q059.datum072.translatedRoot
  exponent := Elkies28.K28Q059.datum070.exponent
  root0 := Elkies28.K28Q059.datum070.root
  root1 := Elkies28.K28Q059.datum071.root
  root2 := Elkies28.K28Q059.datum072.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140513)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41087, by decide⟩ ⟨41088, by decide⟩ ⟨41089, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140513) = [(41087, 2), (41088, 2), (41089, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum070 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum071 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum072 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q059.datum070 (mem205 Elkies28.K28Q059.datum070 hm0) ⟨41087, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum071 (mem205 Elkies28.K28Q059.datum071 hm1) ⟨41088, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum072 (mem205 Elkies28.K28Q059.datum072 hm2) ⟨41089, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140513

namespace Row140514
local instance : Fact (Nat.Prime 495617) := ⟨Elkies28.K28Q059.datum076.prime⟩
noncomputable def split : SplitData 495617 where
  t0 := Elkies28.K28Q059.datum076.translatedRoot
  t1 := Elkies28.K28Q059.datum077.translatedRoot
  t2 := Elkies28.K28Q059.datum078.translatedRoot
  exponent := Elkies28.K28Q059.datum076.exponent
  root0 := Elkies28.K28Q059.datum076.root
  root1 := Elkies28.K28Q059.datum077.root
  root2 := Elkies28.K28Q059.datum078.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140514)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41093, by decide⟩ ⟨41094, by decide⟩ ⟨41095, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140514) = [(41093, 2), (41094, 2), (41095, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum076 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum077 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum078 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q059.datum076 (mem205 Elkies28.K28Q059.datum076 hm0) ⟨41093, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum077 (mem205 Elkies28.K28Q059.datum077 hm1) ⟨41094, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum078 (mem205 Elkies28.K28Q059.datum078 hm2) ⟨41095, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140514

namespace Row140515
local instance : Fact (Nat.Prime 495629) := ⟨Elkies28.K28Q059.datum080.prime⟩
noncomputable def split : SplitData 495629 where
  t0 := Elkies28.K28Q059.datum080.translatedRoot
  t1 := Elkies28.K28Q059.datum081.translatedRoot
  t2 := Elkies28.K28Q059.datum082.translatedRoot
  exponent := Elkies28.K28Q059.datum080.exponent
  root0 := Elkies28.K28Q059.datum080.root
  root1 := Elkies28.K28Q059.datum081.root
  root2 := Elkies28.K28Q059.datum082.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140515)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41097, by decide⟩ ⟨41098, by decide⟩ ⟨41099, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140515) = [(41097, 2), (41098, 2), (41099, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum080 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum081 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum082 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q059.datum080 (mem205 Elkies28.K28Q059.datum080 hm0) ⟨41097, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum081 (mem205 Elkies28.K28Q059.datum081 hm1) ⟨41098, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum082 (mem205 Elkies28.K28Q059.datum082 hm2) ⟨41099, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140515

namespace Row140516
local instance : Fact (Nat.Prime 495637) := ⟨Elkies28.K28Q059.datum083.prime⟩
noncomputable def split : SplitData 495637 where
  t0 := Elkies28.K28Q059.datum083.translatedRoot
  t1 := Elkies28.K28Q059.datum084.translatedRoot
  t2 := Elkies28.K28Q059.datum085.translatedRoot
  exponent := Elkies28.K28Q059.datum083.exponent
  root0 := Elkies28.K28Q059.datum083.root
  root1 := Elkies28.K28Q059.datum084.root
  root2 := Elkies28.K28Q059.datum085.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140516)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41100, by decide⟩ ⟨41101, by decide⟩ ⟨41102, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140516) = [(41100, 2), (41101, 2), (41102, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum083 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum084 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum085 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q059.datum083 (mem205 Elkies28.K28Q059.datum083 hm0) ⟨41100, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum084 (mem205 Elkies28.K28Q059.datum084 hm1) ⟨41101, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum085 (mem205 Elkies28.K28Q059.datum085 hm2) ⟨41102, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140516

namespace Row140517
local instance : Fact (Nat.Prime 495751) := ⟨Elkies28.K28Q059.datum090.prime⟩
noncomputable def split : SplitData 495751 where
  t0 := Elkies28.K28Q059.datum090.translatedRoot
  t1 := Elkies28.K28Q059.datum091.translatedRoot
  t2 := Elkies28.K28Q059.datum092.translatedRoot
  exponent := Elkies28.K28Q059.datum090.exponent
  root0 := Elkies28.K28Q059.datum090.root
  root1 := Elkies28.K28Q059.datum091.root
  root2 := Elkies28.K28Q059.datum092.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140517)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41107, by decide⟩ ⟨41108, by decide⟩ ⟨41109, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140517) = [(41107, 2), (41108, 2), (41109, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum090 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum091 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum092 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q059.datum090 (mem205 Elkies28.K28Q059.datum090 hm0) ⟨41107, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum091 (mem205 Elkies28.K28Q059.datum091 hm1) ⟨41108, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum092 (mem205 Elkies28.K28Q059.datum092 hm2) ⟨41109, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140517

namespace Row140518
local instance : Fact (Nat.Prime 495799) := ⟨Elkies28.K28Q059.datum096.prime⟩
noncomputable def split : SplitData 495799 where
  t0 := Elkies28.K28Q059.datum096.translatedRoot
  t1 := Elkies28.K28Q059.datum097.translatedRoot
  t2 := Elkies28.K28Q059.datum098.translatedRoot
  exponent := Elkies28.K28Q059.datum096.exponent
  root0 := Elkies28.K28Q059.datum096.root
  root1 := Elkies28.K28Q059.datum097.root
  root2 := Elkies28.K28Q059.datum098.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140518)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41113, by decide⟩ ⟨41114, by decide⟩ ⟨41115, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140518) = [(41113, 2), (41114, 2), (41115, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum096 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum097 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum098 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q059.datum096 (mem205 Elkies28.K28Q059.datum096 hm0) ⟨41113, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum097 (mem205 Elkies28.K28Q059.datum097 hm1) ⟨41114, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum098 (mem205 Elkies28.K28Q059.datum098 hm2) ⟨41115, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140518

namespace Row140519
local instance : Fact (Nat.Prime 495821) := ⟨Elkies28.K28Q059.datum099.prime⟩
noncomputable def split : SplitData 495821 where
  t0 := Elkies28.K28Q059.datum099.translatedRoot
  t1 := Elkies28.K28Q059.datum100.translatedRoot
  t2 := Elkies28.K28Q059.datum101.translatedRoot
  exponent := Elkies28.K28Q059.datum099.exponent
  root0 := Elkies28.K28Q059.datum099.root
  root1 := Elkies28.K28Q059.datum100.root
  root2 := Elkies28.K28Q059.datum101.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140519)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41116, by decide⟩ ⟨41117, by decide⟩ ⟨41118, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140519) = [(41116, 2), (41117, 2), (41118, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum099 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum100 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum101 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q059.datum099 (mem205 Elkies28.K28Q059.datum099 hm0) ⟨41116, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum100 (mem205 Elkies28.K28Q059.datum100 hm1) ⟨41117, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum101 (mem205 Elkies28.K28Q059.datum101 hm2) ⟨41118, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140519

namespace Row140520
local instance : Fact (Nat.Prime 495923) := ⟨Elkies28.K28Q059.datum106.prime⟩
noncomputable def split : SplitData 495923 where
  t0 := Elkies28.K28Q059.datum106.translatedRoot
  t1 := Elkies28.K28Q059.datum107.translatedRoot
  t2 := Elkies28.K28Q059.datum108.translatedRoot
  exponent := Elkies28.K28Q059.datum106.exponent
  root0 := Elkies28.K28Q059.datum106.root
  root1 := Elkies28.K28Q059.datum107.root
  root2 := Elkies28.K28Q059.datum108.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140520)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41123, by decide⟩ ⟨41124, by decide⟩ ⟨41125, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140520) = [(41123, 2), (41124, 2), (41125, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum106 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum107 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum108 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q059.datum106 (mem205 Elkies28.K28Q059.datum106 hm0) ⟨41123, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum107 (mem205 Elkies28.K28Q059.datum107 hm1) ⟨41124, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum108 (mem205 Elkies28.K28Q059.datum108 hm2) ⟨41125, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140520

namespace Row140521
local instance : Fact (Nat.Prime 495947) := ⟨Elkies28.K28Q059.datum110.prime⟩
noncomputable def split : SplitData 495947 where
  t0 := Elkies28.K28Q059.datum110.translatedRoot
  t1 := Elkies28.K28Q059.datum111.translatedRoot
  t2 := Elkies28.K28Q059.datum112.translatedRoot
  exponent := Elkies28.K28Q059.datum110.exponent
  root0 := Elkies28.K28Q059.datum110.root
  root1 := Elkies28.K28Q059.datum111.root
  root2 := Elkies28.K28Q059.datum112.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140521)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41127, by decide⟩ ⟨41128, by decide⟩ ⟨41129, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140521) = [(41127, 2), (41128, 2), (41129, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum110 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum111 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum112 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q059.datum110 (mem205 Elkies28.K28Q059.datum110 hm0) ⟨41127, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum111 (mem205 Elkies28.K28Q059.datum111 hm1) ⟨41128, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum112 (mem205 Elkies28.K28Q059.datum112 hm2) ⟨41129, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140521

namespace Row140522
local instance : Fact (Nat.Prime 495953) := ⟨Elkies28.K28Q059.datum113.prime⟩
noncomputable def split : SplitData 495953 where
  t0 := Elkies28.K28Q059.datum113.translatedRoot
  t1 := Elkies28.K28Q059.datum114.translatedRoot
  t2 := Elkies28.K28Q059.datum115.translatedRoot
  exponent := Elkies28.K28Q059.datum113.exponent
  root0 := Elkies28.K28Q059.datum113.root
  root1 := Elkies28.K28Q059.datum114.root
  root2 := Elkies28.K28Q059.datum115.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140522)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41130, by decide⟩ ⟨41131, by decide⟩ ⟨41132, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140522) = [(41130, 2), (41131, 2), (41132, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum113 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum114 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum115 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q059.datum113 (mem205 Elkies28.K28Q059.datum113 hm0) ⟨41130, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum114 (mem205 Elkies28.K28Q059.datum114 hm1) ⟨41131, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum115 (mem205 Elkies28.K28Q059.datum115 hm2) ⟨41132, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140522

namespace Row140523
local instance : Fact (Nat.Prime 495973) := ⟨Elkies28.K28Q059.datum116.prime⟩
noncomputable def split : SplitData 495973 where
  t0 := Elkies28.K28Q059.datum116.translatedRoot
  t1 := Elkies28.K28Q059.datum117.translatedRoot
  t2 := Elkies28.K28Q059.datum118.translatedRoot
  exponent := Elkies28.K28Q059.datum116.exponent
  root0 := Elkies28.K28Q059.datum116.root
  root1 := Elkies28.K28Q059.datum117.root
  root2 := Elkies28.K28Q059.datum118.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140523)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41133, by decide⟩ ⟨41134, by decide⟩ ⟨41135, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140523) = [(41133, 2), (41134, 2), (41135, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum116 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum117 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum118 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q059.datum116 (mem205 Elkies28.K28Q059.datum116 hm0) ⟨41133, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum117 (mem205 Elkies28.K28Q059.datum117 hm1) ⟨41134, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum118 (mem205 Elkies28.K28Q059.datum118 hm2) ⟨41135, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140523

namespace Row140524
local instance : Fact (Nat.Prime 496063) := ⟨Elkies28.K28Q059.datum123.prime⟩
noncomputable def split : SplitData 496063 where
  t0 := Elkies28.K28Q059.datum123.translatedRoot
  t1 := Elkies28.K28Q059.datum124.translatedRoot
  t2 := Elkies28.K28Q059.datum125.translatedRoot
  exponent := Elkies28.K28Q059.datum123.exponent
  root0 := Elkies28.K28Q059.datum123.root
  root1 := Elkies28.K28Q059.datum124.root
  root2 := Elkies28.K28Q059.datum125.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140524)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41140, by decide⟩ ⟨41141, by decide⟩ ⟨41142, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140524) = [(41140, 2), (41141, 2), (41142, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum123 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum124 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum125 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q059.datum123 (mem205 Elkies28.K28Q059.datum123 hm0) ⟨41140, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum124 (mem205 Elkies28.K28Q059.datum124 hm1) ⟨41141, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum125 (mem205 Elkies28.K28Q059.datum125 hm2) ⟨41142, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140524

namespace Row140525
local instance : Fact (Nat.Prime 496073) := ⟨Elkies28.K28Q059.datum126.prime⟩
noncomputable def split : SplitData 496073 where
  t0 := Elkies28.K28Q059.datum126.translatedRoot
  t1 := Elkies28.K28Q059.datum127.translatedRoot
  t2 := Elkies28.K28Q059.datum128.translatedRoot
  exponent := Elkies28.K28Q059.datum126.exponent
  root0 := Elkies28.K28Q059.datum126.root
  root1 := Elkies28.K28Q059.datum127.root
  root2 := Elkies28.K28Q059.datum128.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140525)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41143, by decide⟩ ⟨41144, by decide⟩ ⟨41145, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140525) = [(41143, 2), (41144, 2), (41145, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum126 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum127 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum128 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q059.datum126 (mem205 Elkies28.K28Q059.datum126 hm0) ⟨41143, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum127 (mem205 Elkies28.K28Q059.datum127 hm1) ⟨41144, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum128 (mem205 Elkies28.K28Q059.datum128 hm2) ⟨41145, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140525

namespace Row140526
local instance : Fact (Nat.Prime 496079) := ⟨Elkies28.K28Q059.datum129.prime⟩
noncomputable def split : SplitData 496079 where
  t0 := Elkies28.K28Q059.datum129.translatedRoot
  t1 := Elkies28.K28Q059.datum130.translatedRoot
  t2 := Elkies28.K28Q059.datum131.translatedRoot
  exponent := Elkies28.K28Q059.datum129.exponent
  root0 := Elkies28.K28Q059.datum129.root
  root1 := Elkies28.K28Q059.datum130.root
  root2 := Elkies28.K28Q059.datum131.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140526)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41146, by decide⟩ ⟨41147, by decide⟩ ⟨41148, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140526) = [(41146, 2), (41147, 2), (41148, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum129 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum130 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum131 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q059.datum129 (mem205 Elkies28.K28Q059.datum129 hm0) ⟨41146, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum130 (mem205 Elkies28.K28Q059.datum130 hm1) ⟨41147, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum131 (mem205 Elkies28.K28Q059.datum131 hm2) ⟨41148, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140526

namespace Row140527
local instance : Fact (Nat.Prime 496259) := ⟨Elkies28.K28Q059.datum134.prime⟩
noncomputable def split : SplitData 496259 where
  t0 := Elkies28.K28Q059.datum134.translatedRoot
  t1 := Elkies28.K28Q059.datum135.translatedRoot
  t2 := Elkies28.K28Q059.datum136.translatedRoot
  exponent := Elkies28.K28Q059.datum134.exponent
  root0 := Elkies28.K28Q059.datum134.root
  root1 := Elkies28.K28Q059.datum135.root
  root2 := Elkies28.K28Q059.datum136.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140527)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41151, by decide⟩ ⟨41152, by decide⟩ ⟨41153, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140527) = [(41151, 2), (41152, 2), (41153, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum134 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum135 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum136 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q059.datum134 (mem205 Elkies28.K28Q059.datum134 hm0) ⟨41151, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum135 (mem205 Elkies28.K28Q059.datum135 hm1) ⟨41152, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum136 (mem205 Elkies28.K28Q059.datum136 hm2) ⟨41153, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140527

namespace Row140528
local instance : Fact (Nat.Prime 496333) := ⟨Elkies28.K28Q059.datum141.prime⟩
noncomputable def split : SplitData 496333 where
  t0 := Elkies28.K28Q059.datum141.translatedRoot
  t1 := Elkies28.K28Q059.datum142.translatedRoot
  t2 := Elkies28.K28Q059.datum143.translatedRoot
  exponent := Elkies28.K28Q059.datum141.exponent
  root0 := Elkies28.K28Q059.datum141.root
  root1 := Elkies28.K28Q059.datum142.root
  root2 := Elkies28.K28Q059.datum143.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140528)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41158, by decide⟩ ⟨41159, by decide⟩ ⟨41160, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140528) = [(41158, 2), (41159, 2), (41160, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum141 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum142 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum143 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q059.datum141 (mem205 Elkies28.K28Q059.datum141 hm0) ⟨41158, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum142 (mem205 Elkies28.K28Q059.datum142 hm1) ⟨41159, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum143 (mem205 Elkies28.K28Q059.datum143 hm2) ⟨41160, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140528

namespace Row140529
local instance : Fact (Nat.Prime 496453) := ⟨Elkies28.K28Q059.datum148.prime⟩
noncomputable def split : SplitData 496453 where
  t0 := Elkies28.K28Q059.datum148.translatedRoot
  t1 := Elkies28.K28Q059.datum149.translatedRoot
  t2 := Elkies28.K28Q059.datum150.translatedRoot
  exponent := Elkies28.K28Q059.datum148.exponent
  root0 := Elkies28.K28Q059.datum148.root
  root1 := Elkies28.K28Q059.datum149.root
  root2 := Elkies28.K28Q059.datum150.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140529)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41165, by decide⟩ ⟨41166, by decide⟩ ⟨41167, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140529) = [(41165, 2), (41166, 2), (41167, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum148 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum149 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum150 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q059.datum148 (mem205 Elkies28.K28Q059.datum148 hm0) ⟨41165, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum149 (mem205 Elkies28.K28Q059.datum149 hm1) ⟨41166, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum150 (mem205 Elkies28.K28Q059.datum150 hm2) ⟨41167, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140529

namespace Row140530
local instance : Fact (Nat.Prime 496477) := ⟨Elkies28.K28Q059.datum152.prime⟩
noncomputable def split : SplitData 496477 where
  t0 := Elkies28.K28Q059.datum152.translatedRoot
  t1 := Elkies28.K28Q059.datum153.translatedRoot
  t2 := Elkies28.K28Q059.datum154.translatedRoot
  exponent := Elkies28.K28Q059.datum152.exponent
  root0 := Elkies28.K28Q059.datum152.root
  root1 := Elkies28.K28Q059.datum153.root
  root2 := Elkies28.K28Q059.datum154.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140530)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41169, by decide⟩ ⟨41170, by decide⟩ ⟨41171, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140530) = [(41169, 2), (41170, 2), (41171, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum152 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum153 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum154 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q059.datum152 (mem205 Elkies28.K28Q059.datum152 hm0) ⟨41169, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum153 (mem205 Elkies28.K28Q059.datum153 hm1) ⟨41170, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum154 (mem205 Elkies28.K28Q059.datum154 hm2) ⟨41171, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140530

namespace Row140531
local instance : Fact (Nat.Prime 496487) := ⟨Elkies28.K28Q059.datum155.prime⟩
noncomputable def split : SplitData 496487 where
  t0 := Elkies28.K28Q059.datum155.translatedRoot
  t1 := Elkies28.K28Q059.datum156.translatedRoot
  t2 := Elkies28.K28Q059.datum157.translatedRoot
  exponent := Elkies28.K28Q059.datum155.exponent
  root0 := Elkies28.K28Q059.datum155.root
  root1 := Elkies28.K28Q059.datum156.root
  root2 := Elkies28.K28Q059.datum157.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140531)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41172, by decide⟩ ⟨41173, by decide⟩ ⟨41174, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140531) = [(41172, 2), (41173, 2), (41174, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum155 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum156 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum157 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q059.datum155 (mem205 Elkies28.K28Q059.datum155 hm0) ⟨41172, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum156 (mem205 Elkies28.K28Q059.datum156 hm1) ⟨41173, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum157 (mem205 Elkies28.K28Q059.datum157 hm2) ⟨41174, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140531

namespace Row140532
local instance : Fact (Nat.Prime 496579) := ⟨Elkies28.K28Q059.datum160.prime⟩
noncomputable def split : SplitData 496579 where
  t0 := Elkies28.K28Q059.datum160.translatedRoot
  t1 := Elkies28.K28Q059.datum161.translatedRoot
  t2 := Elkies28.K28Q059.datum162.translatedRoot
  exponent := Elkies28.K28Q059.datum160.exponent
  root0 := Elkies28.K28Q059.datum160.root
  root1 := Elkies28.K28Q059.datum161.root
  root2 := Elkies28.K28Q059.datum162.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140532)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41177, by decide⟩ ⟨41178, by decide⟩ ⟨41179, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140532) = [(41177, 2), (41178, 2), (41179, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum160 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum161 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum162 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q059.datum160 (mem205 Elkies28.K28Q059.datum160 hm0) ⟨41177, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum161 (mem205 Elkies28.K28Q059.datum161 hm1) ⟨41178, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum162 (mem205 Elkies28.K28Q059.datum162 hm2) ⟨41179, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140532

namespace Row140533
local instance : Fact (Nat.Prime 496949) := ⟨Elkies28.K28Q059.datum178.prime⟩
noncomputable def split : SplitData 496949 where
  t0 := Elkies28.K28Q059.datum178.translatedRoot
  t1 := Elkies28.K28Q059.datum179.translatedRoot
  t2 := Elkies28.K28Q059.datum180.translatedRoot
  exponent := Elkies28.K28Q059.datum178.exponent
  root0 := Elkies28.K28Q059.datum178.root
  root1 := Elkies28.K28Q059.datum179.root
  root2 := Elkies28.K28Q059.datum180.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140533)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41195, by decide⟩ ⟨41196, by decide⟩ ⟨41197, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140533) = [(41195, 2), (41196, 2), (41197, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum178 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum179 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum180 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q059.datum178 (mem205 Elkies28.K28Q059.datum178 hm0) ⟨41195, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum179 (mem205 Elkies28.K28Q059.datum179 hm1) ⟨41196, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum180 (mem205 Elkies28.K28Q059.datum180 hm2) ⟨41197, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140533

namespace Row140534
local instance : Fact (Nat.Prime 496999) := ⟨Elkies28.K28Q059.datum182.prime⟩
noncomputable def split : SplitData 496999 where
  t0 := Elkies28.K28Q059.datum182.translatedRoot
  t1 := Elkies28.K28Q059.datum183.translatedRoot
  t2 := Elkies28.K28Q059.datum184.translatedRoot
  exponent := Elkies28.K28Q059.datum182.exponent
  root0 := Elkies28.K28Q059.datum182.root
  root1 := Elkies28.K28Q059.datum183.root
  root2 := Elkies28.K28Q059.datum184.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140534)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41199, by decide⟩ ⟨41200, by decide⟩ ⟨41201, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140534) = [(41199, 2), (41200, 2), (41201, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum182 ∈ Elkies28.K28C205.rawData := by simp [Elkies28.K28C205.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum183 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum184 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q059.datum182 (mem205 Elkies28.K28Q059.datum182 hm0) ⟨41199, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum183 (mem206 Elkies28.K28Q059.datum183 hm1) ⟨41200, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum184 (mem206 Elkies28.K28Q059.datum184 hm2) ⟨41201, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140534

namespace Row140535
local instance : Fact (Nat.Prime 497011) := ⟨Elkies28.K28Q059.datum185.prime⟩
noncomputable def split : SplitData 497011 where
  t0 := Elkies28.K28Q059.datum185.translatedRoot
  t1 := Elkies28.K28Q059.datum186.translatedRoot
  t2 := Elkies28.K28Q059.datum187.translatedRoot
  exponent := Elkies28.K28Q059.datum185.exponent
  root0 := Elkies28.K28Q059.datum185.root
  root1 := Elkies28.K28Q059.datum186.root
  root2 := Elkies28.K28Q059.datum187.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140535)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41202, by decide⟩ ⟨41203, by decide⟩ ⟨41204, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140535) = [(41202, 2), (41203, 2), (41204, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum185 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum186 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum187 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q059.datum185 (mem206 Elkies28.K28Q059.datum185 hm0) ⟨41202, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum186 (mem206 Elkies28.K28Q059.datum186 hm1) ⟨41203, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum187 (mem206 Elkies28.K28Q059.datum187 hm2) ⟨41204, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140535

namespace Row140536
local instance : Fact (Nat.Prime 497047) := ⟨Elkies28.K28Q059.datum190.prime⟩
noncomputable def split : SplitData 497047 where
  t0 := Elkies28.K28Q059.datum190.translatedRoot
  t1 := Elkies28.K28Q059.datum191.translatedRoot
  t2 := Elkies28.K28Q059.datum192.translatedRoot
  exponent := Elkies28.K28Q059.datum190.exponent
  root0 := Elkies28.K28Q059.datum190.root
  root1 := Elkies28.K28Q059.datum191.root
  root2 := Elkies28.K28Q059.datum192.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140536)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41207, by decide⟩ ⟨41208, by decide⟩ ⟨41209, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140536) = [(41207, 2), (41208, 2), (41209, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum190 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum191 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum192 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q059.datum190 (mem206 Elkies28.K28Q059.datum190 hm0) ⟨41207, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum191 (mem206 Elkies28.K28Q059.datum191 hm1) ⟨41208, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum192 (mem206 Elkies28.K28Q059.datum192 hm2) ⟨41209, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140536

namespace Row140537
local instance : Fact (Nat.Prime 497051) := ⟨Elkies28.K28Q059.datum193.prime⟩
noncomputable def split : SplitData 497051 where
  t0 := Elkies28.K28Q059.datum193.translatedRoot
  t1 := Elkies28.K28Q059.datum194.translatedRoot
  t2 := Elkies28.K28Q059.datum195.translatedRoot
  exponent := Elkies28.K28Q059.datum193.exponent
  root0 := Elkies28.K28Q059.datum193.root
  root1 := Elkies28.K28Q059.datum194.root
  root2 := Elkies28.K28Q059.datum195.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140537)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41210, by decide⟩ ⟨41211, by decide⟩ ⟨41212, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140537) = [(41210, 2), (41211, 2), (41212, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum193 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum194 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum195 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q059.datum193 (mem206 Elkies28.K28Q059.datum193 hm0) ⟨41210, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum194 (mem206 Elkies28.K28Q059.datum194 hm1) ⟨41211, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum195 (mem206 Elkies28.K28Q059.datum195 hm2) ⟨41212, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140537

namespace Row140538
local instance : Fact (Nat.Prime 497171) := ⟨Elkies28.K28Q059.datum201.prime⟩
noncomputable def split : SplitData 497171 where
  t0 := Elkies28.K28Q059.datum201.translatedRoot
  t1 := Elkies28.K28Q059.datum202.translatedRoot
  t2 := Elkies28.K28Q059.datum203.translatedRoot
  exponent := Elkies28.K28Q059.datum201.exponent
  root0 := Elkies28.K28Q059.datum201.root
  root1 := Elkies28.K28Q059.datum202.root
  root2 := Elkies28.K28Q059.datum203.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140538)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41218, by decide⟩ ⟨41219, by decide⟩ ⟨41220, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140538) = [(41218, 2), (41219, 2), (41220, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum201 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum202 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum203 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q059.datum201 (mem206 Elkies28.K28Q059.datum201 hm0) ⟨41218, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum202 (mem206 Elkies28.K28Q059.datum202 hm1) ⟨41219, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum203 (mem206 Elkies28.K28Q059.datum203 hm2) ⟨41220, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140538

namespace Row140539
local instance : Fact (Nat.Prime 497257) := ⟨Elkies28.K28Q059.datum204.prime⟩
noncomputable def split : SplitData 497257 where
  t0 := Elkies28.K28Q059.datum204.translatedRoot
  t1 := Elkies28.K28Q059.datum205.translatedRoot
  t2 := Elkies28.K28Q059.datum206.translatedRoot
  exponent := Elkies28.K28Q059.datum204.exponent
  root0 := Elkies28.K28Q059.datum204.root
  root1 := Elkies28.K28Q059.datum205.root
  root2 := Elkies28.K28Q059.datum206.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140539)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41221, by decide⟩ ⟨41222, by decide⟩ ⟨41223, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140539) = [(41221, 2), (41222, 2), (41223, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum204 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum205 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum206 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q059.datum204 (mem206 Elkies28.K28Q059.datum204 hm0) ⟨41221, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum205 (mem206 Elkies28.K28Q059.datum205 hm1) ⟨41222, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum206 (mem206 Elkies28.K28Q059.datum206 hm2) ⟨41223, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140539

namespace Row140540
local instance : Fact (Nat.Prime 497279) := ⟨Elkies28.K28Q059.datum208.prime⟩
noncomputable def split : SplitData 497279 where
  t0 := Elkies28.K28Q059.datum208.translatedRoot
  t1 := Elkies28.K28Q059.datum209.translatedRoot
  t2 := Elkies28.K28Q059.datum210.translatedRoot
  exponent := Elkies28.K28Q059.datum208.exponent
  root0 := Elkies28.K28Q059.datum208.root
  root1 := Elkies28.K28Q059.datum209.root
  root2 := Elkies28.K28Q059.datum210.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140540)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41225, by decide⟩ ⟨41226, by decide⟩ ⟨41227, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140540) = [(41225, 2), (41226, 2), (41227, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum208 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum209 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum210 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q059.datum208 (mem206 Elkies28.K28Q059.datum208 hm0) ⟨41225, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum209 (mem206 Elkies28.K28Q059.datum209 hm1) ⟨41226, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum210 (mem206 Elkies28.K28Q059.datum210 hm2) ⟨41227, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140540

namespace Row140541
local instance : Fact (Nat.Prime 497291) := ⟨Elkies28.K28Q059.datum211.prime⟩
noncomputable def split : SplitData 497291 where
  t0 := Elkies28.K28Q059.datum211.translatedRoot
  t1 := Elkies28.K28Q059.datum212.translatedRoot
  t2 := Elkies28.K28Q059.datum213.translatedRoot
  exponent := Elkies28.K28Q059.datum211.exponent
  root0 := Elkies28.K28Q059.datum211.root
  root1 := Elkies28.K28Q059.datum212.root
  root2 := Elkies28.K28Q059.datum213.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140541)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41228, by decide⟩ ⟨41229, by decide⟩ ⟨41230, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140541) = [(41228, 2), (41229, 2), (41230, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum211 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum212 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum213 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q059.datum211 (mem206 Elkies28.K28Q059.datum211 hm0) ⟨41228, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum212 (mem206 Elkies28.K28Q059.datum212 hm1) ⟨41229, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum213 (mem206 Elkies28.K28Q059.datum213 hm2) ⟨41230, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140541

namespace Row140542
local instance : Fact (Nat.Prime 497323) := ⟨Elkies28.K28Q059.datum217.prime⟩
noncomputable def split : SplitData 497323 where
  t0 := Elkies28.K28Q059.datum217.translatedRoot
  t1 := Elkies28.K28Q059.datum218.translatedRoot
  t2 := Elkies28.K28Q059.datum219.translatedRoot
  exponent := Elkies28.K28Q059.datum217.exponent
  root0 := Elkies28.K28Q059.datum217.root
  root1 := Elkies28.K28Q059.datum218.root
  root2 := Elkies28.K28Q059.datum219.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140542)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41234, by decide⟩ ⟨41235, by decide⟩ ⟨41236, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140542) = [(41234, 2), (41235, 2), (41236, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum217 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum218 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum219 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q059.datum217 (mem206 Elkies28.K28Q059.datum217 hm0) ⟨41234, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum218 (mem206 Elkies28.K28Q059.datum218 hm1) ⟨41235, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum219 (mem206 Elkies28.K28Q059.datum219 hm2) ⟨41236, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140542

namespace Row140543
local instance : Fact (Nat.Prime 497351) := ⟨Elkies28.K28Q059.datum220.prime⟩
noncomputable def split : SplitData 497351 where
  t0 := Elkies28.K28Q059.datum220.translatedRoot
  t1 := Elkies28.K28Q059.datum221.translatedRoot
  t2 := Elkies28.K28Q059.datum222.translatedRoot
  exponent := Elkies28.K28Q059.datum220.exponent
  root0 := Elkies28.K28Q059.datum220.root
  root1 := Elkies28.K28Q059.datum221.root
  root2 := Elkies28.K28Q059.datum222.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140543)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41237, by decide⟩ ⟨41238, by decide⟩ ⟨41239, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140543) = [(41237, 2), (41238, 2), (41239, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum220 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum221 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum222 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q059.datum220 (mem206 Elkies28.K28Q059.datum220 hm0) ⟨41237, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum221 (mem206 Elkies28.K28Q059.datum221 hm1) ⟨41238, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum222 (mem206 Elkies28.K28Q059.datum222 hm2) ⟨41239, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140543

namespace Row140544
local instance : Fact (Nat.Prime 497461) := ⟨Elkies28.K28Q059.datum224.prime⟩
noncomputable def split : SplitData 497461 where
  t0 := Elkies28.K28Q059.datum224.translatedRoot
  t1 := Elkies28.K28Q059.datum225.translatedRoot
  t2 := Elkies28.K28Q059.datum226.translatedRoot
  exponent := Elkies28.K28Q059.datum224.exponent
  root0 := Elkies28.K28Q059.datum224.root
  root1 := Elkies28.K28Q059.datum225.root
  root2 := Elkies28.K28Q059.datum226.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140544)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41241, by decide⟩ ⟨41242, by decide⟩ ⟨41243, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140544) = [(41241, 2), (41242, 2), (41243, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum224 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum225 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum226 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q059.datum224 (mem206 Elkies28.K28Q059.datum224 hm0) ⟨41241, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum225 (mem206 Elkies28.K28Q059.datum225 hm1) ⟨41242, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum226 (mem206 Elkies28.K28Q059.datum226 hm2) ⟨41243, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140544

namespace Row140545
local instance : Fact (Nat.Prime 497491) := ⟨Elkies28.K28Q059.datum228.prime⟩
noncomputable def split : SplitData 497491 where
  t0 := Elkies28.K28Q059.datum228.translatedRoot
  t1 := Elkies28.K28Q059.datum229.translatedRoot
  t2 := Elkies28.K28Q059.datum230.translatedRoot
  exponent := Elkies28.K28Q059.datum228.exponent
  root0 := Elkies28.K28Q059.datum228.root
  root1 := Elkies28.K28Q059.datum229.root
  root2 := Elkies28.K28Q059.datum230.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140545)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41245, by decide⟩ ⟨41246, by decide⟩ ⟨41247, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140545) = [(41245, 2), (41246, 2), (41247, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum228 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum229 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum230 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q059.datum228 (mem206 Elkies28.K28Q059.datum228 hm0) ⟨41245, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum229 (mem206 Elkies28.K28Q059.datum229 hm1) ⟨41246, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum230 (mem206 Elkies28.K28Q059.datum230 hm2) ⟨41247, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140545

namespace Row140546
local instance : Fact (Nat.Prime 497597) := ⟨Elkies28.K28Q059.datum236.prime⟩
noncomputable def split : SplitData 497597 where
  t0 := Elkies28.K28Q059.datum236.translatedRoot
  t1 := Elkies28.K28Q059.datum237.translatedRoot
  t2 := Elkies28.K28Q059.datum238.translatedRoot
  exponent := Elkies28.K28Q059.datum236.exponent
  root0 := Elkies28.K28Q059.datum236.root
  root1 := Elkies28.K28Q059.datum237.root
  root2 := Elkies28.K28Q059.datum238.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140546)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41253, by decide⟩ ⟨41254, by decide⟩ ⟨41255, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140546) = [(41253, 2), (41254, 2), (41255, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum236 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum237 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum238 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q059.datum236 (mem206 Elkies28.K28Q059.datum236 hm0) ⟨41253, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum237 (mem206 Elkies28.K28Q059.datum237 hm1) ⟨41254, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum238 (mem206 Elkies28.K28Q059.datum238 hm2) ⟨41255, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140546

namespace Row140547
local instance : Fact (Nat.Prime 497603) := ⟨Elkies28.K28Q059.datum239.prime⟩
noncomputable def split : SplitData 497603 where
  t0 := Elkies28.K28Q059.datum239.translatedRoot
  t1 := Elkies28.K28Q059.datum240.translatedRoot
  t2 := Elkies28.K28Q059.datum241.translatedRoot
  exponent := Elkies28.K28Q059.datum239.exponent
  root0 := Elkies28.K28Q059.datum239.root
  root1 := Elkies28.K28Q059.datum240.root
  root2 := Elkies28.K28Q059.datum241.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140547)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨41256, by decide⟩ ⟨41257, by decide⟩ ⟨41258, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140547) = [(41256, 2), (41257, 2), (41258, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum239 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum240 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum241 ∈ Elkies28.K28C206.rawData := by simp [Elkies28.K28C206.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q059.datum239 (mem206 Elkies28.K28Q059.datum239 hm0) ⟨41256, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum240 (mem206 Elkies28.K28Q059.datum240 hm1) ⟨41257, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q059.datum241 (mem206 Elkies28.K28Q059.datum241 hm2) ⟨41258, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140547

def part000 : List (Fin 149155) := [rowFin 140448, rowFin 140449, rowFin 140450, rowFin 140451, rowFin 140452, rowFin 140453, rowFin 140454, rowFin 140455, rowFin 140456, rowFin 140457]

def part001 : List (Fin 149155) := [rowFin 140458, rowFin 140459, rowFin 140460, rowFin 140461, rowFin 140462, rowFin 140463, rowFin 140464, rowFin 140465, rowFin 140466, rowFin 140467]

def part002 : List (Fin 149155) := [rowFin 140468, rowFin 140469, rowFin 140470, rowFin 140471, rowFin 140472, rowFin 140473, rowFin 140474, rowFin 140475, rowFin 140476, rowFin 140477]

def part003 : List (Fin 149155) := [rowFin 140478, rowFin 140479, rowFin 140480, rowFin 140481, rowFin 140482, rowFin 140483, rowFin 140484, rowFin 140485, rowFin 140486, rowFin 140487]

def part004 : List (Fin 149155) := [rowFin 140488, rowFin 140489, rowFin 140490, rowFin 140491, rowFin 140492, rowFin 140493, rowFin 140494, rowFin 140495, rowFin 140496, rowFin 140497]

def part005 : List (Fin 149155) := [rowFin 140498, rowFin 140499, rowFin 140500, rowFin 140501, rowFin 140502, rowFin 140503, rowFin 140504, rowFin 140505, rowFin 140506, rowFin 140507]

def part006 : List (Fin 149155) := [rowFin 140508, rowFin 140509, rowFin 140510, rowFin 140511, rowFin 140512, rowFin 140513, rowFin 140514, rowFin 140515, rowFin 140516, rowFin 140517]

def part007 : List (Fin 149155) := [rowFin 140518, rowFin 140519, rowFin 140520, rowFin 140521, rowFin 140522, rowFin 140523, rowFin 140524, rowFin 140525, rowFin 140526, rowFin 140527]

def part008 : List (Fin 149155) := [rowFin 140528, rowFin 140529, rowFin 140530, rowFin 140531, rowFin 140532, rowFin 140533, rowFin 140534, rowFin 140535, rowFin 140536, rowFin 140537]

def part009 : List (Fin 149155) := [rowFin 140538, rowFin 140539, rowFin 140540, rowFin 140541, rowFin 140542, rowFin 140543, rowFin 140544, rowFin 140545, rowFin 140546, rowFin 140547]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140448.done (And.intro Row140449.done (And.intro Row140450.done (And.intro Row140451.done (And.intro Row140452.done (And.intro Row140453.done (And.intro Row140454.done (And.intro Row140455.done (And.intro Row140456.done (Row140457.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140458.done (And.intro Row140459.done (And.intro Row140460.done (And.intro Row140461.done (And.intro Row140462.done (And.intro Row140463.done (And.intro Row140464.done (And.intro Row140465.done (And.intro Row140466.done (Row140467.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140468.done (And.intro Row140469.done (And.intro Row140470.done (And.intro Row140471.done (And.intro Row140472.done (And.intro Row140473.done (And.intro Row140474.done (And.intro Row140475.done (And.intro Row140476.done (Row140477.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140478.done (And.intro Row140479.done (And.intro Row140480.done (And.intro Row140481.done (And.intro Row140482.done (And.intro Row140483.done (And.intro Row140484.done (And.intro Row140485.done (And.intro Row140486.done (Row140487.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140488.done (And.intro Row140489.done (And.intro Row140490.done (And.intro Row140491.done (And.intro Row140492.done (And.intro Row140493.done (And.intro Row140494.done (And.intro Row140495.done (And.intro Row140496.done (Row140497.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140498.done (And.intro Row140499.done (And.intro Row140500.done (And.intro Row140501.done (And.intro Row140502.done (And.intro Row140503.done (And.intro Row140504.done (And.intro Row140505.done (And.intro Row140506.done (Row140507.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140508.done (And.intro Row140509.done (And.intro Row140510.done (And.intro Row140511.done (And.intro Row140512.done (And.intro Row140513.done (And.intro Row140514.done (And.intro Row140515.done (And.intro Row140516.done (Row140517.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140518.done (And.intro Row140519.done (And.intro Row140520.done (And.intro Row140521.done (And.intro Row140522.done (And.intro Row140523.done (And.intro Row140524.done (And.intro Row140525.done (And.intro Row140526.done (Row140527.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140528.done (And.intro Row140529.done (And.intro Row140530.done (And.intro Row140531.done (And.intro Row140532.done (And.intro Row140533.done (And.intro Row140534.done (And.intro Row140535.done (And.intro Row140536.done (Row140537.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140538.done (And.intro Row140539.done (And.intro Row140540.done (And.intro Row140541.done (And.intro Row140542.done (And.intro Row140543.done (And.intro Row140544.done (And.intro Row140545.done (And.intro Row140546.done (Row140547.done)))))))))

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
end Elkies28.ScalarShards.G069
