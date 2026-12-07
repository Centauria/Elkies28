import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Z009

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G095
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem282 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C282.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N004.rawData,
    Elkies28.K28T00N035.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))

private lemma mem283 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C283.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N004.rawData,
    Elkies28.K28T00N035.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))

private lemma mem284 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C284.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N004.rawData,
    Elkies28.K28T00N035.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))

private lemma mem285 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C285.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N004.rawData,
    Elkies28.K28T00N035.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))

namespace Row143048
local instance : Fact (Nat.Prime 701399) := ⟨Elkies28.K28Z009.datum046.prime⟩
noncomputable def split : SplitData 701399 where
  t0 := Elkies28.K28Z009.datum046.translatedRoot
  t1 := Elkies28.K28Z009.datum047.translatedRoot
  t2 := Elkies28.K28Z009.datum048.translatedRoot
  exponent := Elkies28.K28Z009.datum046.exponent
  root0 := Elkies28.K28Z009.datum046.root
  root1 := Elkies28.K28Z009.datum047.root
  root2 := Elkies28.K28Z009.datum048.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143048)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56463, by decide⟩ ⟨56464, by decide⟩ ⟨56465, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143048) = [(56463, 2), (56464, 2), (56465, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum046 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum047 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum048 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum046 (mem282 Elkies28.K28Z009.datum046 hm0) ⟨56463, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum047 (mem282 Elkies28.K28Z009.datum047 hm1) ⟨56464, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum048 (mem282 Elkies28.K28Z009.datum048 hm2) ⟨56465, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143048

namespace Row143049
local instance : Fact (Nat.Prime 701507) := ⟨Elkies28.K28Z009.datum057.prime⟩
noncomputable def split : SplitData 701507 where
  t0 := Elkies28.K28Z009.datum057.translatedRoot
  t1 := Elkies28.K28Z009.datum058.translatedRoot
  t2 := Elkies28.K28Z009.datum059.translatedRoot
  exponent := Elkies28.K28Z009.datum057.exponent
  root0 := Elkies28.K28Z009.datum057.root
  root1 := Elkies28.K28Z009.datum058.root
  root2 := Elkies28.K28Z009.datum059.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143049)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56474, by decide⟩ ⟨56475, by decide⟩ ⟨56476, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143049) = [(56474, 2), (56475, 2), (56476, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum057 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum058 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum059 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum057 (mem282 Elkies28.K28Z009.datum057 hm0) ⟨56474, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum058 (mem282 Elkies28.K28Z009.datum058 hm1) ⟨56475, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum059 (mem282 Elkies28.K28Z009.datum059 hm2) ⟨56476, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143049

namespace Row143050
local instance : Fact (Nat.Prime 701627) := ⟨Elkies28.K28Z009.datum065.prime⟩
noncomputable def split : SplitData 701627 where
  t0 := Elkies28.K28Z009.datum065.translatedRoot
  t1 := Elkies28.K28Z009.datum066.translatedRoot
  t2 := Elkies28.K28Z009.datum067.translatedRoot
  exponent := Elkies28.K28Z009.datum065.exponent
  root0 := Elkies28.K28Z009.datum065.root
  root1 := Elkies28.K28Z009.datum066.root
  root2 := Elkies28.K28Z009.datum067.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143050)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56482, by decide⟩ ⟨56483, by decide⟩ ⟨56484, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143050) = [(56482, 2), (56483, 2), (56484, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum065 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum066 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum067 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum065 (mem282 Elkies28.K28Z009.datum065 hm0) ⟨56482, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum066 (mem282 Elkies28.K28Z009.datum066 hm1) ⟨56483, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum067 (mem282 Elkies28.K28Z009.datum067 hm2) ⟨56484, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143050

namespace Row143051
local instance : Fact (Nat.Prime 701653) := ⟨Elkies28.K28Z009.datum069.prime⟩
noncomputable def split : SplitData 701653 where
  t0 := Elkies28.K28Z009.datum069.translatedRoot
  t1 := Elkies28.K28Z009.datum070.translatedRoot
  t2 := Elkies28.K28Z009.datum071.translatedRoot
  exponent := Elkies28.K28Z009.datum069.exponent
  root0 := Elkies28.K28Z009.datum069.root
  root1 := Elkies28.K28Z009.datum070.root
  root2 := Elkies28.K28Z009.datum071.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143051)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56486, by decide⟩ ⟨56487, by decide⟩ ⟨56488, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143051) = [(56486, 2), (56487, 2), (56488, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum069 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum070 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum071 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum069 (mem282 Elkies28.K28Z009.datum069 hm0) ⟨56486, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum070 (mem282 Elkies28.K28Z009.datum070 hm1) ⟨56487, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum071 (mem282 Elkies28.K28Z009.datum071 hm2) ⟨56488, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143051

namespace Row143052
local instance : Fact (Nat.Prime 701719) := ⟨Elkies28.K28Z009.datum075.prime⟩
noncomputable def split : SplitData 701719 where
  t0 := Elkies28.K28Z009.datum075.translatedRoot
  t1 := Elkies28.K28Z009.datum076.translatedRoot
  t2 := Elkies28.K28Z009.datum077.translatedRoot
  exponent := Elkies28.K28Z009.datum075.exponent
  root0 := Elkies28.K28Z009.datum075.root
  root1 := Elkies28.K28Z009.datum076.root
  root2 := Elkies28.K28Z009.datum077.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143052)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56492, by decide⟩ ⟨56493, by decide⟩ ⟨56494, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143052) = [(56492, 2), (56493, 2), (56494, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum075 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum076 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum077 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum075 (mem282 Elkies28.K28Z009.datum075 hm0) ⟨56492, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum076 (mem282 Elkies28.K28Z009.datum076 hm1) ⟨56493, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum077 (mem282 Elkies28.K28Z009.datum077 hm2) ⟨56494, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143052

namespace Row143053
local instance : Fact (Nat.Prime 701791) := ⟨Elkies28.K28Z009.datum081.prime⟩
noncomputable def split : SplitData 701791 where
  t0 := Elkies28.K28Z009.datum081.translatedRoot
  t1 := Elkies28.K28Z009.datum082.translatedRoot
  t2 := Elkies28.K28Z009.datum083.translatedRoot
  exponent := Elkies28.K28Z009.datum081.exponent
  root0 := Elkies28.K28Z009.datum081.root
  root1 := Elkies28.K28Z009.datum082.root
  root2 := Elkies28.K28Z009.datum083.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143053)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56498, by decide⟩ ⟨56499, by decide⟩ ⟨56500, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143053) = [(56498, 2), (56499, 2), (56500, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum081 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum082 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum083 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum081 (mem282 Elkies28.K28Z009.datum081 hm0) ⟨56498, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum082 (mem282 Elkies28.K28Z009.datum082 hm1) ⟨56499, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum083 (mem282 Elkies28.K28Z009.datum083 hm2) ⟨56500, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143053

namespace Row143054
local instance : Fact (Nat.Prime 701957) := ⟨Elkies28.K28Z009.datum088.prime⟩
noncomputable def split : SplitData 701957 where
  t0 := Elkies28.K28Z009.datum088.translatedRoot
  t1 := Elkies28.K28Z009.datum089.translatedRoot
  t2 := Elkies28.K28Z009.datum090.translatedRoot
  exponent := Elkies28.K28Z009.datum088.exponent
  root0 := Elkies28.K28Z009.datum088.root
  root1 := Elkies28.K28Z009.datum089.root
  root2 := Elkies28.K28Z009.datum090.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143054)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56505, by decide⟩ ⟨56506, by decide⟩ ⟨56507, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143054) = [(56505, 2), (56506, 2), (56507, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum088 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum089 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum090 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum088 (mem282 Elkies28.K28Z009.datum088 hm0) ⟨56505, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum089 (mem282 Elkies28.K28Z009.datum089 hm1) ⟨56506, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum090 (mem282 Elkies28.K28Z009.datum090 hm2) ⟨56507, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143054

namespace Row143055
local instance : Fact (Nat.Prime 702139) := ⟨Elkies28.K28Z009.datum099.prime⟩
noncomputable def split : SplitData 702139 where
  t0 := Elkies28.K28Z009.datum099.translatedRoot
  t1 := Elkies28.K28Z009.datum100.translatedRoot
  t2 := Elkies28.K28Z009.datum101.translatedRoot
  exponent := Elkies28.K28Z009.datum099.exponent
  root0 := Elkies28.K28Z009.datum099.root
  root1 := Elkies28.K28Z009.datum100.root
  root2 := Elkies28.K28Z009.datum101.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143055)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56516, by decide⟩ ⟨56517, by decide⟩ ⟨56518, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143055) = [(56516, 2), (56517, 2), (56518, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum099 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum100 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum101 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum099 (mem282 Elkies28.K28Z009.datum099 hm0) ⟨56516, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum100 (mem282 Elkies28.K28Z009.datum100 hm1) ⟨56517, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum101 (mem282 Elkies28.K28Z009.datum101 hm2) ⟨56518, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143055

namespace Row143056
local instance : Fact (Nat.Prime 702179) := ⟨Elkies28.K28Z009.datum102.prime⟩
noncomputable def split : SplitData 702179 where
  t0 := Elkies28.K28Z009.datum102.translatedRoot
  t1 := Elkies28.K28Z009.datum103.translatedRoot
  t2 := Elkies28.K28Z009.datum104.translatedRoot
  exponent := Elkies28.K28Z009.datum102.exponent
  root0 := Elkies28.K28Z009.datum102.root
  root1 := Elkies28.K28Z009.datum103.root
  root2 := Elkies28.K28Z009.datum104.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143056)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56519, by decide⟩ ⟨56520, by decide⟩ ⟨56521, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143056) = [(56519, 2), (56520, 2), (56521, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum102 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum103 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum104 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum102 (mem282 Elkies28.K28Z009.datum102 hm0) ⟨56519, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum103 (mem282 Elkies28.K28Z009.datum103 hm1) ⟨56520, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum104 (mem282 Elkies28.K28Z009.datum104 hm2) ⟨56521, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143056

namespace Row143057
local instance : Fact (Nat.Prime 702193) := ⟨Elkies28.K28Z009.datum105.prime⟩
noncomputable def split : SplitData 702193 where
  t0 := Elkies28.K28Z009.datum105.translatedRoot
  t1 := Elkies28.K28Z009.datum106.translatedRoot
  t2 := Elkies28.K28Z009.datum107.translatedRoot
  exponent := Elkies28.K28Z009.datum105.exponent
  root0 := Elkies28.K28Z009.datum105.root
  root1 := Elkies28.K28Z009.datum106.root
  root2 := Elkies28.K28Z009.datum107.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143057)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56522, by decide⟩ ⟨56523, by decide⟩ ⟨56524, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143057) = [(56522, 2), (56523, 2), (56524, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum105 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum106 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum107 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum105 (mem282 Elkies28.K28Z009.datum105 hm0) ⟨56522, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum106 (mem282 Elkies28.K28Z009.datum106 hm1) ⟨56523, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum107 (mem282 Elkies28.K28Z009.datum107 hm2) ⟨56524, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143057

namespace Row143058
local instance : Fact (Nat.Prime 702199) := ⟨Elkies28.K28Z009.datum108.prime⟩
noncomputable def split : SplitData 702199 where
  t0 := Elkies28.K28Z009.datum108.translatedRoot
  t1 := Elkies28.K28Z009.datum109.translatedRoot
  t2 := Elkies28.K28Z009.datum110.translatedRoot
  exponent := Elkies28.K28Z009.datum108.exponent
  root0 := Elkies28.K28Z009.datum108.root
  root1 := Elkies28.K28Z009.datum109.root
  root2 := Elkies28.K28Z009.datum110.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143058)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56525, by decide⟩ ⟨56526, by decide⟩ ⟨56527, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143058) = [(56525, 2), (56526, 2), (56527, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum108 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum109 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum110 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum108 (mem282 Elkies28.K28Z009.datum108 hm0) ⟨56525, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum109 (mem282 Elkies28.K28Z009.datum109 hm1) ⟨56526, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum110 (mem282 Elkies28.K28Z009.datum110 hm2) ⟨56527, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143058

namespace Row143059
local instance : Fact (Nat.Prime 702283) := ⟨Elkies28.K28Z009.datum113.prime⟩
noncomputable def split : SplitData 702283 where
  t0 := Elkies28.K28Z009.datum113.translatedRoot
  t1 := Elkies28.K28Z009.datum114.translatedRoot
  t2 := Elkies28.K28Z009.datum115.translatedRoot
  exponent := Elkies28.K28Z009.datum113.exponent
  root0 := Elkies28.K28Z009.datum113.root
  root1 := Elkies28.K28Z009.datum114.root
  root2 := Elkies28.K28Z009.datum115.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143059)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56530, by decide⟩ ⟨56531, by decide⟩ ⟨56532, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143059) = [(56530, 2), (56531, 2), (56532, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum113 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum114 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum115 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum113 (mem282 Elkies28.K28Z009.datum113 hm0) ⟨56530, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum114 (mem282 Elkies28.K28Z009.datum114 hm1) ⟨56531, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum115 (mem282 Elkies28.K28Z009.datum115 hm2) ⟨56532, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143059

namespace Row143060
local instance : Fact (Nat.Prime 702341) := ⟨Elkies28.K28Z009.datum118.prime⟩
noncomputable def split : SplitData 702341 where
  t0 := Elkies28.K28Z009.datum118.translatedRoot
  t1 := Elkies28.K28Z009.datum119.translatedRoot
  t2 := Elkies28.K28Z009.datum120.translatedRoot
  exponent := Elkies28.K28Z009.datum118.exponent
  root0 := Elkies28.K28Z009.datum118.root
  root1 := Elkies28.K28Z009.datum119.root
  root2 := Elkies28.K28Z009.datum120.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143060)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56535, by decide⟩ ⟨56536, by decide⟩ ⟨56537, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143060) = [(56535, 2), (56536, 2), (56537, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum118 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum119 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum120 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum118 (mem282 Elkies28.K28Z009.datum118 hm0) ⟨56535, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum119 (mem282 Elkies28.K28Z009.datum119 hm1) ⟨56536, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum120 (mem282 Elkies28.K28Z009.datum120 hm2) ⟨56537, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143060

namespace Row143061
local instance : Fact (Nat.Prime 702379) := ⟨Elkies28.K28Z009.datum124.prime⟩
noncomputable def split : SplitData 702379 where
  t0 := Elkies28.K28Z009.datum124.translatedRoot
  t1 := Elkies28.K28Z009.datum125.translatedRoot
  t2 := Elkies28.K28Z009.datum126.translatedRoot
  exponent := Elkies28.K28Z009.datum124.exponent
  root0 := Elkies28.K28Z009.datum124.root
  root1 := Elkies28.K28Z009.datum125.root
  root2 := Elkies28.K28Z009.datum126.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143061)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56541, by decide⟩ ⟨56542, by decide⟩ ⟨56543, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143061) = [(56541, 2), (56542, 2), (56543, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum124 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum125 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum126 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum124 (mem282 Elkies28.K28Z009.datum124 hm0) ⟨56541, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum125 (mem282 Elkies28.K28Z009.datum125 hm1) ⟨56542, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum126 (mem282 Elkies28.K28Z009.datum126 hm2) ⟨56543, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143061

namespace Row143062
local instance : Fact (Nat.Prime 702557) := ⟨Elkies28.K28Z009.datum140.prime⟩
noncomputable def split : SplitData 702557 where
  t0 := Elkies28.K28Z009.datum140.translatedRoot
  t1 := Elkies28.K28Z009.datum141.translatedRoot
  t2 := Elkies28.K28Z009.datum142.translatedRoot
  exponent := Elkies28.K28Z009.datum140.exponent
  root0 := Elkies28.K28Z009.datum140.root
  root1 := Elkies28.K28Z009.datum141.root
  root2 := Elkies28.K28Z009.datum142.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143062)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56557, by decide⟩ ⟨56558, by decide⟩ ⟨56559, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143062) = [(56557, 2), (56558, 2), (56559, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum140 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum141 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum142 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum140 (mem282 Elkies28.K28Z009.datum140 hm0) ⟨56557, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum141 (mem282 Elkies28.K28Z009.datum141 hm1) ⟨56558, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum142 (mem282 Elkies28.K28Z009.datum142 hm2) ⟨56559, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143062

namespace Row143063
local instance : Fact (Nat.Prime 702607) := ⟨Elkies28.K28Z009.datum146.prime⟩
noncomputable def split : SplitData 702607 where
  t0 := Elkies28.K28Z009.datum146.translatedRoot
  t1 := Elkies28.K28Z009.datum147.translatedRoot
  t2 := Elkies28.K28Z009.datum148.translatedRoot
  exponent := Elkies28.K28Z009.datum146.exponent
  root0 := Elkies28.K28Z009.datum146.root
  root1 := Elkies28.K28Z009.datum147.root
  root2 := Elkies28.K28Z009.datum148.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143063)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56563, by decide⟩ ⟨56564, by decide⟩ ⟨56565, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143063) = [(56563, 2), (56564, 2), (56565, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum146 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum147 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum148 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum146 (mem282 Elkies28.K28Z009.datum146 hm0) ⟨56563, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum147 (mem282 Elkies28.K28Z009.datum147 hm1) ⟨56564, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum148 (mem282 Elkies28.K28Z009.datum148 hm2) ⟨56565, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143063

namespace Row143064
local instance : Fact (Nat.Prime 702731) := ⟨Elkies28.K28Z009.datum152.prime⟩
noncomputable def split : SplitData 702731 where
  t0 := Elkies28.K28Z009.datum152.translatedRoot
  t1 := Elkies28.K28Z009.datum153.translatedRoot
  t2 := Elkies28.K28Z009.datum154.translatedRoot
  exponent := Elkies28.K28Z009.datum152.exponent
  root0 := Elkies28.K28Z009.datum152.root
  root1 := Elkies28.K28Z009.datum153.root
  root2 := Elkies28.K28Z009.datum154.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143064)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56569, by decide⟩ ⟨56570, by decide⟩ ⟨56571, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143064) = [(56569, 2), (56570, 2), (56571, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum152 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum153 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum154 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum152 (mem282 Elkies28.K28Z009.datum152 hm0) ⟨56569, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum153 (mem282 Elkies28.K28Z009.datum153 hm1) ⟨56570, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum154 (mem282 Elkies28.K28Z009.datum154 hm2) ⟨56571, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143064

namespace Row143065
local instance : Fact (Nat.Prime 702743) := ⟨Elkies28.K28Z009.datum156.prime⟩
noncomputable def split : SplitData 702743 where
  t0 := Elkies28.K28Z009.datum156.translatedRoot
  t1 := Elkies28.K28Z009.datum157.translatedRoot
  t2 := Elkies28.K28Z009.datum158.translatedRoot
  exponent := Elkies28.K28Z009.datum156.exponent
  root0 := Elkies28.K28Z009.datum156.root
  root1 := Elkies28.K28Z009.datum157.root
  root2 := Elkies28.K28Z009.datum158.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143065)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56573, by decide⟩ ⟨56574, by decide⟩ ⟨56575, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143065) = [(56573, 2), (56574, 2), (56575, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum156 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum157 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum158 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum156 (mem282 Elkies28.K28Z009.datum156 hm0) ⟨56573, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum157 (mem282 Elkies28.K28Z009.datum157 hm1) ⟨56574, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum158 (mem282 Elkies28.K28Z009.datum158 hm2) ⟨56575, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143065

namespace Row143066
local instance : Fact (Nat.Prime 702887) := ⟨Elkies28.K28Z009.datum162.prime⟩
noncomputable def split : SplitData 702887 where
  t0 := Elkies28.K28Z009.datum162.translatedRoot
  t1 := Elkies28.K28Z009.datum163.translatedRoot
  t2 := Elkies28.K28Z009.datum164.translatedRoot
  exponent := Elkies28.K28Z009.datum162.exponent
  root0 := Elkies28.K28Z009.datum162.root
  root1 := Elkies28.K28Z009.datum163.root
  root2 := Elkies28.K28Z009.datum164.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143066)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56579, by decide⟩ ⟨56580, by decide⟩ ⟨56581, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143066) = [(56579, 2), (56580, 2), (56581, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum162 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum163 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum164 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum162 (mem282 Elkies28.K28Z009.datum162 hm0) ⟨56579, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum163 (mem282 Elkies28.K28Z009.datum163 hm1) ⟨56580, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum164 (mem282 Elkies28.K28Z009.datum164 hm2) ⟨56581, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143066

namespace Row143067
local instance : Fact (Nat.Prime 702913) := ⟨Elkies28.K28Z009.datum165.prime⟩
noncomputable def split : SplitData 702913 where
  t0 := Elkies28.K28Z009.datum165.translatedRoot
  t1 := Elkies28.K28Z009.datum166.translatedRoot
  t2 := Elkies28.K28Z009.datum167.translatedRoot
  exponent := Elkies28.K28Z009.datum165.exponent
  root0 := Elkies28.K28Z009.datum165.root
  root1 := Elkies28.K28Z009.datum166.root
  root2 := Elkies28.K28Z009.datum167.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143067)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56582, by decide⟩ ⟨56583, by decide⟩ ⟨56584, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143067) = [(56582, 2), (56583, 2), (56584, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum165 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum166 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum167 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum165 (mem282 Elkies28.K28Z009.datum165 hm0) ⟨56582, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum166 (mem282 Elkies28.K28Z009.datum166 hm1) ⟨56583, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum167 (mem282 Elkies28.K28Z009.datum167 hm2) ⟨56584, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143067

namespace Row143068
local instance : Fact (Nat.Prime 703127) := ⟨Elkies28.K28Z009.datum176.prime⟩
noncomputable def split : SplitData 703127 where
  t0 := Elkies28.K28Z009.datum176.translatedRoot
  t1 := Elkies28.K28Z009.datum177.translatedRoot
  t2 := Elkies28.K28Z009.datum178.translatedRoot
  exponent := Elkies28.K28Z009.datum176.exponent
  root0 := Elkies28.K28Z009.datum176.root
  root1 := Elkies28.K28Z009.datum177.root
  root2 := Elkies28.K28Z009.datum178.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143068)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56593, by decide⟩ ⟨56594, by decide⟩ ⟨56595, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143068) = [(56593, 2), (56594, 2), (56595, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum176 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum177 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum178 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum176 (mem282 Elkies28.K28Z009.datum176 hm0) ⟨56593, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum177 (mem282 Elkies28.K28Z009.datum177 hm1) ⟨56594, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum178 (mem282 Elkies28.K28Z009.datum178 hm2) ⟨56595, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143068

namespace Row143069
local instance : Fact (Nat.Prime 703193) := ⟨Elkies28.K28Z009.datum179.prime⟩
noncomputable def split : SplitData 703193 where
  t0 := Elkies28.K28Z009.datum179.translatedRoot
  t1 := Elkies28.K28Z009.datum180.translatedRoot
  t2 := Elkies28.K28Z009.datum181.translatedRoot
  exponent := Elkies28.K28Z009.datum179.exponent
  root0 := Elkies28.K28Z009.datum179.root
  root1 := Elkies28.K28Z009.datum180.root
  root2 := Elkies28.K28Z009.datum181.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143069)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56596, by decide⟩ ⟨56597, by decide⟩ ⟨56598, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143069) = [(56596, 2), (56597, 2), (56598, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum179 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum180 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum181 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum179 (mem282 Elkies28.K28Z009.datum179 hm0) ⟨56596, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum180 (mem282 Elkies28.K28Z009.datum180 hm1) ⟨56597, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum181 (mem282 Elkies28.K28Z009.datum181 hm2) ⟨56598, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143069

namespace Row143070
local instance : Fact (Nat.Prime 703211) := ⟨Elkies28.K28Z009.datum182.prime⟩
noncomputable def split : SplitData 703211 where
  t0 := Elkies28.K28Z009.datum182.translatedRoot
  t1 := Elkies28.K28Z009.datum183.translatedRoot
  t2 := Elkies28.K28Z009.datum184.translatedRoot
  exponent := Elkies28.K28Z009.datum182.exponent
  root0 := Elkies28.K28Z009.datum182.root
  root1 := Elkies28.K28Z009.datum183.root
  root2 := Elkies28.K28Z009.datum184.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143070)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56599, by decide⟩ ⟨56600, by decide⟩ ⟨56601, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143070) = [(56599, 2), (56600, 2), (56601, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum182 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum183 ∈ Elkies28.K28C283.rawData := by simp [Elkies28.K28C283.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum184 ∈ Elkies28.K28C283.rawData := by simp [Elkies28.K28C283.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum182 (mem282 Elkies28.K28Z009.datum182 hm0) ⟨56599, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum183 (mem283 Elkies28.K28Z009.datum183 hm1) ⟨56600, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum184 (mem283 Elkies28.K28Z009.datum184 hm2) ⟨56601, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143070

namespace Row143071
local instance : Fact (Nat.Prime 703357) := ⟨Elkies28.K28Z009.datum192.prime⟩
noncomputable def split : SplitData 703357 where
  t0 := Elkies28.K28Z009.datum192.translatedRoot
  t1 := Elkies28.K28Z009.datum193.translatedRoot
  t2 := Elkies28.K28Z009.datum194.translatedRoot
  exponent := Elkies28.K28Z009.datum192.exponent
  root0 := Elkies28.K28Z009.datum192.root
  root1 := Elkies28.K28Z009.datum193.root
  root2 := Elkies28.K28Z009.datum194.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143071)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56609, by decide⟩ ⟨56610, by decide⟩ ⟨56611, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143071) = [(56609, 2), (56610, 2), (56611, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum192 ∈ Elkies28.K28C283.rawData := by simp [Elkies28.K28C283.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum193 ∈ Elkies28.K28C283.rawData := by simp [Elkies28.K28C283.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum194 ∈ Elkies28.K28C283.rawData := by simp [Elkies28.K28C283.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum192 (mem283 Elkies28.K28Z009.datum192 hm0) ⟨56609, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum193 (mem283 Elkies28.K28Z009.datum193 hm1) ⟨56610, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum194 (mem283 Elkies28.K28Z009.datum194 hm2) ⟨56611, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143071

namespace Row143072
local instance : Fact (Nat.Prime 703379) := ⟨Elkies28.K28Z009.datum195.prime⟩
noncomputable def split : SplitData 703379 where
  t0 := Elkies28.K28Z009.datum195.translatedRoot
  t1 := Elkies28.K28Z009.datum196.translatedRoot
  t2 := Elkies28.K28Z009.datum197.translatedRoot
  exponent := Elkies28.K28Z009.datum195.exponent
  root0 := Elkies28.K28Z009.datum195.root
  root1 := Elkies28.K28Z009.datum196.root
  root2 := Elkies28.K28Z009.datum197.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143072)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56612, by decide⟩ ⟨56613, by decide⟩ ⟨56614, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143072) = [(56612, 2), (56613, 2), (56614, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum195 ∈ Elkies28.K28C283.rawData := by simp [Elkies28.K28C283.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum196 ∈ Elkies28.K28C283.rawData := by simp [Elkies28.K28C283.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum197 ∈ Elkies28.K28C283.rawData := by simp [Elkies28.K28C283.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum195 (mem283 Elkies28.K28Z009.datum195 hm0) ⟨56612, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum196 (mem283 Elkies28.K28Z009.datum196 hm1) ⟨56613, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum197 (mem283 Elkies28.K28Z009.datum197 hm2) ⟨56614, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143072

namespace Row143073
local instance : Fact (Nat.Prime 703559) := ⟨Elkies28.K28Z009.datum207.prime⟩
noncomputable def split : SplitData 703559 where
  t0 := Elkies28.K28Z009.datum207.translatedRoot
  t1 := Elkies28.K28Z009.datum208.translatedRoot
  t2 := Elkies28.K28Z009.datum209.translatedRoot
  exponent := Elkies28.K28Z009.datum207.exponent
  root0 := Elkies28.K28Z009.datum207.root
  root1 := Elkies28.K28Z009.datum208.root
  root2 := Elkies28.K28Z009.datum209.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143073)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56624, by decide⟩ ⟨56625, by decide⟩ ⟨56626, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143073) = [(56624, 2), (56625, 2), (56626, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum207 ∈ Elkies28.K28C283.rawData := by simp [Elkies28.K28C283.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum208 ∈ Elkies28.K28C283.rawData := by simp [Elkies28.K28C283.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum209 ∈ Elkies28.K28C283.rawData := by simp [Elkies28.K28C283.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum207 (mem283 Elkies28.K28Z009.datum207 hm0) ⟨56624, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum208 (mem283 Elkies28.K28Z009.datum208 hm1) ⟨56625, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum209 (mem283 Elkies28.K28Z009.datum209 hm2) ⟨56626, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143073

namespace Row143074
local instance : Fact (Nat.Prime 703789) := ⟨Elkies28.K28Z009.datum219.prime⟩
noncomputable def split : SplitData 703789 where
  t0 := Elkies28.K28Z009.datum219.translatedRoot
  t1 := Elkies28.K28Z009.datum220.translatedRoot
  t2 := Elkies28.K28Z009.datum221.translatedRoot
  exponent := Elkies28.K28Z009.datum219.exponent
  root0 := Elkies28.K28Z009.datum219.root
  root1 := Elkies28.K28Z009.datum220.root
  root2 := Elkies28.K28Z009.datum221.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143074)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56636, by decide⟩ ⟨56637, by decide⟩ ⟨56638, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143074) = [(56636, 2), (56637, 2), (56638, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum219 ∈ Elkies28.K28C283.rawData := by simp [Elkies28.K28C283.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum220 ∈ Elkies28.K28C283.rawData := by simp [Elkies28.K28C283.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum221 ∈ Elkies28.K28C283.rawData := by simp [Elkies28.K28C283.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum219 (mem283 Elkies28.K28Z009.datum219 hm0) ⟨56636, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum220 (mem283 Elkies28.K28Z009.datum220 hm1) ⟨56637, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum221 (mem283 Elkies28.K28Z009.datum221 hm2) ⟨56638, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143074

namespace Row143075
local instance : Fact (Nat.Prime 703903) := ⟨Elkies28.K28Z009.datum227.prime⟩
noncomputable def split : SplitData 703903 where
  t0 := Elkies28.K28Z009.datum227.translatedRoot
  t1 := Elkies28.K28Z009.datum228.translatedRoot
  t2 := Elkies28.K28Z009.datum229.translatedRoot
  exponent := Elkies28.K28Z009.datum227.exponent
  root0 := Elkies28.K28Z009.datum227.root
  root1 := Elkies28.K28Z009.datum228.root
  root2 := Elkies28.K28Z009.datum229.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143075)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56644, by decide⟩ ⟨56645, by decide⟩ ⟨56646, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143075) = [(56644, 2), (56645, 2), (56646, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum227 ∈ Elkies28.K28C283.rawData := by simp [Elkies28.K28C283.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum228 ∈ Elkies28.K28C283.rawData := by simp [Elkies28.K28C283.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum229 ∈ Elkies28.K28C283.rawData := by simp [Elkies28.K28C283.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum227 (mem283 Elkies28.K28Z009.datum227 hm0) ⟨56644, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum228 (mem283 Elkies28.K28Z009.datum228 hm1) ⟨56645, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum229 (mem283 Elkies28.K28Z009.datum229 hm2) ⟨56646, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143075

namespace Row143076
local instance : Fact (Nat.Prime 704017) := ⟨Elkies28.K28Z009.datum235.prime⟩
noncomputable def split : SplitData 704017 where
  t0 := Elkies28.K28Z009.datum235.translatedRoot
  t1 := Elkies28.K28Z009.datum236.translatedRoot
  t2 := Elkies28.K28Z009.datum237.translatedRoot
  exponent := Elkies28.K28Z009.datum235.exponent
  root0 := Elkies28.K28Z009.datum235.root
  root1 := Elkies28.K28Z009.datum236.root
  root2 := Elkies28.K28Z009.datum237.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143076)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56652, by decide⟩ ⟨56653, by decide⟩ ⟨56654, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143076) = [(56652, 2), (56653, 2), (56654, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum235 ∈ Elkies28.K28C283.rawData := by simp [Elkies28.K28C283.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum236 ∈ Elkies28.K28C283.rawData := by simp [Elkies28.K28C283.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum237 ∈ Elkies28.K28C283.rawData := by simp [Elkies28.K28C283.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum235 (mem283 Elkies28.K28Z009.datum235 hm0) ⟨56652, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum236 (mem283 Elkies28.K28Z009.datum236 hm1) ⟨56653, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum237 (mem283 Elkies28.K28Z009.datum237 hm2) ⟨56654, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143076

namespace Row143077
local instance : Fact (Nat.Prime 704111) := ⟨Elkies28.K28Z009.datum243.prime⟩
noncomputable def split : SplitData 704111 where
  t0 := Elkies28.K28Z009.datum243.translatedRoot
  t1 := Elkies28.K28Z009.datum244.translatedRoot
  t2 := Elkies28.K28Z009.datum245.translatedRoot
  exponent := Elkies28.K28Z009.datum243.exponent
  root0 := Elkies28.K28Z009.datum243.root
  root1 := Elkies28.K28Z009.datum244.root
  root2 := Elkies28.K28Z009.datum245.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143077)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56660, by decide⟩ ⟨56661, by decide⟩ ⟨56662, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143077) = [(56660, 2), (56661, 2), (56662, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum243 ∈ Elkies28.K28C283.rawData := by simp [Elkies28.K28C283.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum244 ∈ Elkies28.K28C283.rawData := by simp [Elkies28.K28C283.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum245 ∈ Elkies28.K28C283.rawData := by simp [Elkies28.K28C283.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum243 (mem283 Elkies28.K28Z009.datum243 hm0) ⟨56660, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum244 (mem283 Elkies28.K28Z009.datum244 hm1) ⟨56661, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum245 (mem283 Elkies28.K28Z009.datum245 hm2) ⟨56662, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143077

namespace Row143078
local instance : Fact (Nat.Prime 704153) := ⟨Elkies28.K28Z009.datum249.prime⟩
noncomputable def split : SplitData 704153 where
  t0 := Elkies28.K28Z009.datum249.translatedRoot
  t1 := Elkies28.K28Z009.datum250.translatedRoot
  t2 := Elkies28.K28Z009.datum251.translatedRoot
  exponent := Elkies28.K28Z009.datum249.exponent
  root0 := Elkies28.K28Z009.datum249.root
  root1 := Elkies28.K28Z009.datum250.root
  root2 := Elkies28.K28Z009.datum251.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143078)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56666, by decide⟩ ⟨56667, by decide⟩ ⟨56668, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143078) = [(56666, 2), (56667, 2), (56668, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum249 ∈ Elkies28.K28C283.rawData := by simp [Elkies28.K28C283.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum250 ∈ Elkies28.K28C283.rawData := by simp [Elkies28.K28C283.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum251 ∈ Elkies28.K28C283.rawData := by simp [Elkies28.K28C283.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum249 (mem283 Elkies28.K28Z009.datum249 hm0) ⟨56666, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum250 (mem283 Elkies28.K28Z009.datum250 hm1) ⟨56667, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum251 (mem283 Elkies28.K28Z009.datum251 hm2) ⟨56668, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143078

namespace Row143079
local instance : Fact (Nat.Prime 704281) := ⟨Elkies28.K28Z009.datum260.prime⟩
noncomputable def split : SplitData 704281 where
  t0 := Elkies28.K28Z009.datum260.translatedRoot
  t1 := Elkies28.K28Z009.datum261.translatedRoot
  t2 := Elkies28.K28Z009.datum262.translatedRoot
  exponent := Elkies28.K28Z009.datum260.exponent
  root0 := Elkies28.K28Z009.datum260.root
  root1 := Elkies28.K28Z009.datum261.root
  root2 := Elkies28.K28Z009.datum262.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143079)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56677, by decide⟩ ⟨56678, by decide⟩ ⟨56679, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143079) = [(56677, 2), (56678, 2), (56679, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum260 ∈ Elkies28.K28C283.rawData := by simp [Elkies28.K28C283.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum261 ∈ Elkies28.K28C283.rawData := by simp [Elkies28.K28C283.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum262 ∈ Elkies28.K28C283.rawData := by simp [Elkies28.K28C283.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum260 (mem283 Elkies28.K28Z009.datum260 hm0) ⟨56677, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum261 (mem283 Elkies28.K28Z009.datum261 hm1) ⟨56678, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum262 (mem283 Elkies28.K28Z009.datum262 hm2) ⟨56679, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143079

namespace Row143080
local instance : Fact (Nat.Prime 704299) := ⟨Elkies28.K28Z009.datum263.prime⟩
noncomputable def split : SplitData 704299 where
  t0 := Elkies28.K28Z009.datum263.translatedRoot
  t1 := Elkies28.K28Z009.datum264.translatedRoot
  t2 := Elkies28.K28Z009.datum265.translatedRoot
  exponent := Elkies28.K28Z009.datum263.exponent
  root0 := Elkies28.K28Z009.datum263.root
  root1 := Elkies28.K28Z009.datum264.root
  root2 := Elkies28.K28Z009.datum265.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143080)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56680, by decide⟩ ⟨56681, by decide⟩ ⟨56682, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143080) = [(56680, 2), (56681, 2), (56682, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum263 ∈ Elkies28.K28C283.rawData := by simp [Elkies28.K28C283.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum264 ∈ Elkies28.K28C283.rawData := by simp [Elkies28.K28C283.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum265 ∈ Elkies28.K28C283.rawData := by simp [Elkies28.K28C283.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum263 (mem283 Elkies28.K28Z009.datum263 hm0) ⟨56680, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum264 (mem283 Elkies28.K28Z009.datum264 hm1) ⟨56681, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum265 (mem283 Elkies28.K28Z009.datum265 hm2) ⟨56682, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143080

namespace Row143081
local instance : Fact (Nat.Prime 704447) := ⟨Elkies28.K28Z009.datum273.prime⟩
noncomputable def split : SplitData 704447 where
  t0 := Elkies28.K28Z009.datum273.translatedRoot
  t1 := Elkies28.K28Z009.datum274.translatedRoot
  t2 := Elkies28.K28Z009.datum275.translatedRoot
  exponent := Elkies28.K28Z009.datum273.exponent
  root0 := Elkies28.K28Z009.datum273.root
  root1 := Elkies28.K28Z009.datum274.root
  root2 := Elkies28.K28Z009.datum275.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143081)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56690, by decide⟩ ⟨56691, by decide⟩ ⟨56692, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143081) = [(56690, 2), (56691, 2), (56692, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum273 ∈ Elkies28.K28C283.rawData := by simp [Elkies28.K28C283.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum274 ∈ Elkies28.K28C283.rawData := by simp [Elkies28.K28C283.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum275 ∈ Elkies28.K28C283.rawData := by simp [Elkies28.K28C283.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum273 (mem283 Elkies28.K28Z009.datum273 hm0) ⟨56690, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum274 (mem283 Elkies28.K28Z009.datum274 hm1) ⟨56691, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum275 (mem283 Elkies28.K28Z009.datum275 hm2) ⟨56692, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143081

namespace Row143082
local instance : Fact (Nat.Prime 704617) := ⟨Elkies28.K28Z009.datum282.prime⟩
noncomputable def split : SplitData 704617 where
  t0 := Elkies28.K28Z009.datum282.translatedRoot
  t1 := Elkies28.K28Z009.datum283.translatedRoot
  t2 := Elkies28.K28Z009.datum284.translatedRoot
  exponent := Elkies28.K28Z009.datum282.exponent
  root0 := Elkies28.K28Z009.datum282.root
  root1 := Elkies28.K28Z009.datum283.root
  root2 := Elkies28.K28Z009.datum284.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143082)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56699, by decide⟩ ⟨56700, by decide⟩ ⟨56701, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143082) = [(56699, 2), (56700, 2), (56701, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum282 ∈ Elkies28.K28C283.rawData := by simp [Elkies28.K28C283.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum283 ∈ Elkies28.K28C283.rawData := by simp [Elkies28.K28C283.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum284 ∈ Elkies28.K28C283.rawData := by simp [Elkies28.K28C283.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum282 (mem283 Elkies28.K28Z009.datum282 hm0) ⟨56699, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum283 (mem283 Elkies28.K28Z009.datum283 hm1) ⟨56700, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum284 (mem283 Elkies28.K28Z009.datum284 hm2) ⟨56701, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143082

namespace Row143083
local instance : Fact (Nat.Prime 704771) := ⟨Elkies28.K28Z009.datum291.prime⟩
noncomputable def split : SplitData 704771 where
  t0 := Elkies28.K28Z009.datum291.translatedRoot
  t1 := Elkies28.K28Z009.datum292.translatedRoot
  t2 := Elkies28.K28Z009.datum293.translatedRoot
  exponent := Elkies28.K28Z009.datum291.exponent
  root0 := Elkies28.K28Z009.datum291.root
  root1 := Elkies28.K28Z009.datum292.root
  root2 := Elkies28.K28Z009.datum293.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143083)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56708, by decide⟩ ⟨56709, by decide⟩ ⟨56710, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143083) = [(56708, 2), (56709, 2), (56710, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum291 ∈ Elkies28.K28C283.rawData := by simp [Elkies28.K28C283.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum292 ∈ Elkies28.K28C283.rawData := by simp [Elkies28.K28C283.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum293 ∈ Elkies28.K28C283.rawData := by simp [Elkies28.K28C283.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum291 (mem283 Elkies28.K28Z009.datum291 hm0) ⟨56708, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum292 (mem283 Elkies28.K28Z009.datum292 hm1) ⟨56709, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum293 (mem283 Elkies28.K28Z009.datum293 hm2) ⟨56710, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143083

namespace Row143084
local instance : Fact (Nat.Prime 704819) := ⟨Elkies28.K28Z009.datum298.prime⟩
noncomputable def split : SplitData 704819 where
  t0 := Elkies28.K28Z009.datum298.translatedRoot
  t1 := Elkies28.K28Z009.datum299.translatedRoot
  t2 := Elkies28.K28Z009.datum300.translatedRoot
  exponent := Elkies28.K28Z009.datum298.exponent
  root0 := Elkies28.K28Z009.datum298.root
  root1 := Elkies28.K28Z009.datum299.root
  root2 := Elkies28.K28Z009.datum300.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143084)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56715, by decide⟩ ⟨56716, by decide⟩ ⟨56717, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143084) = [(56715, 2), (56716, 2), (56717, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum298 ∈ Elkies28.K28C283.rawData := by simp [Elkies28.K28C283.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum299 ∈ Elkies28.K28C283.rawData := by simp [Elkies28.K28C283.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum300 ∈ Elkies28.K28C283.rawData := by simp [Elkies28.K28C283.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum298 (mem283 Elkies28.K28Z009.datum298 hm0) ⟨56715, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum299 (mem283 Elkies28.K28Z009.datum299 hm1) ⟨56716, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum300 (mem283 Elkies28.K28Z009.datum300 hm2) ⟨56717, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143084

namespace Row143085
local instance : Fact (Nat.Prime 704929) := ⟨Elkies28.K28Z009.datum306.prime⟩
noncomputable def split : SplitData 704929 where
  t0 := Elkies28.K28Z009.datum306.translatedRoot
  t1 := Elkies28.K28Z009.datum307.translatedRoot
  t2 := Elkies28.K28Z009.datum308.translatedRoot
  exponent := Elkies28.K28Z009.datum306.exponent
  root0 := Elkies28.K28Z009.datum306.root
  root1 := Elkies28.K28Z009.datum307.root
  root2 := Elkies28.K28Z009.datum308.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143085)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56723, by decide⟩ ⟨56724, by decide⟩ ⟨56725, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143085) = [(56723, 2), (56724, 2), (56725, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum306 ∈ Elkies28.K28C283.rawData := by simp [Elkies28.K28C283.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum307 ∈ Elkies28.K28C283.rawData := by simp [Elkies28.K28C283.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum308 ∈ Elkies28.K28C283.rawData := by simp [Elkies28.K28C283.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum306 (mem283 Elkies28.K28Z009.datum306 hm0) ⟨56723, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum307 (mem283 Elkies28.K28Z009.datum307 hm1) ⟨56724, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum308 (mem283 Elkies28.K28Z009.datum308 hm2) ⟨56725, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143085

namespace Row143086
local instance : Fact (Nat.Prime 705031) := ⟨Elkies28.K28Z009.datum315.prime⟩
noncomputable def split : SplitData 705031 where
  t0 := Elkies28.K28Z009.datum315.translatedRoot
  t1 := Elkies28.K28Z009.datum316.translatedRoot
  t2 := Elkies28.K28Z009.datum317.translatedRoot
  exponent := Elkies28.K28Z009.datum315.exponent
  root0 := Elkies28.K28Z009.datum315.root
  root1 := Elkies28.K28Z009.datum316.root
  root2 := Elkies28.K28Z009.datum317.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143086)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56732, by decide⟩ ⟨56733, by decide⟩ ⟨56734, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143086) = [(56732, 2), (56733, 2), (56734, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum315 ∈ Elkies28.K28C283.rawData := by simp [Elkies28.K28C283.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum316 ∈ Elkies28.K28C283.rawData := by simp [Elkies28.K28C283.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum317 ∈ Elkies28.K28C283.rawData := by simp [Elkies28.K28C283.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum315 (mem283 Elkies28.K28Z009.datum315 hm0) ⟨56732, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum316 (mem283 Elkies28.K28Z009.datum316 hm1) ⟨56733, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum317 (mem283 Elkies28.K28Z009.datum317 hm2) ⟨56734, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143086

namespace Row143087
local instance : Fact (Nat.Prime 705119) := ⟨Elkies28.K28Z009.datum324.prime⟩
noncomputable def split : SplitData 705119 where
  t0 := Elkies28.K28Z009.datum324.translatedRoot
  t1 := Elkies28.K28Z009.datum325.translatedRoot
  t2 := Elkies28.K28Z009.datum326.translatedRoot
  exponent := Elkies28.K28Z009.datum324.exponent
  root0 := Elkies28.K28Z009.datum324.root
  root1 := Elkies28.K28Z009.datum325.root
  root2 := Elkies28.K28Z009.datum326.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143087)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56741, by decide⟩ ⟨56742, by decide⟩ ⟨56743, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143087) = [(56741, 2), (56742, 2), (56743, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum324 ∈ Elkies28.K28C283.rawData := by simp [Elkies28.K28C283.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum325 ∈ Elkies28.K28C283.rawData := by simp [Elkies28.K28C283.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum326 ∈ Elkies28.K28C283.rawData := by simp [Elkies28.K28C283.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum324 (mem283 Elkies28.K28Z009.datum324 hm0) ⟨56741, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum325 (mem283 Elkies28.K28Z009.datum325 hm1) ⟨56742, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum326 (mem283 Elkies28.K28Z009.datum326 hm2) ⟨56743, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143087

namespace Row143088
local instance : Fact (Nat.Prime 705421) := ⟨Elkies28.K28Z009.datum337.prime⟩
noncomputable def split : SplitData 705421 where
  t0 := Elkies28.K28Z009.datum337.translatedRoot
  t1 := Elkies28.K28Z009.datum338.translatedRoot
  t2 := Elkies28.K28Z009.datum339.translatedRoot
  exponent := Elkies28.K28Z009.datum337.exponent
  root0 := Elkies28.K28Z009.datum337.root
  root1 := Elkies28.K28Z009.datum338.root
  root2 := Elkies28.K28Z009.datum339.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143088)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56754, by decide⟩ ⟨56755, by decide⟩ ⟨56756, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143088) = [(56754, 2), (56755, 2), (56756, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum337 ∈ Elkies28.K28C283.rawData := by simp [Elkies28.K28C283.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum338 ∈ Elkies28.K28C283.rawData := by simp [Elkies28.K28C283.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum339 ∈ Elkies28.K28C283.rawData := by simp [Elkies28.K28C283.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum337 (mem283 Elkies28.K28Z009.datum337 hm0) ⟨56754, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum338 (mem283 Elkies28.K28Z009.datum338 hm1) ⟨56755, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum339 (mem283 Elkies28.K28Z009.datum339 hm2) ⟨56756, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143088

namespace Row143089
local instance : Fact (Nat.Prime 705533) := ⟨Elkies28.K28Z009.datum346.prime⟩
noncomputable def split : SplitData 705533 where
  t0 := Elkies28.K28Z009.datum346.translatedRoot
  t1 := Elkies28.K28Z009.datum347.translatedRoot
  t2 := Elkies28.K28Z009.datum348.translatedRoot
  exponent := Elkies28.K28Z009.datum346.exponent
  root0 := Elkies28.K28Z009.datum346.root
  root1 := Elkies28.K28Z009.datum347.root
  root2 := Elkies28.K28Z009.datum348.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143089)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56763, by decide⟩ ⟨56764, by decide⟩ ⟨56765, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143089) = [(56763, 2), (56764, 2), (56765, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum346 ∈ Elkies28.K28C283.rawData := by simp [Elkies28.K28C283.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum347 ∈ Elkies28.K28C283.rawData := by simp [Elkies28.K28C283.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum348 ∈ Elkies28.K28C283.rawData := by simp [Elkies28.K28C283.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum346 (mem283 Elkies28.K28Z009.datum346 hm0) ⟨56763, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum347 (mem283 Elkies28.K28Z009.datum347 hm1) ⟨56764, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum348 (mem283 Elkies28.K28Z009.datum348 hm2) ⟨56765, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143089

namespace Row143090
local instance : Fact (Nat.Prime 705559) := ⟨Elkies28.K28Z009.datum349.prime⟩
noncomputable def split : SplitData 705559 where
  t0 := Elkies28.K28Z009.datum349.translatedRoot
  t1 := Elkies28.K28Z009.datum350.translatedRoot
  t2 := Elkies28.K28Z009.datum351.translatedRoot
  exponent := Elkies28.K28Z009.datum349.exponent
  root0 := Elkies28.K28Z009.datum349.root
  root1 := Elkies28.K28Z009.datum350.root
  root2 := Elkies28.K28Z009.datum351.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143090)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56766, by decide⟩ ⟨56767, by decide⟩ ⟨56768, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143090) = [(56766, 2), (56767, 2), (56768, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum349 ∈ Elkies28.K28C283.rawData := by simp [Elkies28.K28C283.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum350 ∈ Elkies28.K28C283.rawData := by simp [Elkies28.K28C283.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum351 ∈ Elkies28.K28C283.rawData := by simp [Elkies28.K28C283.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum349 (mem283 Elkies28.K28Z009.datum349 hm0) ⟨56766, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum350 (mem283 Elkies28.K28Z009.datum350 hm1) ⟨56767, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum351 (mem283 Elkies28.K28Z009.datum351 hm2) ⟨56768, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143090

namespace Row143091
local instance : Fact (Nat.Prime 705643) := ⟨Elkies28.K28Z009.datum353.prime⟩
noncomputable def split : SplitData 705643 where
  t0 := Elkies28.K28Z009.datum353.translatedRoot
  t1 := Elkies28.K28Z009.datum354.translatedRoot
  t2 := Elkies28.K28Z009.datum355.translatedRoot
  exponent := Elkies28.K28Z009.datum353.exponent
  root0 := Elkies28.K28Z009.datum353.root
  root1 := Elkies28.K28Z009.datum354.root
  root2 := Elkies28.K28Z009.datum355.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143091)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56770, by decide⟩ ⟨56771, by decide⟩ ⟨56772, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143091) = [(56770, 2), (56771, 2), (56772, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum353 ∈ Elkies28.K28C283.rawData := by simp [Elkies28.K28C283.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum354 ∈ Elkies28.K28C283.rawData := by simp [Elkies28.K28C283.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum355 ∈ Elkies28.K28C283.rawData := by simp [Elkies28.K28C283.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum353 (mem283 Elkies28.K28Z009.datum353 hm0) ⟨56770, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum354 (mem283 Elkies28.K28Z009.datum354 hm1) ⟨56771, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum355 (mem283 Elkies28.K28Z009.datum355 hm2) ⟨56772, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143091

namespace Row143092
local instance : Fact (Nat.Prime 705827) := ⟨Elkies28.K28Z009.datum362.prime⟩
noncomputable def split : SplitData 705827 where
  t0 := Elkies28.K28Z009.datum362.translatedRoot
  t1 := Elkies28.K28Z009.datum363.translatedRoot
  t2 := Elkies28.K28Z009.datum364.translatedRoot
  exponent := Elkies28.K28Z009.datum362.exponent
  root0 := Elkies28.K28Z009.datum362.root
  root1 := Elkies28.K28Z009.datum363.root
  root2 := Elkies28.K28Z009.datum364.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143092)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56779, by decide⟩ ⟨56780, by decide⟩ ⟨56781, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143092) = [(56779, 2), (56780, 2), (56781, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum362 ∈ Elkies28.K28C283.rawData := by simp [Elkies28.K28C283.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum363 ∈ Elkies28.K28C283.rawData := by simp [Elkies28.K28C283.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum364 ∈ Elkies28.K28C283.rawData := by simp [Elkies28.K28C283.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum362 (mem283 Elkies28.K28Z009.datum362 hm0) ⟨56779, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum363 (mem283 Elkies28.K28Z009.datum363 hm1) ⟨56780, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum364 (mem283 Elkies28.K28Z009.datum364 hm2) ⟨56781, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143092

namespace Row143093
local instance : Fact (Nat.Prime 705973) := ⟨Elkies28.K28Z009.datum369.prime⟩
noncomputable def split : SplitData 705973 where
  t0 := Elkies28.K28Z009.datum369.translatedRoot
  t1 := Elkies28.K28Z009.datum370.translatedRoot
  t2 := Elkies28.K28Z009.datum371.translatedRoot
  exponent := Elkies28.K28Z009.datum369.exponent
  root0 := Elkies28.K28Z009.datum369.root
  root1 := Elkies28.K28Z009.datum370.root
  root2 := Elkies28.K28Z009.datum371.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143093)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56786, by decide⟩ ⟨56787, by decide⟩ ⟨56788, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143093) = [(56786, 2), (56787, 2), (56788, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum369 ∈ Elkies28.K28C283.rawData := by simp [Elkies28.K28C283.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum370 ∈ Elkies28.K28C283.rawData := by simp [Elkies28.K28C283.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum371 ∈ Elkies28.K28C283.rawData := by simp [Elkies28.K28C283.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum369 (mem283 Elkies28.K28Z009.datum369 hm0) ⟨56786, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum370 (mem283 Elkies28.K28Z009.datum370 hm1) ⟨56787, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum371 (mem283 Elkies28.K28Z009.datum371 hm2) ⟨56788, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143093

namespace Row143094
local instance : Fact (Nat.Prime 706151) := ⟨Elkies28.K28Z009.datum381.prime⟩
noncomputable def split : SplitData 706151 where
  t0 := Elkies28.K28Z009.datum381.translatedRoot
  t1 := Elkies28.K28Z009.datum382.translatedRoot
  t2 := Elkies28.K28Z009.datum383.translatedRoot
  exponent := Elkies28.K28Z009.datum381.exponent
  root0 := Elkies28.K28Z009.datum381.root
  root1 := Elkies28.K28Z009.datum382.root
  root2 := Elkies28.K28Z009.datum383.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143094)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56798, by decide⟩ ⟨56799, by decide⟩ ⟨56800, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143094) = [(56798, 2), (56799, 2), (56800, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum381 ∈ Elkies28.K28C283.rawData := by simp [Elkies28.K28C283.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum382 ∈ Elkies28.K28C283.rawData := by simp [Elkies28.K28C283.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum383 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum381 (mem283 Elkies28.K28Z009.datum381 hm0) ⟨56798, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum382 (mem283 Elkies28.K28Z009.datum382 hm1) ⟨56799, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum383 (mem284 Elkies28.K28Z009.datum383 hm2) ⟨56800, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143094

namespace Row143095
local instance : Fact (Nat.Prime 706213) := ⟨Elkies28.K28Z009.datum387.prime⟩
noncomputable def split : SplitData 706213 where
  t0 := Elkies28.K28Z009.datum387.translatedRoot
  t1 := Elkies28.K28Z009.datum388.translatedRoot
  t2 := Elkies28.K28Z009.datum389.translatedRoot
  exponent := Elkies28.K28Z009.datum387.exponent
  root0 := Elkies28.K28Z009.datum387.root
  root1 := Elkies28.K28Z009.datum388.root
  root2 := Elkies28.K28Z009.datum389.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143095)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56804, by decide⟩ ⟨56805, by decide⟩ ⟨56806, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143095) = [(56804, 2), (56805, 2), (56806, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum387 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum388 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum389 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum387 (mem284 Elkies28.K28Z009.datum387 hm0) ⟨56804, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum388 (mem284 Elkies28.K28Z009.datum388 hm1) ⟨56805, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum389 (mem284 Elkies28.K28Z009.datum389 hm2) ⟨56806, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143095

namespace Row143096
local instance : Fact (Nat.Prime 706337) := ⟨Elkies28.K28Z009.datum395.prime⟩
noncomputable def split : SplitData 706337 where
  t0 := Elkies28.K28Z009.datum395.translatedRoot
  t1 := Elkies28.K28Z009.datum396.translatedRoot
  t2 := Elkies28.K28Z009.datum397.translatedRoot
  exponent := Elkies28.K28Z009.datum395.exponent
  root0 := Elkies28.K28Z009.datum395.root
  root1 := Elkies28.K28Z009.datum396.root
  root2 := Elkies28.K28Z009.datum397.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143096)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56812, by decide⟩ ⟨56813, by decide⟩ ⟨56814, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143096) = [(56812, 2), (56813, 2), (56814, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum395 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum396 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum397 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum395 (mem284 Elkies28.K28Z009.datum395 hm0) ⟨56812, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum396 (mem284 Elkies28.K28Z009.datum396 hm1) ⟨56813, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum397 (mem284 Elkies28.K28Z009.datum397 hm2) ⟨56814, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143096

namespace Row143097
local instance : Fact (Nat.Prime 706403) := ⟨Elkies28.K28Z009.datum401.prime⟩
noncomputable def split : SplitData 706403 where
  t0 := Elkies28.K28Z009.datum401.translatedRoot
  t1 := Elkies28.K28Z009.datum402.translatedRoot
  t2 := Elkies28.K28Z009.datum403.translatedRoot
  exponent := Elkies28.K28Z009.datum401.exponent
  root0 := Elkies28.K28Z009.datum401.root
  root1 := Elkies28.K28Z009.datum402.root
  root2 := Elkies28.K28Z009.datum403.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143097)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56818, by decide⟩ ⟨56819, by decide⟩ ⟨56820, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143097) = [(56818, 2), (56819, 2), (56820, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum401 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum402 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum403 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum401 (mem284 Elkies28.K28Z009.datum401 hm0) ⟨56818, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum402 (mem284 Elkies28.K28Z009.datum402 hm1) ⟨56819, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum403 (mem284 Elkies28.K28Z009.datum403 hm2) ⟨56820, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143097

namespace Row143098
local instance : Fact (Nat.Prime 706463) := ⟨Elkies28.K28Z009.datum406.prime⟩
noncomputable def split : SplitData 706463 where
  t0 := Elkies28.K28Z009.datum406.translatedRoot
  t1 := Elkies28.K28Z009.datum407.translatedRoot
  t2 := Elkies28.K28Z009.datum408.translatedRoot
  exponent := Elkies28.K28Z009.datum406.exponent
  root0 := Elkies28.K28Z009.datum406.root
  root1 := Elkies28.K28Z009.datum407.root
  root2 := Elkies28.K28Z009.datum408.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143098)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56823, by decide⟩ ⟨56824, by decide⟩ ⟨56825, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143098) = [(56823, 2), (56824, 2), (56825, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum406 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum407 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum408 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum406 (mem284 Elkies28.K28Z009.datum406 hm0) ⟨56823, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum407 (mem284 Elkies28.K28Z009.datum407 hm1) ⟨56824, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum408 (mem284 Elkies28.K28Z009.datum408 hm2) ⟨56825, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143098

namespace Row143099
local instance : Fact (Nat.Prime 706481) := ⟨Elkies28.K28Z009.datum409.prime⟩
noncomputable def split : SplitData 706481 where
  t0 := Elkies28.K28Z009.datum409.translatedRoot
  t1 := Elkies28.K28Z009.datum410.translatedRoot
  t2 := Elkies28.K28Z009.datum411.translatedRoot
  exponent := Elkies28.K28Z009.datum409.exponent
  root0 := Elkies28.K28Z009.datum409.root
  root1 := Elkies28.K28Z009.datum410.root
  root2 := Elkies28.K28Z009.datum411.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143099)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56826, by decide⟩ ⟨56827, by decide⟩ ⟨56828, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143099) = [(56826, 2), (56827, 2), (56828, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum409 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum410 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum411 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum409 (mem284 Elkies28.K28Z009.datum409 hm0) ⟨56826, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum410 (mem284 Elkies28.K28Z009.datum410 hm1) ⟨56827, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum411 (mem284 Elkies28.K28Z009.datum411 hm2) ⟨56828, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143099

namespace Row143100
local instance : Fact (Nat.Prime 706547) := ⟨Elkies28.K28Z009.datum415.prime⟩
noncomputable def split : SplitData 706547 where
  t0 := Elkies28.K28Z009.datum415.translatedRoot
  t1 := Elkies28.K28Z009.datum416.translatedRoot
  t2 := Elkies28.K28Z009.datum417.translatedRoot
  exponent := Elkies28.K28Z009.datum415.exponent
  root0 := Elkies28.K28Z009.datum415.root
  root1 := Elkies28.K28Z009.datum416.root
  root2 := Elkies28.K28Z009.datum417.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143100)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56832, by decide⟩ ⟨56833, by decide⟩ ⟨56834, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143100) = [(56832, 2), (56833, 2), (56834, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum415 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum416 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum417 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum415 (mem284 Elkies28.K28Z009.datum415 hm0) ⟨56832, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum416 (mem284 Elkies28.K28Z009.datum416 hm1) ⟨56833, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum417 (mem284 Elkies28.K28Z009.datum417 hm2) ⟨56834, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143100

namespace Row143101
local instance : Fact (Nat.Prime 706603) := ⟨Elkies28.K28Z009.datum419.prime⟩
noncomputable def split : SplitData 706603 where
  t0 := Elkies28.K28Z009.datum419.translatedRoot
  t1 := Elkies28.K28Z009.datum420.translatedRoot
  t2 := Elkies28.K28Z009.datum421.translatedRoot
  exponent := Elkies28.K28Z009.datum419.exponent
  root0 := Elkies28.K28Z009.datum419.root
  root1 := Elkies28.K28Z009.datum420.root
  root2 := Elkies28.K28Z009.datum421.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143101)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56836, by decide⟩ ⟨56837, by decide⟩ ⟨56838, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143101) = [(56836, 2), (56837, 2), (56838, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum419 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum420 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum421 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum419 (mem284 Elkies28.K28Z009.datum419 hm0) ⟨56836, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum420 (mem284 Elkies28.K28Z009.datum420 hm1) ⟨56837, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum421 (mem284 Elkies28.K28Z009.datum421 hm2) ⟨56838, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143101

namespace Row143102
local instance : Fact (Nat.Prime 706613) := ⟨Elkies28.K28Z009.datum422.prime⟩
noncomputable def split : SplitData 706613 where
  t0 := Elkies28.K28Z009.datum422.translatedRoot
  t1 := Elkies28.K28Z009.datum423.translatedRoot
  t2 := Elkies28.K28Z009.datum424.translatedRoot
  exponent := Elkies28.K28Z009.datum422.exponent
  root0 := Elkies28.K28Z009.datum422.root
  root1 := Elkies28.K28Z009.datum423.root
  root2 := Elkies28.K28Z009.datum424.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143102)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56839, by decide⟩ ⟨56840, by decide⟩ ⟨56841, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143102) = [(56839, 2), (56840, 2), (56841, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum422 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum423 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum424 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum422 (mem284 Elkies28.K28Z009.datum422 hm0) ⟨56839, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum423 (mem284 Elkies28.K28Z009.datum423 hm1) ⟨56840, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum424 (mem284 Elkies28.K28Z009.datum424 hm2) ⟨56841, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143102

namespace Row143103
local instance : Fact (Nat.Prime 706631) := ⟨Elkies28.K28Z009.datum426.prime⟩
noncomputable def split : SplitData 706631 where
  t0 := Elkies28.K28Z009.datum426.translatedRoot
  t1 := Elkies28.K28Z009.datum427.translatedRoot
  t2 := Elkies28.K28Z009.datum428.translatedRoot
  exponent := Elkies28.K28Z009.datum426.exponent
  root0 := Elkies28.K28Z009.datum426.root
  root1 := Elkies28.K28Z009.datum427.root
  root2 := Elkies28.K28Z009.datum428.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143103)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56843, by decide⟩ ⟨56844, by decide⟩ ⟨56845, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143103) = [(56843, 2), (56844, 2), (56845, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum426 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum427 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum428 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum426 (mem284 Elkies28.K28Z009.datum426 hm0) ⟨56843, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum427 (mem284 Elkies28.K28Z009.datum427 hm1) ⟨56844, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum428 (mem284 Elkies28.K28Z009.datum428 hm2) ⟨56845, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143103

namespace Row143104
local instance : Fact (Nat.Prime 706669) := ⟨Elkies28.K28Z009.datum431.prime⟩
noncomputable def split : SplitData 706669 where
  t0 := Elkies28.K28Z009.datum431.translatedRoot
  t1 := Elkies28.K28Z009.datum432.translatedRoot
  t2 := Elkies28.K28Z009.datum433.translatedRoot
  exponent := Elkies28.K28Z009.datum431.exponent
  root0 := Elkies28.K28Z009.datum431.root
  root1 := Elkies28.K28Z009.datum432.root
  root2 := Elkies28.K28Z009.datum433.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143104)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56848, by decide⟩ ⟨56849, by decide⟩ ⟨56850, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143104) = [(56848, 2), (56849, 2), (56850, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum431 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum432 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum433 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum431 (mem284 Elkies28.K28Z009.datum431 hm0) ⟨56848, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum432 (mem284 Elkies28.K28Z009.datum432 hm1) ⟨56849, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum433 (mem284 Elkies28.K28Z009.datum433 hm2) ⟨56850, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143104

namespace Row143105
local instance : Fact (Nat.Prime 706709) := ⟨Elkies28.K28Z009.datum436.prime⟩
noncomputable def split : SplitData 706709 where
  t0 := Elkies28.K28Z009.datum436.translatedRoot
  t1 := Elkies28.K28Z009.datum437.translatedRoot
  t2 := Elkies28.K28Z009.datum438.translatedRoot
  exponent := Elkies28.K28Z009.datum436.exponent
  root0 := Elkies28.K28Z009.datum436.root
  root1 := Elkies28.K28Z009.datum437.root
  root2 := Elkies28.K28Z009.datum438.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143105)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56853, by decide⟩ ⟨56854, by decide⟩ ⟨56855, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143105) = [(56853, 2), (56854, 2), (56855, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum436 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum437 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum438 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum436 (mem284 Elkies28.K28Z009.datum436 hm0) ⟨56853, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum437 (mem284 Elkies28.K28Z009.datum437 hm1) ⟨56854, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum438 (mem284 Elkies28.K28Z009.datum438 hm2) ⟨56855, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143105

namespace Row143106
local instance : Fact (Nat.Prime 706793) := ⟨Elkies28.K28Z009.datum444.prime⟩
noncomputable def split : SplitData 706793 where
  t0 := Elkies28.K28Z009.datum444.translatedRoot
  t1 := Elkies28.K28Z009.datum445.translatedRoot
  t2 := Elkies28.K28Z009.datum446.translatedRoot
  exponent := Elkies28.K28Z009.datum444.exponent
  root0 := Elkies28.K28Z009.datum444.root
  root1 := Elkies28.K28Z009.datum445.root
  root2 := Elkies28.K28Z009.datum446.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143106)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56861, by decide⟩ ⟨56862, by decide⟩ ⟨56863, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143106) = [(56861, 2), (56862, 2), (56863, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum444 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum445 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum446 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum444 (mem284 Elkies28.K28Z009.datum444 hm0) ⟨56861, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum445 (mem284 Elkies28.K28Z009.datum445 hm1) ⟨56862, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum446 (mem284 Elkies28.K28Z009.datum446 hm2) ⟨56863, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143106

namespace Row143107
local instance : Fact (Nat.Prime 706847) := ⟨Elkies28.K28Z009.datum450.prime⟩
noncomputable def split : SplitData 706847 where
  t0 := Elkies28.K28Z009.datum450.translatedRoot
  t1 := Elkies28.K28Z009.datum451.translatedRoot
  t2 := Elkies28.K28Z009.datum452.translatedRoot
  exponent := Elkies28.K28Z009.datum450.exponent
  root0 := Elkies28.K28Z009.datum450.root
  root1 := Elkies28.K28Z009.datum451.root
  root2 := Elkies28.K28Z009.datum452.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143107)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56867, by decide⟩ ⟨56868, by decide⟩ ⟨56869, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143107) = [(56867, 2), (56868, 2), (56869, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum450 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum451 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum452 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum450 (mem284 Elkies28.K28Z009.datum450 hm0) ⟨56867, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum451 (mem284 Elkies28.K28Z009.datum451 hm1) ⟨56868, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum452 (mem284 Elkies28.K28Z009.datum452 hm2) ⟨56869, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143107

namespace Row143108
local instance : Fact (Nat.Prime 707099) := ⟨Elkies28.K28Z009.datum461.prime⟩
noncomputable def split : SplitData 707099 where
  t0 := Elkies28.K28Z009.datum461.translatedRoot
  t1 := Elkies28.K28Z009.datum462.translatedRoot
  t2 := Elkies28.K28Z009.datum463.translatedRoot
  exponent := Elkies28.K28Z009.datum461.exponent
  root0 := Elkies28.K28Z009.datum461.root
  root1 := Elkies28.K28Z009.datum462.root
  root2 := Elkies28.K28Z009.datum463.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143108)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56878, by decide⟩ ⟨56879, by decide⟩ ⟨56880, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143108) = [(56878, 2), (56879, 2), (56880, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum461 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum462 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum463 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum461 (mem284 Elkies28.K28Z009.datum461 hm0) ⟨56878, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum462 (mem284 Elkies28.K28Z009.datum462 hm1) ⟨56879, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum463 (mem284 Elkies28.K28Z009.datum463 hm2) ⟨56880, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143108

namespace Row143109
local instance : Fact (Nat.Prime 707159) := ⟨Elkies28.K28Z009.datum465.prime⟩
noncomputable def split : SplitData 707159 where
  t0 := Elkies28.K28Z009.datum465.translatedRoot
  t1 := Elkies28.K28Z009.datum466.translatedRoot
  t2 := Elkies28.K28Z009.datum467.translatedRoot
  exponent := Elkies28.K28Z009.datum465.exponent
  root0 := Elkies28.K28Z009.datum465.root
  root1 := Elkies28.K28Z009.datum466.root
  root2 := Elkies28.K28Z009.datum467.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143109)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56882, by decide⟩ ⟨56883, by decide⟩ ⟨56884, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143109) = [(56882, 2), (56883, 2), (56884, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum465 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum466 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum467 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum465 (mem284 Elkies28.K28Z009.datum465 hm0) ⟨56882, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum466 (mem284 Elkies28.K28Z009.datum466 hm1) ⟨56883, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum467 (mem284 Elkies28.K28Z009.datum467 hm2) ⟨56884, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143109

namespace Row143110
local instance : Fact (Nat.Prime 707191) := ⟨Elkies28.K28Z009.datum469.prime⟩
noncomputable def split : SplitData 707191 where
  t0 := Elkies28.K28Z009.datum469.translatedRoot
  t1 := Elkies28.K28Z009.datum470.translatedRoot
  t2 := Elkies28.K28Z009.datum471.translatedRoot
  exponent := Elkies28.K28Z009.datum469.exponent
  root0 := Elkies28.K28Z009.datum469.root
  root1 := Elkies28.K28Z009.datum470.root
  root2 := Elkies28.K28Z009.datum471.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143110)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56886, by decide⟩ ⟨56887, by decide⟩ ⟨56888, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143110) = [(56886, 2), (56887, 2), (56888, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum469 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum470 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum471 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum469 (mem284 Elkies28.K28Z009.datum469 hm0) ⟨56886, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum470 (mem284 Elkies28.K28Z009.datum470 hm1) ⟨56887, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum471 (mem284 Elkies28.K28Z009.datum471 hm2) ⟨56888, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143110

namespace Row143111
local instance : Fact (Nat.Prime 707261) := ⟨Elkies28.K28Z009.datum474.prime⟩
noncomputable def split : SplitData 707261 where
  t0 := Elkies28.K28Z009.datum474.translatedRoot
  t1 := Elkies28.K28Z009.datum475.translatedRoot
  t2 := Elkies28.K28Z009.datum476.translatedRoot
  exponent := Elkies28.K28Z009.datum474.exponent
  root0 := Elkies28.K28Z009.datum474.root
  root1 := Elkies28.K28Z009.datum475.root
  root2 := Elkies28.K28Z009.datum476.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143111)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56891, by decide⟩ ⟨56892, by decide⟩ ⟨56893, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143111) = [(56891, 2), (56892, 2), (56893, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum474 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum475 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum476 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum474 (mem284 Elkies28.K28Z009.datum474 hm0) ⟨56891, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum475 (mem284 Elkies28.K28Z009.datum475 hm1) ⟨56892, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum476 (mem284 Elkies28.K28Z009.datum476 hm2) ⟨56893, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143111

namespace Row143112
local instance : Fact (Nat.Prime 707341) := ⟨Elkies28.K28Z009.datum480.prime⟩
noncomputable def split : SplitData 707341 where
  t0 := Elkies28.K28Z009.datum480.translatedRoot
  t1 := Elkies28.K28Z009.datum481.translatedRoot
  t2 := Elkies28.K28Z009.datum482.translatedRoot
  exponent := Elkies28.K28Z009.datum480.exponent
  root0 := Elkies28.K28Z009.datum480.root
  root1 := Elkies28.K28Z009.datum481.root
  root2 := Elkies28.K28Z009.datum482.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143112)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56897, by decide⟩ ⟨56898, by decide⟩ ⟨56899, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143112) = [(56897, 2), (56898, 2), (56899, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum480 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum481 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum482 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum480 (mem284 Elkies28.K28Z009.datum480 hm0) ⟨56897, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum481 (mem284 Elkies28.K28Z009.datum481 hm1) ⟨56898, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum482 (mem284 Elkies28.K28Z009.datum482 hm2) ⟨56899, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143112

namespace Row143113
local instance : Fact (Nat.Prime 707359) := ⟨Elkies28.K28Z009.datum483.prime⟩
noncomputable def split : SplitData 707359 where
  t0 := Elkies28.K28Z009.datum483.translatedRoot
  t1 := Elkies28.K28Z009.datum484.translatedRoot
  t2 := Elkies28.K28Z009.datum485.translatedRoot
  exponent := Elkies28.K28Z009.datum483.exponent
  root0 := Elkies28.K28Z009.datum483.root
  root1 := Elkies28.K28Z009.datum484.root
  root2 := Elkies28.K28Z009.datum485.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143113)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56900, by decide⟩ ⟨56901, by decide⟩ ⟨56902, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143113) = [(56900, 2), (56901, 2), (56902, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum483 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum484 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum485 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum483 (mem284 Elkies28.K28Z009.datum483 hm0) ⟨56900, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum484 (mem284 Elkies28.K28Z009.datum484 hm1) ⟨56901, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum485 (mem284 Elkies28.K28Z009.datum485 hm2) ⟨56902, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143113

namespace Row143114
local instance : Fact (Nat.Prime 707437) := ⟨Elkies28.K28Z009.datum488.prime⟩
noncomputable def split : SplitData 707437 where
  t0 := Elkies28.K28Z009.datum488.translatedRoot
  t1 := Elkies28.K28Z009.datum489.translatedRoot
  t2 := Elkies28.K28Z009.datum490.translatedRoot
  exponent := Elkies28.K28Z009.datum488.exponent
  root0 := Elkies28.K28Z009.datum488.root
  root1 := Elkies28.K28Z009.datum489.root
  root2 := Elkies28.K28Z009.datum490.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143114)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56905, by decide⟩ ⟨56906, by decide⟩ ⟨56907, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143114) = [(56905, 2), (56906, 2), (56907, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum488 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum489 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum490 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum488 (mem284 Elkies28.K28Z009.datum488 hm0) ⟨56905, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum489 (mem284 Elkies28.K28Z009.datum489 hm1) ⟨56906, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum490 (mem284 Elkies28.K28Z009.datum490 hm2) ⟨56907, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143114

namespace Row143115
local instance : Fact (Nat.Prime 707573) := ⟨Elkies28.K28Z009.datum495.prime⟩
noncomputable def split : SplitData 707573 where
  t0 := Elkies28.K28Z009.datum495.translatedRoot
  t1 := Elkies28.K28Z009.datum496.translatedRoot
  t2 := Elkies28.K28Z009.datum497.translatedRoot
  exponent := Elkies28.K28Z009.datum495.exponent
  root0 := Elkies28.K28Z009.datum495.root
  root1 := Elkies28.K28Z009.datum496.root
  root2 := Elkies28.K28Z009.datum497.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143115)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56912, by decide⟩ ⟨56913, by decide⟩ ⟨56914, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143115) = [(56912, 2), (56913, 2), (56914, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum495 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum496 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum497 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum495 (mem284 Elkies28.K28Z009.datum495 hm0) ⟨56912, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum496 (mem284 Elkies28.K28Z009.datum496 hm1) ⟨56913, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum497 (mem284 Elkies28.K28Z009.datum497 hm2) ⟨56914, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143115

namespace Row143116
local instance : Fact (Nat.Prime 707633) := ⟨Elkies28.K28Z009.datum498.prime⟩
noncomputable def split : SplitData 707633 where
  t0 := Elkies28.K28Z009.datum498.translatedRoot
  t1 := Elkies28.K28Z009.datum499.translatedRoot
  t2 := Elkies28.K28Z009.datum500.translatedRoot
  exponent := Elkies28.K28Z009.datum498.exponent
  root0 := Elkies28.K28Z009.datum498.root
  root1 := Elkies28.K28Z009.datum499.root
  root2 := Elkies28.K28Z009.datum500.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143116)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56915, by decide⟩ ⟨56916, by decide⟩ ⟨56917, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143116) = [(56915, 2), (56916, 2), (56917, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum498 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum499 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum500 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum498 (mem284 Elkies28.K28Z009.datum498 hm0) ⟨56915, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum499 (mem284 Elkies28.K28Z009.datum499 hm1) ⟨56916, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum500 (mem284 Elkies28.K28Z009.datum500 hm2) ⟨56917, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143116

namespace Row143117
local instance : Fact (Nat.Prime 707801) := ⟨Elkies28.K28Z009.datum510.prime⟩
noncomputable def split : SplitData 707801 where
  t0 := Elkies28.K28Z009.datum510.translatedRoot
  t1 := Elkies28.K28Z009.datum511.translatedRoot
  t2 := Elkies28.K28Z009.datum512.translatedRoot
  exponent := Elkies28.K28Z009.datum510.exponent
  root0 := Elkies28.K28Z009.datum510.root
  root1 := Elkies28.K28Z009.datum511.root
  root2 := Elkies28.K28Z009.datum512.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143117)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56927, by decide⟩ ⟨56928, by decide⟩ ⟨56929, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143117) = [(56927, 2), (56928, 2), (56929, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum510 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum511 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum512 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum510 (mem284 Elkies28.K28Z009.datum510 hm0) ⟨56927, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum511 (mem284 Elkies28.K28Z009.datum511 hm1) ⟨56928, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum512 (mem284 Elkies28.K28Z009.datum512 hm2) ⟨56929, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143117

namespace Row143118
local instance : Fact (Nat.Prime 707873) := ⟨Elkies28.K28Z009.datum517.prime⟩
noncomputable def split : SplitData 707873 where
  t0 := Elkies28.K28Z009.datum517.translatedRoot
  t1 := Elkies28.K28Z009.datum518.translatedRoot
  t2 := Elkies28.K28Z009.datum519.translatedRoot
  exponent := Elkies28.K28Z009.datum517.exponent
  root0 := Elkies28.K28Z009.datum517.root
  root1 := Elkies28.K28Z009.datum518.root
  root2 := Elkies28.K28Z009.datum519.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143118)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56934, by decide⟩ ⟨56935, by decide⟩ ⟨56936, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143118) = [(56934, 2), (56935, 2), (56936, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum517 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum518 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum519 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum517 (mem284 Elkies28.K28Z009.datum517 hm0) ⟨56934, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum518 (mem284 Elkies28.K28Z009.datum518 hm1) ⟨56935, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum519 (mem284 Elkies28.K28Z009.datum519 hm2) ⟨56936, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143118

namespace Row143119
local instance : Fact (Nat.Prime 707929) := ⟨Elkies28.K28Z009.datum523.prime⟩
noncomputable def split : SplitData 707929 where
  t0 := Elkies28.K28Z009.datum523.translatedRoot
  t1 := Elkies28.K28Z009.datum524.translatedRoot
  t2 := Elkies28.K28Z009.datum525.translatedRoot
  exponent := Elkies28.K28Z009.datum523.exponent
  root0 := Elkies28.K28Z009.datum523.root
  root1 := Elkies28.K28Z009.datum524.root
  root2 := Elkies28.K28Z009.datum525.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143119)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56940, by decide⟩ ⟨56941, by decide⟩ ⟨56942, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143119) = [(56940, 2), (56941, 2), (56942, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum523 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum524 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum525 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum523 (mem284 Elkies28.K28Z009.datum523 hm0) ⟨56940, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum524 (mem284 Elkies28.K28Z009.datum524 hm1) ⟨56941, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum525 (mem284 Elkies28.K28Z009.datum525 hm2) ⟨56942, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143119

namespace Row143120
local instance : Fact (Nat.Prime 707969) := ⟨Elkies28.K28Z009.datum529.prime⟩
noncomputable def split : SplitData 707969 where
  t0 := Elkies28.K28Z009.datum529.translatedRoot
  t1 := Elkies28.K28Z009.datum530.translatedRoot
  t2 := Elkies28.K28Z009.datum531.translatedRoot
  exponent := Elkies28.K28Z009.datum529.exponent
  root0 := Elkies28.K28Z009.datum529.root
  root1 := Elkies28.K28Z009.datum530.root
  root2 := Elkies28.K28Z009.datum531.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143120)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56946, by decide⟩ ⟨56947, by decide⟩ ⟨56948, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143120) = [(56946, 2), (56947, 2), (56948, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum529 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum530 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum531 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum529 (mem284 Elkies28.K28Z009.datum529 hm0) ⟨56946, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum530 (mem284 Elkies28.K28Z009.datum530 hm1) ⟨56947, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum531 (mem284 Elkies28.K28Z009.datum531 hm2) ⟨56948, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143120

namespace Row143121
local instance : Fact (Nat.Prime 708007) := ⟨Elkies28.K28Z009.datum533.prime⟩
noncomputable def split : SplitData 708007 where
  t0 := Elkies28.K28Z009.datum533.translatedRoot
  t1 := Elkies28.K28Z009.datum534.translatedRoot
  t2 := Elkies28.K28Z009.datum535.translatedRoot
  exponent := Elkies28.K28Z009.datum533.exponent
  root0 := Elkies28.K28Z009.datum533.root
  root1 := Elkies28.K28Z009.datum534.root
  root2 := Elkies28.K28Z009.datum535.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143121)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56950, by decide⟩ ⟨56951, by decide⟩ ⟨56952, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143121) = [(56950, 2), (56951, 2), (56952, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum533 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum534 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum535 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum533 (mem284 Elkies28.K28Z009.datum533 hm0) ⟨56950, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum534 (mem284 Elkies28.K28Z009.datum534 hm1) ⟨56951, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum535 (mem284 Elkies28.K28Z009.datum535 hm2) ⟨56952, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143121

namespace Row143122
local instance : Fact (Nat.Prime 708023) := ⟨Elkies28.K28Z009.datum537.prime⟩
noncomputable def split : SplitData 708023 where
  t0 := Elkies28.K28Z009.datum537.translatedRoot
  t1 := Elkies28.K28Z009.datum538.translatedRoot
  t2 := Elkies28.K28Z009.datum539.translatedRoot
  exponent := Elkies28.K28Z009.datum537.exponent
  root0 := Elkies28.K28Z009.datum537.root
  root1 := Elkies28.K28Z009.datum538.root
  root2 := Elkies28.K28Z009.datum539.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143122)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56954, by decide⟩ ⟨56955, by decide⟩ ⟨56956, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143122) = [(56954, 2), (56955, 2), (56956, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum537 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum538 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum539 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum537 (mem284 Elkies28.K28Z009.datum537 hm0) ⟨56954, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum538 (mem284 Elkies28.K28Z009.datum538 hm1) ⟨56955, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum539 (mem284 Elkies28.K28Z009.datum539 hm2) ⟨56956, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143122

namespace Row143123
local instance : Fact (Nat.Prime 708031) := ⟨Elkies28.K28Z009.datum540.prime⟩
noncomputable def split : SplitData 708031 where
  t0 := Elkies28.K28Z009.datum540.translatedRoot
  t1 := Elkies28.K28Z009.datum541.translatedRoot
  t2 := Elkies28.K28Z009.datum542.translatedRoot
  exponent := Elkies28.K28Z009.datum540.exponent
  root0 := Elkies28.K28Z009.datum540.root
  root1 := Elkies28.K28Z009.datum541.root
  root2 := Elkies28.K28Z009.datum542.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143123)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56957, by decide⟩ ⟨56958, by decide⟩ ⟨56959, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143123) = [(56957, 2), (56958, 2), (56959, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum540 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum541 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum542 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum540 (mem284 Elkies28.K28Z009.datum540 hm0) ⟨56957, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum541 (mem284 Elkies28.K28Z009.datum541 hm1) ⟨56958, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum542 (mem284 Elkies28.K28Z009.datum542 hm2) ⟨56959, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143123

namespace Row143124
local instance : Fact (Nat.Prime 708161) := ⟨Elkies28.K28Z009.datum548.prime⟩
noncomputable def split : SplitData 708161 where
  t0 := Elkies28.K28Z009.datum548.translatedRoot
  t1 := Elkies28.K28Z009.datum549.translatedRoot
  t2 := Elkies28.K28Z009.datum550.translatedRoot
  exponent := Elkies28.K28Z009.datum548.exponent
  root0 := Elkies28.K28Z009.datum548.root
  root1 := Elkies28.K28Z009.datum549.root
  root2 := Elkies28.K28Z009.datum550.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143124)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56965, by decide⟩ ⟨56966, by decide⟩ ⟨56967, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143124) = [(56965, 2), (56966, 2), (56967, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum548 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum549 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum550 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum548 (mem284 Elkies28.K28Z009.datum548 hm0) ⟨56965, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum549 (mem284 Elkies28.K28Z009.datum549 hm1) ⟨56966, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum550 (mem284 Elkies28.K28Z009.datum550 hm2) ⟨56967, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143124

namespace Row143125
local instance : Fact (Nat.Prime 708179) := ⟨Elkies28.K28Z009.datum551.prime⟩
noncomputable def split : SplitData 708179 where
  t0 := Elkies28.K28Z009.datum551.translatedRoot
  t1 := Elkies28.K28Z009.datum552.translatedRoot
  t2 := Elkies28.K28Z009.datum553.translatedRoot
  exponent := Elkies28.K28Z009.datum551.exponent
  root0 := Elkies28.K28Z009.datum551.root
  root1 := Elkies28.K28Z009.datum552.root
  root2 := Elkies28.K28Z009.datum553.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143125)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56968, by decide⟩ ⟨56969, by decide⟩ ⟨56970, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143125) = [(56968, 2), (56969, 2), (56970, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum551 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum552 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum553 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum551 (mem284 Elkies28.K28Z009.datum551 hm0) ⟨56968, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum552 (mem284 Elkies28.K28Z009.datum552 hm1) ⟨56969, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum553 (mem284 Elkies28.K28Z009.datum553 hm2) ⟨56970, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143125

namespace Row143126
local instance : Fact (Nat.Prime 708199) := ⟨Elkies28.K28Z009.datum554.prime⟩
noncomputable def split : SplitData 708199 where
  t0 := Elkies28.K28Z009.datum554.translatedRoot
  t1 := Elkies28.K28Z009.datum555.translatedRoot
  t2 := Elkies28.K28Z009.datum556.translatedRoot
  exponent := Elkies28.K28Z009.datum554.exponent
  root0 := Elkies28.K28Z009.datum554.root
  root1 := Elkies28.K28Z009.datum555.root
  root2 := Elkies28.K28Z009.datum556.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143126)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56971, by decide⟩ ⟨56972, by decide⟩ ⟨56973, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143126) = [(56971, 2), (56972, 2), (56973, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum554 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum555 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum556 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum554 (mem284 Elkies28.K28Z009.datum554 hm0) ⟨56971, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum555 (mem284 Elkies28.K28Z009.datum555 hm1) ⟨56972, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum556 (mem284 Elkies28.K28Z009.datum556 hm2) ⟨56973, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143126

namespace Row143127
local instance : Fact (Nat.Prime 708371) := ⟨Elkies28.K28Z009.datum568.prime⟩
noncomputable def split : SplitData 708371 where
  t0 := Elkies28.K28Z009.datum568.translatedRoot
  t1 := Elkies28.K28Z009.datum569.translatedRoot
  t2 := Elkies28.K28Z009.datum570.translatedRoot
  exponent := Elkies28.K28Z009.datum568.exponent
  root0 := Elkies28.K28Z009.datum568.root
  root1 := Elkies28.K28Z009.datum569.root
  root2 := Elkies28.K28Z009.datum570.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143127)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56985, by decide⟩ ⟨56986, by decide⟩ ⟨56987, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143127) = [(56985, 2), (56986, 2), (56987, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum568 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum569 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum570 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum568 (mem284 Elkies28.K28Z009.datum568 hm0) ⟨56985, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum569 (mem284 Elkies28.K28Z009.datum569 hm1) ⟨56986, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum570 (mem284 Elkies28.K28Z009.datum570 hm2) ⟨56987, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143127

namespace Row143128
local instance : Fact (Nat.Prime 708403) := ⟨Elkies28.K28Z009.datum571.prime⟩
noncomputable def split : SplitData 708403 where
  t0 := Elkies28.K28Z009.datum571.translatedRoot
  t1 := Elkies28.K28Z009.datum572.translatedRoot
  t2 := Elkies28.K28Z009.datum573.translatedRoot
  exponent := Elkies28.K28Z009.datum571.exponent
  root0 := Elkies28.K28Z009.datum571.root
  root1 := Elkies28.K28Z009.datum572.root
  root2 := Elkies28.K28Z009.datum573.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143128)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56988, by decide⟩ ⟨56989, by decide⟩ ⟨56990, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143128) = [(56988, 2), (56989, 2), (56990, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum571 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum572 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum573 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum571 (mem284 Elkies28.K28Z009.datum571 hm0) ⟨56988, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum572 (mem284 Elkies28.K28Z009.datum572 hm1) ⟨56989, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum573 (mem284 Elkies28.K28Z009.datum573 hm2) ⟨56990, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143128

namespace Row143129
local instance : Fact (Nat.Prime 708497) := ⟨Elkies28.K28Z009.datum579.prime⟩
noncomputable def split : SplitData 708497 where
  t0 := Elkies28.K28Z009.datum579.translatedRoot
  t1 := Elkies28.K28Z009.datum580.translatedRoot
  t2 := Elkies28.K28Z009.datum581.translatedRoot
  exponent := Elkies28.K28Z009.datum579.exponent
  root0 := Elkies28.K28Z009.datum579.root
  root1 := Elkies28.K28Z009.datum580.root
  root2 := Elkies28.K28Z009.datum581.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143129)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56996, by decide⟩ ⟨56997, by decide⟩ ⟨56998, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143129) = [(56996, 2), (56997, 2), (56998, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum579 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum580 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum581 ∈ Elkies28.K28C284.rawData := by simp [Elkies28.K28C284.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum579 (mem284 Elkies28.K28Z009.datum579 hm0) ⟨56996, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum580 (mem284 Elkies28.K28Z009.datum580 hm1) ⟨56997, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum581 (mem284 Elkies28.K28Z009.datum581 hm2) ⟨56998, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143129

namespace Row143130
local instance : Fact (Nat.Prime 708559) := ⟨Elkies28.K28Z009.datum583.prime⟩
noncomputable def split : SplitData 708559 where
  t0 := Elkies28.K28Z009.datum583.translatedRoot
  t1 := Elkies28.K28Z009.datum584.translatedRoot
  t2 := Elkies28.K28Z009.datum585.translatedRoot
  exponent := Elkies28.K28Z009.datum583.exponent
  root0 := Elkies28.K28Z009.datum583.root
  root1 := Elkies28.K28Z009.datum584.root
  root2 := Elkies28.K28Z009.datum585.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143130)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57000, by decide⟩ ⟨57001, by decide⟩ ⟨57002, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143130) = [(57000, 2), (57001, 2), (57002, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum583 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum584 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum585 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum583 (mem285 Elkies28.K28Z009.datum583 hm0) ⟨57000, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum584 (mem285 Elkies28.K28Z009.datum584 hm1) ⟨57001, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum585 (mem285 Elkies28.K28Z009.datum585 hm2) ⟨57002, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143130

namespace Row143131
local instance : Fact (Nat.Prime 708563) := ⟨Elkies28.K28Z009.datum586.prime⟩
noncomputable def split : SplitData 708563 where
  t0 := Elkies28.K28Z009.datum586.translatedRoot
  t1 := Elkies28.K28Z009.datum587.translatedRoot
  t2 := Elkies28.K28Z009.datum588.translatedRoot
  exponent := Elkies28.K28Z009.datum586.exponent
  root0 := Elkies28.K28Z009.datum586.root
  root1 := Elkies28.K28Z009.datum587.root
  root2 := Elkies28.K28Z009.datum588.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143131)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57003, by decide⟩ ⟨57004, by decide⟩ ⟨57005, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143131) = [(57003, 2), (57004, 2), (57005, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum586 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum587 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum588 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum586 (mem285 Elkies28.K28Z009.datum586 hm0) ⟨57003, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum587 (mem285 Elkies28.K28Z009.datum587 hm1) ⟨57004, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum588 (mem285 Elkies28.K28Z009.datum588 hm2) ⟨57005, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143131

namespace Row143132
local instance : Fact (Nat.Prime 708593) := ⟨Elkies28.K28Z009.datum590.prime⟩
noncomputable def split : SplitData 708593 where
  t0 := Elkies28.K28Z009.datum590.translatedRoot
  t1 := Elkies28.K28Z009.datum591.translatedRoot
  t2 := Elkies28.K28Z009.datum592.translatedRoot
  exponent := Elkies28.K28Z009.datum590.exponent
  root0 := Elkies28.K28Z009.datum590.root
  root1 := Elkies28.K28Z009.datum591.root
  root2 := Elkies28.K28Z009.datum592.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143132)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57007, by decide⟩ ⟨57008, by decide⟩ ⟨57009, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143132) = [(57007, 2), (57008, 2), (57009, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum590 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum591 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum592 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum590 (mem285 Elkies28.K28Z009.datum590 hm0) ⟨57007, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum591 (mem285 Elkies28.K28Z009.datum591 hm1) ⟨57008, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum592 (mem285 Elkies28.K28Z009.datum592 hm2) ⟨57009, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143132

namespace Row143133
local instance : Fact (Nat.Prime 708599) := ⟨Elkies28.K28Z009.datum593.prime⟩
noncomputable def split : SplitData 708599 where
  t0 := Elkies28.K28Z009.datum593.translatedRoot
  t1 := Elkies28.K28Z009.datum594.translatedRoot
  t2 := Elkies28.K28Z009.datum595.translatedRoot
  exponent := Elkies28.K28Z009.datum593.exponent
  root0 := Elkies28.K28Z009.datum593.root
  root1 := Elkies28.K28Z009.datum594.root
  root2 := Elkies28.K28Z009.datum595.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143133)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57010, by decide⟩ ⟨57011, by decide⟩ ⟨57012, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143133) = [(57010, 2), (57011, 2), (57012, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum593 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum594 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum595 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum593 (mem285 Elkies28.K28Z009.datum593 hm0) ⟨57010, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum594 (mem285 Elkies28.K28Z009.datum594 hm1) ⟨57011, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum595 (mem285 Elkies28.K28Z009.datum595 hm2) ⟨57012, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143133

namespace Row143134
local instance : Fact (Nat.Prime 708689) := ⟨Elkies28.K28Z009.datum597.prime⟩
noncomputable def split : SplitData 708689 where
  t0 := Elkies28.K28Z009.datum597.translatedRoot
  t1 := Elkies28.K28Z009.datum598.translatedRoot
  t2 := Elkies28.K28Z009.datum599.translatedRoot
  exponent := Elkies28.K28Z009.datum597.exponent
  root0 := Elkies28.K28Z009.datum597.root
  root1 := Elkies28.K28Z009.datum598.root
  root2 := Elkies28.K28Z009.datum599.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143134)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57014, by decide⟩ ⟨57015, by decide⟩ ⟨57016, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143134) = [(57014, 2), (57015, 2), (57016, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum597 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum598 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum599 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum597 (mem285 Elkies28.K28Z009.datum597 hm0) ⟨57014, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum598 (mem285 Elkies28.K28Z009.datum598 hm1) ⟨57015, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum599 (mem285 Elkies28.K28Z009.datum599 hm2) ⟨57016, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143134

namespace Row143135
local instance : Fact (Nat.Prime 708899) := ⟨Elkies28.K28Z009.datum606.prime⟩
noncomputable def split : SplitData 708899 where
  t0 := Elkies28.K28Z009.datum606.translatedRoot
  t1 := Elkies28.K28Z009.datum607.translatedRoot
  t2 := Elkies28.K28Z009.datum608.translatedRoot
  exponent := Elkies28.K28Z009.datum606.exponent
  root0 := Elkies28.K28Z009.datum606.root
  root1 := Elkies28.K28Z009.datum607.root
  root2 := Elkies28.K28Z009.datum608.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143135)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57023, by decide⟩ ⟨57024, by decide⟩ ⟨57025, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143135) = [(57023, 2), (57024, 2), (57025, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum606 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum607 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum608 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum606 (mem285 Elkies28.K28Z009.datum606 hm0) ⟨57023, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum607 (mem285 Elkies28.K28Z009.datum607 hm1) ⟨57024, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum608 (mem285 Elkies28.K28Z009.datum608 hm2) ⟨57025, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143135

namespace Row143136
local instance : Fact (Nat.Prime 708943) := ⟨Elkies28.K28Z009.datum612.prime⟩
noncomputable def split : SplitData 708943 where
  t0 := Elkies28.K28Z009.datum612.translatedRoot
  t1 := Elkies28.K28Z009.datum613.translatedRoot
  t2 := Elkies28.K28Z009.datum614.translatedRoot
  exponent := Elkies28.K28Z009.datum612.exponent
  root0 := Elkies28.K28Z009.datum612.root
  root1 := Elkies28.K28Z009.datum613.root
  root2 := Elkies28.K28Z009.datum614.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143136)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57029, by decide⟩ ⟨57030, by decide⟩ ⟨57031, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143136) = [(57029, 2), (57030, 2), (57031, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum612 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum613 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum614 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum612 (mem285 Elkies28.K28Z009.datum612 hm0) ⟨57029, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum613 (mem285 Elkies28.K28Z009.datum613 hm1) ⟨57030, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum614 (mem285 Elkies28.K28Z009.datum614 hm2) ⟨57031, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143136

namespace Row143137
local instance : Fact (Nat.Prime 708989) := ⟨Elkies28.K28Z009.datum617.prime⟩
noncomputable def split : SplitData 708989 where
  t0 := Elkies28.K28Z009.datum617.translatedRoot
  t1 := Elkies28.K28Z009.datum618.translatedRoot
  t2 := Elkies28.K28Z009.datum619.translatedRoot
  exponent := Elkies28.K28Z009.datum617.exponent
  root0 := Elkies28.K28Z009.datum617.root
  root1 := Elkies28.K28Z009.datum618.root
  root2 := Elkies28.K28Z009.datum619.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143137)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57034, by decide⟩ ⟨57035, by decide⟩ ⟨57036, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143137) = [(57034, 2), (57035, 2), (57036, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum617 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum618 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum619 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum617 (mem285 Elkies28.K28Z009.datum617 hm0) ⟨57034, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum618 (mem285 Elkies28.K28Z009.datum618 hm1) ⟨57035, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum619 (mem285 Elkies28.K28Z009.datum619 hm2) ⟨57036, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143137

namespace Row143138
local instance : Fact (Nat.Prime 709231) := ⟨Elkies28.K28Z009.datum628.prime⟩
noncomputable def split : SplitData 709231 where
  t0 := Elkies28.K28Z009.datum628.translatedRoot
  t1 := Elkies28.K28Z009.datum629.translatedRoot
  t2 := Elkies28.K28Z009.datum630.translatedRoot
  exponent := Elkies28.K28Z009.datum628.exponent
  root0 := Elkies28.K28Z009.datum628.root
  root1 := Elkies28.K28Z009.datum629.root
  root2 := Elkies28.K28Z009.datum630.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143138)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57045, by decide⟩ ⟨57046, by decide⟩ ⟨57047, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143138) = [(57045, 2), (57046, 2), (57047, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum628 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum629 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum630 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum628 (mem285 Elkies28.K28Z009.datum628 hm0) ⟨57045, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum629 (mem285 Elkies28.K28Z009.datum629 hm1) ⟨57046, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum630 (mem285 Elkies28.K28Z009.datum630 hm2) ⟨57047, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143138

namespace Row143139
local instance : Fact (Nat.Prime 709237) := ⟨Elkies28.K28Z009.datum631.prime⟩
noncomputable def split : SplitData 709237 where
  t0 := Elkies28.K28Z009.datum631.translatedRoot
  t1 := Elkies28.K28Z009.datum632.translatedRoot
  t2 := Elkies28.K28Z009.datum633.translatedRoot
  exponent := Elkies28.K28Z009.datum631.exponent
  root0 := Elkies28.K28Z009.datum631.root
  root1 := Elkies28.K28Z009.datum632.root
  root2 := Elkies28.K28Z009.datum633.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143139)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57048, by decide⟩ ⟨57049, by decide⟩ ⟨57050, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143139) = [(57048, 2), (57049, 2), (57050, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum631 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum632 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum633 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum631 (mem285 Elkies28.K28Z009.datum631 hm0) ⟨57048, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum632 (mem285 Elkies28.K28Z009.datum632 hm1) ⟨57049, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum633 (mem285 Elkies28.K28Z009.datum633 hm2) ⟨57050, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143139

namespace Row143140
local instance : Fact (Nat.Prime 709283) := ⟨Elkies28.K28Z009.datum635.prime⟩
noncomputable def split : SplitData 709283 where
  t0 := Elkies28.K28Z009.datum635.translatedRoot
  t1 := Elkies28.K28Z009.datum636.translatedRoot
  t2 := Elkies28.K28Z009.datum637.translatedRoot
  exponent := Elkies28.K28Z009.datum635.exponent
  root0 := Elkies28.K28Z009.datum635.root
  root1 := Elkies28.K28Z009.datum636.root
  root2 := Elkies28.K28Z009.datum637.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143140)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57052, by decide⟩ ⟨57053, by decide⟩ ⟨57054, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143140) = [(57052, 2), (57053, 2), (57054, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum635 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum636 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum637 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum635 (mem285 Elkies28.K28Z009.datum635 hm0) ⟨57052, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum636 (mem285 Elkies28.K28Z009.datum636 hm1) ⟨57053, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum637 (mem285 Elkies28.K28Z009.datum637 hm2) ⟨57054, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143140

namespace Row143141
local instance : Fact (Nat.Prime 709469) := ⟨Elkies28.K28Z009.datum646.prime⟩
noncomputable def split : SplitData 709469 where
  t0 := Elkies28.K28Z009.datum646.translatedRoot
  t1 := Elkies28.K28Z009.datum647.translatedRoot
  t2 := Elkies28.K28Z009.datum648.translatedRoot
  exponent := Elkies28.K28Z009.datum646.exponent
  root0 := Elkies28.K28Z009.datum646.root
  root1 := Elkies28.K28Z009.datum647.root
  root2 := Elkies28.K28Z009.datum648.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143141)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57063, by decide⟩ ⟨57064, by decide⟩ ⟨57065, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143141) = [(57063, 2), (57064, 2), (57065, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum646 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum647 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum648 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum646 (mem285 Elkies28.K28Z009.datum646 hm0) ⟨57063, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum647 (mem285 Elkies28.K28Z009.datum647 hm1) ⟨57064, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum648 (mem285 Elkies28.K28Z009.datum648 hm2) ⟨57065, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143141

namespace Row143142
local instance : Fact (Nat.Prime 709531) := ⟨Elkies28.K28Z009.datum650.prime⟩
noncomputable def split : SplitData 709531 where
  t0 := Elkies28.K28Z009.datum650.translatedRoot
  t1 := Elkies28.K28Z009.datum651.translatedRoot
  t2 := Elkies28.K28Z009.datum652.translatedRoot
  exponent := Elkies28.K28Z009.datum650.exponent
  root0 := Elkies28.K28Z009.datum650.root
  root1 := Elkies28.K28Z009.datum651.root
  root2 := Elkies28.K28Z009.datum652.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143142)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57067, by decide⟩ ⟨57068, by decide⟩ ⟨57069, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143142) = [(57067, 2), (57068, 2), (57069, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum650 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum651 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum652 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum650 (mem285 Elkies28.K28Z009.datum650 hm0) ⟨57067, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum651 (mem285 Elkies28.K28Z009.datum651 hm1) ⟨57068, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum652 (mem285 Elkies28.K28Z009.datum652 hm2) ⟨57069, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143142

namespace Row143143
local instance : Fact (Nat.Prime 709547) := ⟨Elkies28.K28Z009.datum653.prime⟩
noncomputable def split : SplitData 709547 where
  t0 := Elkies28.K28Z009.datum653.translatedRoot
  t1 := Elkies28.K28Z009.datum654.translatedRoot
  t2 := Elkies28.K28Z009.datum655.translatedRoot
  exponent := Elkies28.K28Z009.datum653.exponent
  root0 := Elkies28.K28Z009.datum653.root
  root1 := Elkies28.K28Z009.datum654.root
  root2 := Elkies28.K28Z009.datum655.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143143)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57070, by decide⟩ ⟨57071, by decide⟩ ⟨57072, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143143) = [(57070, 2), (57071, 2), (57072, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum653 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum654 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum655 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum653 (mem285 Elkies28.K28Z009.datum653 hm0) ⟨57070, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum654 (mem285 Elkies28.K28Z009.datum654 hm1) ⟨57071, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum655 (mem285 Elkies28.K28Z009.datum655 hm2) ⟨57072, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143143

namespace Row143144
local instance : Fact (Nat.Prime 709673) := ⟨Elkies28.K28Z009.datum658.prime⟩
noncomputable def split : SplitData 709673 where
  t0 := Elkies28.K28Z009.datum658.translatedRoot
  t1 := Elkies28.K28Z009.datum659.translatedRoot
  t2 := Elkies28.K28Z009.datum660.translatedRoot
  exponent := Elkies28.K28Z009.datum658.exponent
  root0 := Elkies28.K28Z009.datum658.root
  root1 := Elkies28.K28Z009.datum659.root
  root2 := Elkies28.K28Z009.datum660.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143144)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57075, by decide⟩ ⟨57076, by decide⟩ ⟨57077, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143144) = [(57075, 2), (57076, 2), (57077, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum658 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum659 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum660 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum658 (mem285 Elkies28.K28Z009.datum658 hm0) ⟨57075, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum659 (mem285 Elkies28.K28Z009.datum659 hm1) ⟨57076, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum660 (mem285 Elkies28.K28Z009.datum660 hm2) ⟨57077, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143144

namespace Row143145
local instance : Fact (Nat.Prime 709741) := ⟨Elkies28.K28Z009.datum664.prime⟩
noncomputable def split : SplitData 709741 where
  t0 := Elkies28.K28Z009.datum664.translatedRoot
  t1 := Elkies28.K28Z009.datum665.translatedRoot
  t2 := Elkies28.K28Z009.datum666.translatedRoot
  exponent := Elkies28.K28Z009.datum664.exponent
  root0 := Elkies28.K28Z009.datum664.root
  root1 := Elkies28.K28Z009.datum665.root
  root2 := Elkies28.K28Z009.datum666.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143145)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57081, by decide⟩ ⟨57082, by decide⟩ ⟨57083, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143145) = [(57081, 2), (57082, 2), (57083, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum664 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum665 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum666 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum664 (mem285 Elkies28.K28Z009.datum664 hm0) ⟨57081, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum665 (mem285 Elkies28.K28Z009.datum665 hm1) ⟨57082, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum666 (mem285 Elkies28.K28Z009.datum666 hm2) ⟨57083, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143145

namespace Row143146
local instance : Fact (Nat.Prime 709777) := ⟨Elkies28.K28Z009.datum668.prime⟩
noncomputable def split : SplitData 709777 where
  t0 := Elkies28.K28Z009.datum668.translatedRoot
  t1 := Elkies28.K28Z009.datum669.translatedRoot
  t2 := Elkies28.K28Z009.datum670.translatedRoot
  exponent := Elkies28.K28Z009.datum668.exponent
  root0 := Elkies28.K28Z009.datum668.root
  root1 := Elkies28.K28Z009.datum669.root
  root2 := Elkies28.K28Z009.datum670.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143146)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57085, by decide⟩ ⟨57086, by decide⟩ ⟨57087, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143146) = [(57085, 2), (57086, 2), (57087, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum668 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum669 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum670 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum668 (mem285 Elkies28.K28Z009.datum668 hm0) ⟨57085, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum669 (mem285 Elkies28.K28Z009.datum669 hm1) ⟨57086, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum670 (mem285 Elkies28.K28Z009.datum670 hm2) ⟨57087, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143146

namespace Row143147
local instance : Fact (Nat.Prime 709831) := ⟨Elkies28.K28Z009.datum673.prime⟩
noncomputable def split : SplitData 709831 where
  t0 := Elkies28.K28Z009.datum673.translatedRoot
  t1 := Elkies28.K28Z009.datum674.translatedRoot
  t2 := Elkies28.K28Z009.datum675.translatedRoot
  exponent := Elkies28.K28Z009.datum673.exponent
  root0 := Elkies28.K28Z009.datum673.root
  root1 := Elkies28.K28Z009.datum674.root
  root2 := Elkies28.K28Z009.datum675.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143147)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57090, by decide⟩ ⟨57091, by decide⟩ ⟨57092, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143147) = [(57090, 2), (57091, 2), (57092, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum673 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum674 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum675 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum673 (mem285 Elkies28.K28Z009.datum673 hm0) ⟨57090, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum674 (mem285 Elkies28.K28Z009.datum674 hm1) ⟨57091, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum675 (mem285 Elkies28.K28Z009.datum675 hm2) ⟨57092, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143147

def part000 : List (Fin 149155) := [rowFin 143048, rowFin 143049, rowFin 143050, rowFin 143051, rowFin 143052, rowFin 143053, rowFin 143054, rowFin 143055, rowFin 143056, rowFin 143057]

def part001 : List (Fin 149155) := [rowFin 143058, rowFin 143059, rowFin 143060, rowFin 143061, rowFin 143062, rowFin 143063, rowFin 143064, rowFin 143065, rowFin 143066, rowFin 143067]

def part002 : List (Fin 149155) := [rowFin 143068, rowFin 143069, rowFin 143070, rowFin 143071, rowFin 143072, rowFin 143073, rowFin 143074, rowFin 143075, rowFin 143076, rowFin 143077]

def part003 : List (Fin 149155) := [rowFin 143078, rowFin 143079, rowFin 143080, rowFin 143081, rowFin 143082, rowFin 143083, rowFin 143084, rowFin 143085, rowFin 143086, rowFin 143087]

def part004 : List (Fin 149155) := [rowFin 143088, rowFin 143089, rowFin 143090, rowFin 143091, rowFin 143092, rowFin 143093, rowFin 143094, rowFin 143095, rowFin 143096, rowFin 143097]

def part005 : List (Fin 149155) := [rowFin 143098, rowFin 143099, rowFin 143100, rowFin 143101, rowFin 143102, rowFin 143103, rowFin 143104, rowFin 143105, rowFin 143106, rowFin 143107]

def part006 : List (Fin 149155) := [rowFin 143108, rowFin 143109, rowFin 143110, rowFin 143111, rowFin 143112, rowFin 143113, rowFin 143114, rowFin 143115, rowFin 143116, rowFin 143117]

def part007 : List (Fin 149155) := [rowFin 143118, rowFin 143119, rowFin 143120, rowFin 143121, rowFin 143122, rowFin 143123, rowFin 143124, rowFin 143125, rowFin 143126, rowFin 143127]

def part008 : List (Fin 149155) := [rowFin 143128, rowFin 143129, rowFin 143130, rowFin 143131, rowFin 143132, rowFin 143133, rowFin 143134, rowFin 143135, rowFin 143136, rowFin 143137]

def part009 : List (Fin 149155) := [rowFin 143138, rowFin 143139, rowFin 143140, rowFin 143141, rowFin 143142, rowFin 143143, rowFin 143144, rowFin 143145, rowFin 143146, rowFin 143147]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143048.done (And.intro Row143049.done (And.intro Row143050.done (And.intro Row143051.done (And.intro Row143052.done (And.intro Row143053.done (And.intro Row143054.done (And.intro Row143055.done (And.intro Row143056.done (Row143057.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143058.done (And.intro Row143059.done (And.intro Row143060.done (And.intro Row143061.done (And.intro Row143062.done (And.intro Row143063.done (And.intro Row143064.done (And.intro Row143065.done (And.intro Row143066.done (Row143067.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143068.done (And.intro Row143069.done (And.intro Row143070.done (And.intro Row143071.done (And.intro Row143072.done (And.intro Row143073.done (And.intro Row143074.done (And.intro Row143075.done (And.intro Row143076.done (Row143077.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143078.done (And.intro Row143079.done (And.intro Row143080.done (And.intro Row143081.done (And.intro Row143082.done (And.intro Row143083.done (And.intro Row143084.done (And.intro Row143085.done (And.intro Row143086.done (Row143087.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143088.done (And.intro Row143089.done (And.intro Row143090.done (And.intro Row143091.done (And.intro Row143092.done (And.intro Row143093.done (And.intro Row143094.done (And.intro Row143095.done (And.intro Row143096.done (Row143097.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143098.done (And.intro Row143099.done (And.intro Row143100.done (And.intro Row143101.done (And.intro Row143102.done (And.intro Row143103.done (And.intro Row143104.done (And.intro Row143105.done (And.intro Row143106.done (Row143107.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143108.done (And.intro Row143109.done (And.intro Row143110.done (And.intro Row143111.done (And.intro Row143112.done (And.intro Row143113.done (And.intro Row143114.done (And.intro Row143115.done (And.intro Row143116.done (Row143117.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143118.done (And.intro Row143119.done (And.intro Row143120.done (And.intro Row143121.done (And.intro Row143122.done (And.intro Row143123.done (And.intro Row143124.done (And.intro Row143125.done (And.intro Row143126.done (Row143127.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143128.done (And.intro Row143129.done (And.intro Row143130.done (And.intro Row143131.done (And.intro Row143132.done (And.intro Row143133.done (And.intro Row143134.done (And.intro Row143135.done (And.intro Row143136.done (Row143137.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143138.done (And.intro Row143139.done (And.intro Row143140.done (And.intro Row143141.done (And.intro Row143142.done (And.intro Row143143.done (And.intro Row143144.done (And.intro Row143145.done (And.intro Row143146.done (Row143147.done)))))))))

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
end Elkies28.ScalarShards.G095
