import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28R027
import roots.K28R028
import roots.K28R029
import roots.K28R030

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G010
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem027 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C027.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N003.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))))

private lemma mem028 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C028.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N003.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))

private lemma mem029 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C029.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N003.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))

private lemma mem030 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C030.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N003.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr h)))))))))))))))))

namespace Row134548
local instance : Fact (Nat.Prime 54709) := ⟨Elkies28.K28R027.datum065.prime⟩
noncomputable def split : SplitData 54709 where
  t0 := Elkies28.K28R027.datum065.translatedRoot
  t1 := Elkies28.K28R027.datum066.translatedRoot
  t2 := Elkies28.K28R027.datum067.translatedRoot
  exponent := Elkies28.K28R027.datum065.exponent
  root0 := Elkies28.K28R027.datum065.root
  root1 := Elkies28.K28R027.datum066.root
  root2 := Elkies28.K28R027.datum067.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134548)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5482, by decide⟩ ⟨5483, by decide⟩ ⟨5484, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134548) = [(5482, 2), (5483, 2), (5484, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum065 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum066 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum067 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R027.datum065 (mem027 Elkies28.K28R027.datum065 hm0) ⟨5482, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R027.datum066 (mem027 Elkies28.K28R027.datum066 hm1) ⟨5483, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R027.datum067 (mem027 Elkies28.K28R027.datum067 hm2) ⟨5484, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134548

namespace Row134549
local instance : Fact (Nat.Prime 54713) := ⟨Elkies28.K28R027.datum068.prime⟩
noncomputable def split : SplitData 54713 where
  t0 := Elkies28.K28R027.datum068.translatedRoot
  t1 := Elkies28.K28R027.datum069.translatedRoot
  t2 := Elkies28.K28R027.datum070.translatedRoot
  exponent := Elkies28.K28R027.datum068.exponent
  root0 := Elkies28.K28R027.datum068.root
  root1 := Elkies28.K28R027.datum069.root
  root2 := Elkies28.K28R027.datum070.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134549)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5485, by decide⟩ ⟨5486, by decide⟩ ⟨5487, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134549) = [(5485, 2), (5486, 2), (5487, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum068 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum069 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum070 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R027.datum068 (mem027 Elkies28.K28R027.datum068 hm0) ⟨5485, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R027.datum069 (mem027 Elkies28.K28R027.datum069 hm1) ⟨5486, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R027.datum070 (mem027 Elkies28.K28R027.datum070 hm2) ⟨5487, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134549

namespace Row134550
local instance : Fact (Nat.Prime 54881) := ⟨Elkies28.K28R027.datum081.prime⟩
noncomputable def split : SplitData 54881 where
  t0 := Elkies28.K28R027.datum081.translatedRoot
  t1 := Elkies28.K28R027.datum082.translatedRoot
  t2 := Elkies28.K28R027.datum083.translatedRoot
  exponent := Elkies28.K28R027.datum081.exponent
  root0 := Elkies28.K28R027.datum081.root
  root1 := Elkies28.K28R027.datum082.root
  root2 := Elkies28.K28R027.datum083.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134550)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5498, by decide⟩ ⟨5499, by decide⟩ ⟨5500, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134550) = [(5498, 2), (5499, 2), (5500, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum081 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum082 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum083 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R027.datum081 (mem027 Elkies28.K28R027.datum081 hm0) ⟨5498, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R027.datum082 (mem027 Elkies28.K28R027.datum082 hm1) ⟨5499, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R027.datum083 (mem027 Elkies28.K28R027.datum083 hm2) ⟨5500, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134550

namespace Row134551
local instance : Fact (Nat.Prime 54907) := ⟨Elkies28.K28R027.datum084.prime⟩
noncomputable def split : SplitData 54907 where
  t0 := Elkies28.K28R027.datum084.translatedRoot
  t1 := Elkies28.K28R027.datum085.translatedRoot
  t2 := Elkies28.K28R027.datum086.translatedRoot
  exponent := Elkies28.K28R027.datum084.exponent
  root0 := Elkies28.K28R027.datum084.root
  root1 := Elkies28.K28R027.datum085.root
  root2 := Elkies28.K28R027.datum086.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134551)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5501, by decide⟩ ⟨5502, by decide⟩ ⟨5503, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134551) = [(5501, 2), (5502, 2), (5503, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum084 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum085 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum086 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R027.datum084 (mem027 Elkies28.K28R027.datum084 hm0) ⟨5501, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R027.datum085 (mem027 Elkies28.K28R027.datum085 hm1) ⟨5502, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R027.datum086 (mem027 Elkies28.K28R027.datum086 hm2) ⟨5503, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134551

namespace Row134552
local instance : Fact (Nat.Prime 54959) := ⟨Elkies28.K28R027.datum089.prime⟩
noncomputable def split : SplitData 54959 where
  t0 := Elkies28.K28R027.datum089.translatedRoot
  t1 := Elkies28.K28R027.datum090.translatedRoot
  t2 := Elkies28.K28R027.datum091.translatedRoot
  exponent := Elkies28.K28R027.datum089.exponent
  root0 := Elkies28.K28R027.datum089.root
  root1 := Elkies28.K28R027.datum090.root
  root2 := Elkies28.K28R027.datum091.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134552)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5506, by decide⟩ ⟨5507, by decide⟩ ⟨5508, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134552) = [(5506, 2), (5507, 2), (5508, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum089 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum090 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum091 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R027.datum089 (mem027 Elkies28.K28R027.datum089 hm0) ⟨5506, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R027.datum090 (mem027 Elkies28.K28R027.datum090 hm1) ⟨5507, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R027.datum091 (mem027 Elkies28.K28R027.datum091 hm2) ⟨5508, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134552

namespace Row134553
local instance : Fact (Nat.Prime 55009) := ⟨Elkies28.K28R027.datum094.prime⟩
noncomputable def split : SplitData 55009 where
  t0 := Elkies28.K28R027.datum094.translatedRoot
  t1 := Elkies28.K28R027.datum095.translatedRoot
  t2 := Elkies28.K28R027.datum096.translatedRoot
  exponent := Elkies28.K28R027.datum094.exponent
  root0 := Elkies28.K28R027.datum094.root
  root1 := Elkies28.K28R027.datum095.root
  root2 := Elkies28.K28R027.datum096.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134553)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5511, by decide⟩ ⟨5512, by decide⟩ ⟨5513, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134553) = [(5511, 2), (5512, 2), (5513, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum094 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum095 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum096 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R027.datum094 (mem027 Elkies28.K28R027.datum094 hm0) ⟨5511, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R027.datum095 (mem027 Elkies28.K28R027.datum095 hm1) ⟨5512, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R027.datum096 (mem027 Elkies28.K28R027.datum096 hm2) ⟨5513, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134553

namespace Row134554
local instance : Fact (Nat.Prime 55049) := ⟨Elkies28.K28R027.datum098.prime⟩
noncomputable def split : SplitData 55049 where
  t0 := Elkies28.K28R027.datum098.translatedRoot
  t1 := Elkies28.K28R027.datum099.translatedRoot
  t2 := Elkies28.K28R027.datum100.translatedRoot
  exponent := Elkies28.K28R027.datum098.exponent
  root0 := Elkies28.K28R027.datum098.root
  root1 := Elkies28.K28R027.datum099.root
  root2 := Elkies28.K28R027.datum100.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134554)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5515, by decide⟩ ⟨5516, by decide⟩ ⟨5517, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134554) = [(5515, 2), (5516, 2), (5517, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum098 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum099 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum100 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R027.datum098 (mem027 Elkies28.K28R027.datum098 hm0) ⟨5515, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R027.datum099 (mem027 Elkies28.K28R027.datum099 hm1) ⟨5516, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R027.datum100 (mem027 Elkies28.K28R027.datum100 hm2) ⟨5517, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134554

namespace Row134555
local instance : Fact (Nat.Prime 55117) := ⟨Elkies28.K28R027.datum103.prime⟩
noncomputable def split : SplitData 55117 where
  t0 := Elkies28.K28R027.datum103.translatedRoot
  t1 := Elkies28.K28R027.datum104.translatedRoot
  t2 := Elkies28.K28R027.datum105.translatedRoot
  exponent := Elkies28.K28R027.datum103.exponent
  root0 := Elkies28.K28R027.datum103.root
  root1 := Elkies28.K28R027.datum104.root
  root2 := Elkies28.K28R027.datum105.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134555)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5520, by decide⟩ ⟨5521, by decide⟩ ⟨5522, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134555) = [(5520, 2), (5521, 2), (5522, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum103 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum104 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum105 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R027.datum103 (mem027 Elkies28.K28R027.datum103 hm0) ⟨5520, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R027.datum104 (mem027 Elkies28.K28R027.datum104 hm1) ⟨5521, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R027.datum105 (mem027 Elkies28.K28R027.datum105 hm2) ⟨5522, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134555

namespace Row134556
local instance : Fact (Nat.Prime 55127) := ⟨Elkies28.K28R027.datum106.prime⟩
noncomputable def split : SplitData 55127 where
  t0 := Elkies28.K28R027.datum106.translatedRoot
  t1 := Elkies28.K28R027.datum107.translatedRoot
  t2 := Elkies28.K28R027.datum108.translatedRoot
  exponent := Elkies28.K28R027.datum106.exponent
  root0 := Elkies28.K28R027.datum106.root
  root1 := Elkies28.K28R027.datum107.root
  root2 := Elkies28.K28R027.datum108.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134556)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5523, by decide⟩ ⟨5524, by decide⟩ ⟨5525, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134556) = [(5523, 2), (5524, 2), (5525, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum106 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum107 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum108 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R027.datum106 (mem027 Elkies28.K28R027.datum106 hm0) ⟨5523, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R027.datum107 (mem027 Elkies28.K28R027.datum107 hm1) ⟨5524, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R027.datum108 (mem027 Elkies28.K28R027.datum108 hm2) ⟨5525, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134556

namespace Row134557
local instance : Fact (Nat.Prime 55147) := ⟨Elkies28.K28R027.datum109.prime⟩
noncomputable def split : SplitData 55147 where
  t0 := Elkies28.K28R027.datum109.translatedRoot
  t1 := Elkies28.K28R027.datum110.translatedRoot
  t2 := Elkies28.K28R027.datum111.translatedRoot
  exponent := Elkies28.K28R027.datum109.exponent
  root0 := Elkies28.K28R027.datum109.root
  root1 := Elkies28.K28R027.datum110.root
  root2 := Elkies28.K28R027.datum111.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134557)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5526, by decide⟩ ⟨5527, by decide⟩ ⟨5528, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134557) = [(5526, 2), (5527, 2), (5528, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum109 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum110 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum111 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R027.datum109 (mem027 Elkies28.K28R027.datum109 hm0) ⟨5526, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R027.datum110 (mem027 Elkies28.K28R027.datum110 hm1) ⟨5527, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R027.datum111 (mem027 Elkies28.K28R027.datum111 hm2) ⟨5528, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134557

namespace Row134558
local instance : Fact (Nat.Prime 55163) := ⟨Elkies28.K28R027.datum112.prime⟩
noncomputable def split : SplitData 55163 where
  t0 := Elkies28.K28R027.datum112.translatedRoot
  t1 := Elkies28.K28R027.datum113.translatedRoot
  t2 := Elkies28.K28R027.datum114.translatedRoot
  exponent := Elkies28.K28R027.datum112.exponent
  root0 := Elkies28.K28R027.datum112.root
  root1 := Elkies28.K28R027.datum113.root
  root2 := Elkies28.K28R027.datum114.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134558)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5529, by decide⟩ ⟨5530, by decide⟩ ⟨5531, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134558) = [(5529, 2), (5530, 2), (5531, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum112 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum113 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum114 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R027.datum112 (mem027 Elkies28.K28R027.datum112 hm0) ⟨5529, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R027.datum113 (mem027 Elkies28.K28R027.datum113 hm1) ⟨5530, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R027.datum114 (mem027 Elkies28.K28R027.datum114 hm2) ⟨5531, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134558

namespace Row134559
local instance : Fact (Nat.Prime 55243) := ⟨Elkies28.K28R027.datum120.prime⟩
noncomputable def split : SplitData 55243 where
  t0 := Elkies28.K28R027.datum120.translatedRoot
  t1 := Elkies28.K28R027.datum121.translatedRoot
  t2 := Elkies28.K28R027.datum122.translatedRoot
  exponent := Elkies28.K28R027.datum120.exponent
  root0 := Elkies28.K28R027.datum120.root
  root1 := Elkies28.K28R027.datum121.root
  root2 := Elkies28.K28R027.datum122.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134559)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5537, by decide⟩ ⟨5538, by decide⟩ ⟨5539, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134559) = [(5537, 2), (5538, 2), (5539, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum120 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum121 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum122 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R027.datum120 (mem027 Elkies28.K28R027.datum120 hm0) ⟨5537, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R027.datum121 (mem027 Elkies28.K28R027.datum121 hm1) ⟨5538, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R027.datum122 (mem027 Elkies28.K28R027.datum122 hm2) ⟨5539, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134559

namespace Row134560
local instance : Fact (Nat.Prime 55249) := ⟨Elkies28.K28R027.datum123.prime⟩
noncomputable def split : SplitData 55249 where
  t0 := Elkies28.K28R027.datum123.translatedRoot
  t1 := Elkies28.K28R027.datum124.translatedRoot
  t2 := Elkies28.K28R027.datum125.translatedRoot
  exponent := Elkies28.K28R027.datum123.exponent
  root0 := Elkies28.K28R027.datum123.root
  root1 := Elkies28.K28R027.datum124.root
  root2 := Elkies28.K28R027.datum125.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134560)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5540, by decide⟩ ⟨5541, by decide⟩ ⟨5542, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134560) = [(5540, 2), (5541, 2), (5542, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum123 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum124 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum125 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R027.datum123 (mem027 Elkies28.K28R027.datum123 hm0) ⟨5540, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R027.datum124 (mem027 Elkies28.K28R027.datum124 hm1) ⟨5541, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R027.datum125 (mem027 Elkies28.K28R027.datum125 hm2) ⟨5542, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134560

namespace Row134561
local instance : Fact (Nat.Prime 55259) := ⟨Elkies28.K28R027.datum126.prime⟩
noncomputable def split : SplitData 55259 where
  t0 := Elkies28.K28R027.datum126.translatedRoot
  t1 := Elkies28.K28R027.datum127.translatedRoot
  t2 := Elkies28.K28R027.datum128.translatedRoot
  exponent := Elkies28.K28R027.datum126.exponent
  root0 := Elkies28.K28R027.datum126.root
  root1 := Elkies28.K28R027.datum127.root
  root2 := Elkies28.K28R027.datum128.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134561)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5543, by decide⟩ ⟨5544, by decide⟩ ⟨5545, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134561) = [(5543, 2), (5544, 2), (5545, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum126 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum127 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum128 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R027.datum126 (mem027 Elkies28.K28R027.datum126 hm0) ⟨5543, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R027.datum127 (mem027 Elkies28.K28R027.datum127 hm1) ⟨5544, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R027.datum128 (mem027 Elkies28.K28R027.datum128 hm2) ⟨5545, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134561

namespace Row134562
local instance : Fact (Nat.Prime 55313) := ⟨Elkies28.K28R027.datum129.prime⟩
noncomputable def split : SplitData 55313 where
  t0 := Elkies28.K28R027.datum129.translatedRoot
  t1 := Elkies28.K28R027.datum130.translatedRoot
  t2 := Elkies28.K28R027.datum131.translatedRoot
  exponent := Elkies28.K28R027.datum129.exponent
  root0 := Elkies28.K28R027.datum129.root
  root1 := Elkies28.K28R027.datum130.root
  root2 := Elkies28.K28R027.datum131.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134562)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5546, by decide⟩ ⟨5547, by decide⟩ ⟨5548, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134562) = [(5546, 2), (5547, 2), (5548, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum129 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum130 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum131 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R027.datum129 (mem027 Elkies28.K28R027.datum129 hm0) ⟨5546, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R027.datum130 (mem027 Elkies28.K28R027.datum130 hm1) ⟨5547, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R027.datum131 (mem027 Elkies28.K28R027.datum131 hm2) ⟨5548, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134562

namespace Row134563
local instance : Fact (Nat.Prime 55337) := ⟨Elkies28.K28R027.datum132.prime⟩
noncomputable def split : SplitData 55337 where
  t0 := Elkies28.K28R027.datum132.translatedRoot
  t1 := Elkies28.K28R027.datum133.translatedRoot
  t2 := Elkies28.K28R027.datum134.translatedRoot
  exponent := Elkies28.K28R027.datum132.exponent
  root0 := Elkies28.K28R027.datum132.root
  root1 := Elkies28.K28R027.datum133.root
  root2 := Elkies28.K28R027.datum134.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134563)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5549, by decide⟩ ⟨5550, by decide⟩ ⟨5551, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134563) = [(5549, 2), (5550, 2), (5551, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum132 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum133 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum134 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R027.datum132 (mem027 Elkies28.K28R027.datum132 hm0) ⟨5549, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R027.datum133 (mem027 Elkies28.K28R027.datum133 hm1) ⟨5550, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R027.datum134 (mem027 Elkies28.K28R027.datum134 hm2) ⟨5551, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134563

namespace Row134564
local instance : Fact (Nat.Prime 55457) := ⟨Elkies28.K28R027.datum140.prime⟩
noncomputable def split : SplitData 55457 where
  t0 := Elkies28.K28R027.datum140.translatedRoot
  t1 := Elkies28.K28R027.datum141.translatedRoot
  t2 := Elkies28.K28R027.datum142.translatedRoot
  exponent := Elkies28.K28R027.datum140.exponent
  root0 := Elkies28.K28R027.datum140.root
  root1 := Elkies28.K28R027.datum141.root
  root2 := Elkies28.K28R027.datum142.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134564)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5557, by decide⟩ ⟨5558, by decide⟩ ⟨5559, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134564) = [(5557, 2), (5558, 2), (5559, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum140 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum141 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum142 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R027.datum140 (mem027 Elkies28.K28R027.datum140 hm0) ⟨5557, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R027.datum141 (mem027 Elkies28.K28R027.datum141 hm1) ⟨5558, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R027.datum142 (mem027 Elkies28.K28R027.datum142 hm2) ⟨5559, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134564

namespace Row134565
local instance : Fact (Nat.Prime 55603) := ⟨Elkies28.K28R027.datum149.prime⟩
noncomputable def split : SplitData 55603 where
  t0 := Elkies28.K28R027.datum149.translatedRoot
  t1 := Elkies28.K28R027.datum150.translatedRoot
  t2 := Elkies28.K28R027.datum151.translatedRoot
  exponent := Elkies28.K28R027.datum149.exponent
  root0 := Elkies28.K28R027.datum149.root
  root1 := Elkies28.K28R027.datum150.root
  root2 := Elkies28.K28R027.datum151.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134565)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5566, by decide⟩ ⟨5567, by decide⟩ ⟨5568, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134565) = [(5566, 2), (5567, 2), (5568, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum149 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum150 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum151 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R027.datum149 (mem027 Elkies28.K28R027.datum149 hm0) ⟨5566, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R027.datum150 (mem027 Elkies28.K28R027.datum150 hm1) ⟨5567, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R027.datum151 (mem027 Elkies28.K28R027.datum151 hm2) ⟨5568, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134565

namespace Row134566
local instance : Fact (Nat.Prime 55609) := ⟨Elkies28.K28R027.datum152.prime⟩
noncomputable def split : SplitData 55609 where
  t0 := Elkies28.K28R027.datum152.translatedRoot
  t1 := Elkies28.K28R027.datum153.translatedRoot
  t2 := Elkies28.K28R027.datum154.translatedRoot
  exponent := Elkies28.K28R027.datum152.exponent
  root0 := Elkies28.K28R027.datum152.root
  root1 := Elkies28.K28R027.datum153.root
  root2 := Elkies28.K28R027.datum154.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134566)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5569, by decide⟩ ⟨5570, by decide⟩ ⟨5571, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134566) = [(5569, 2), (5570, 2), (5571, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum152 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum153 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum154 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R027.datum152 (mem027 Elkies28.K28R027.datum152 hm0) ⟨5569, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R027.datum153 (mem027 Elkies28.K28R027.datum153 hm1) ⟨5570, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R027.datum154 (mem027 Elkies28.K28R027.datum154 hm2) ⟨5571, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134566

namespace Row134567
local instance : Fact (Nat.Prime 55633) := ⟨Elkies28.K28R027.datum157.prime⟩
noncomputable def split : SplitData 55633 where
  t0 := Elkies28.K28R027.datum157.translatedRoot
  t1 := Elkies28.K28R027.datum158.translatedRoot
  t2 := Elkies28.K28R027.datum159.translatedRoot
  exponent := Elkies28.K28R027.datum157.exponent
  root0 := Elkies28.K28R027.datum157.root
  root1 := Elkies28.K28R027.datum158.root
  root2 := Elkies28.K28R027.datum159.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134567)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5574, by decide⟩ ⟨5575, by decide⟩ ⟨5576, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134567) = [(5574, 2), (5575, 2), (5576, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum157 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum158 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum159 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R027.datum157 (mem027 Elkies28.K28R027.datum157 hm0) ⟨5574, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R027.datum158 (mem027 Elkies28.K28R027.datum158 hm1) ⟨5575, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R027.datum159 (mem027 Elkies28.K28R027.datum159 hm2) ⟨5576, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134567

namespace Row134568
local instance : Fact (Nat.Prime 55639) := ⟨Elkies28.K28R027.datum160.prime⟩
noncomputable def split : SplitData 55639 where
  t0 := Elkies28.K28R027.datum160.translatedRoot
  t1 := Elkies28.K28R027.datum161.translatedRoot
  t2 := Elkies28.K28R027.datum162.translatedRoot
  exponent := Elkies28.K28R027.datum160.exponent
  root0 := Elkies28.K28R027.datum160.root
  root1 := Elkies28.K28R027.datum161.root
  root2 := Elkies28.K28R027.datum162.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134568)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5577, by decide⟩ ⟨5578, by decide⟩ ⟨5579, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134568) = [(5577, 2), (5578, 2), (5579, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum160 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum161 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum162 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R027.datum160 (mem027 Elkies28.K28R027.datum160 hm0) ⟨5577, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R027.datum161 (mem027 Elkies28.K28R027.datum161 hm1) ⟨5578, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R027.datum162 (mem027 Elkies28.K28R027.datum162 hm2) ⟨5579, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134568

namespace Row134569
local instance : Fact (Nat.Prime 55763) := ⟨Elkies28.K28R027.datum170.prime⟩
noncomputable def split : SplitData 55763 where
  t0 := Elkies28.K28R027.datum170.translatedRoot
  t1 := Elkies28.K28R027.datum171.translatedRoot
  t2 := Elkies28.K28R027.datum172.translatedRoot
  exponent := Elkies28.K28R027.datum170.exponent
  root0 := Elkies28.K28R027.datum170.root
  root1 := Elkies28.K28R027.datum171.root
  root2 := Elkies28.K28R027.datum172.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134569)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5587, by decide⟩ ⟨5588, by decide⟩ ⟨5589, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134569) = [(5587, 2), (5588, 2), (5589, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum170 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum171 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum172 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R027.datum170 (mem027 Elkies28.K28R027.datum170 hm0) ⟨5587, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R027.datum171 (mem027 Elkies28.K28R027.datum171 hm1) ⟨5588, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R027.datum172 (mem027 Elkies28.K28R027.datum172 hm2) ⟨5589, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134569

namespace Row134570
local instance : Fact (Nat.Prime 55787) := ⟨Elkies28.K28R027.datum173.prime⟩
noncomputable def split : SplitData 55787 where
  t0 := Elkies28.K28R027.datum173.translatedRoot
  t1 := Elkies28.K28R027.datum174.translatedRoot
  t2 := Elkies28.K28R027.datum175.translatedRoot
  exponent := Elkies28.K28R027.datum173.exponent
  root0 := Elkies28.K28R027.datum173.root
  root1 := Elkies28.K28R027.datum174.root
  root2 := Elkies28.K28R027.datum175.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134570)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5590, by decide⟩ ⟨5591, by decide⟩ ⟨5592, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134570) = [(5590, 2), (5591, 2), (5592, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum173 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum174 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum175 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R027.datum173 (mem027 Elkies28.K28R027.datum173 hm0) ⟨5590, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R027.datum174 (mem027 Elkies28.K28R027.datum174 hm1) ⟨5591, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R027.datum175 (mem027 Elkies28.K28R027.datum175 hm2) ⟨5592, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134570

namespace Row134571
local instance : Fact (Nat.Prime 55813) := ⟨Elkies28.K28R027.datum179.prime⟩
noncomputable def split : SplitData 55813 where
  t0 := Elkies28.K28R027.datum179.translatedRoot
  t1 := Elkies28.K28R027.datum180.translatedRoot
  t2 := Elkies28.K28R027.datum181.translatedRoot
  exponent := Elkies28.K28R027.datum179.exponent
  root0 := Elkies28.K28R027.datum179.root
  root1 := Elkies28.K28R027.datum180.root
  root2 := Elkies28.K28R027.datum181.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134571)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5596, by decide⟩ ⟨5597, by decide⟩ ⟨5598, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134571) = [(5596, 2), (5597, 2), (5598, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum179 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum180 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum181 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R027.datum179 (mem027 Elkies28.K28R027.datum179 hm0) ⟨5596, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R027.datum180 (mem027 Elkies28.K28R027.datum180 hm1) ⟨5597, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R027.datum181 (mem027 Elkies28.K28R027.datum181 hm2) ⟨5598, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134571

namespace Row134572
local instance : Fact (Nat.Prime 55819) := ⟨Elkies28.K28R027.datum182.prime⟩
noncomputable def split : SplitData 55819 where
  t0 := Elkies28.K28R027.datum182.translatedRoot
  t1 := Elkies28.K28R027.datum183.translatedRoot
  t2 := Elkies28.K28R027.datum184.translatedRoot
  exponent := Elkies28.K28R027.datum182.exponent
  root0 := Elkies28.K28R027.datum182.root
  root1 := Elkies28.K28R027.datum183.root
  root2 := Elkies28.K28R027.datum184.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134572)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5599, by decide⟩ ⟨5600, by decide⟩ ⟨5601, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134572) = [(5599, 2), (5600, 2), (5601, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum182 ∈ Elkies28.K28C027.rawData := by simp [Elkies28.K28C027.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum183 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum184 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R027.datum182 (mem027 Elkies28.K28R027.datum182 hm0) ⟨5599, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R027.datum183 (mem028 Elkies28.K28R027.datum183 hm1) ⟨5600, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R027.datum184 (mem028 Elkies28.K28R027.datum184 hm2) ⟨5601, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134572

namespace Row134573
local instance : Fact (Nat.Prime 55871) := ⟨Elkies28.K28R027.datum188.prime⟩
noncomputable def split : SplitData 55871 where
  t0 := Elkies28.K28R027.datum188.translatedRoot
  t1 := Elkies28.K28R027.datum189.translatedRoot
  t2 := Elkies28.K28R027.datum190.translatedRoot
  exponent := Elkies28.K28R027.datum188.exponent
  root0 := Elkies28.K28R027.datum188.root
  root1 := Elkies28.K28R027.datum189.root
  root2 := Elkies28.K28R027.datum190.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134573)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5605, by decide⟩ ⟨5606, by decide⟩ ⟨5607, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134573) = [(5605, 2), (5606, 2), (5607, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum188 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum189 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum190 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R027.datum188 (mem028 Elkies28.K28R027.datum188 hm0) ⟨5605, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R027.datum189 (mem028 Elkies28.K28R027.datum189 hm1) ⟨5606, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R027.datum190 (mem028 Elkies28.K28R027.datum190 hm2) ⟨5607, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134573

namespace Row134574
local instance : Fact (Nat.Prime 55889) := ⟨Elkies28.K28R027.datum191.prime⟩
noncomputable def split : SplitData 55889 where
  t0 := Elkies28.K28R027.datum191.translatedRoot
  t1 := Elkies28.K28R027.datum192.translatedRoot
  t2 := Elkies28.K28R027.datum193.translatedRoot
  exponent := Elkies28.K28R027.datum191.exponent
  root0 := Elkies28.K28R027.datum191.root
  root1 := Elkies28.K28R027.datum192.root
  root2 := Elkies28.K28R027.datum193.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134574)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5608, by decide⟩ ⟨5609, by decide⟩ ⟨5610, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134574) = [(5608, 2), (5609, 2), (5610, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum191 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum192 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum193 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R027.datum191 (mem028 Elkies28.K28R027.datum191 hm0) ⟨5608, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R027.datum192 (mem028 Elkies28.K28R027.datum192 hm1) ⟨5609, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R027.datum193 (mem028 Elkies28.K28R027.datum193 hm2) ⟨5610, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134574

namespace Row134575
local instance : Fact (Nat.Prime 55933) := ⟨Elkies28.K28R027.datum197.prime⟩
noncomputable def split : SplitData 55933 where
  t0 := Elkies28.K28R027.datum197.translatedRoot
  t1 := Elkies28.K28R027.datum198.translatedRoot
  t2 := Elkies28.K28R027.datum199.translatedRoot
  exponent := Elkies28.K28R027.datum197.exponent
  root0 := Elkies28.K28R027.datum197.root
  root1 := Elkies28.K28R027.datum198.root
  root2 := Elkies28.K28R027.datum199.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134575)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5614, by decide⟩ ⟨5615, by decide⟩ ⟨5616, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134575) = [(5614, 2), (5615, 2), (5616, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum197 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum198 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum199 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R027.datum197 (mem028 Elkies28.K28R027.datum197 hm0) ⟨5614, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R027.datum198 (mem028 Elkies28.K28R027.datum198 hm1) ⟨5615, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R027.datum199 (mem028 Elkies28.K28R027.datum199 hm2) ⟨5616, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134575

namespace Row134576
local instance : Fact (Nat.Prime 56081) := ⟨Elkies28.K28R028.datum002.prime⟩
noncomputable def split : SplitData 56081 where
  t0 := Elkies28.K28R028.datum002.translatedRoot
  t1 := Elkies28.K28R028.datum003.translatedRoot
  t2 := Elkies28.K28R028.datum004.translatedRoot
  exponent := Elkies28.K28R028.datum002.exponent
  root0 := Elkies28.K28R028.datum002.root
  root1 := Elkies28.K28R028.datum003.root
  root2 := Elkies28.K28R028.datum004.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134576)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5619, by decide⟩ ⟨5620, by decide⟩ ⟨5621, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134576) = [(5619, 2), (5620, 2), (5621, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum002 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum003 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum004 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R028.datum002 (mem028 Elkies28.K28R028.datum002 hm0) ⟨5619, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R028.datum003 (mem028 Elkies28.K28R028.datum003 hm1) ⟨5620, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R028.datum004 (mem028 Elkies28.K28R028.datum004 hm2) ⟨5621, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134576

namespace Row134577
local instance : Fact (Nat.Prime 56101) := ⟨Elkies28.K28R028.datum007.prime⟩
noncomputable def split : SplitData 56101 where
  t0 := Elkies28.K28R028.datum007.translatedRoot
  t1 := Elkies28.K28R028.datum008.translatedRoot
  t2 := Elkies28.K28R028.datum009.translatedRoot
  exponent := Elkies28.K28R028.datum007.exponent
  root0 := Elkies28.K28R028.datum007.root
  root1 := Elkies28.K28R028.datum008.root
  root2 := Elkies28.K28R028.datum009.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134577)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5624, by decide⟩ ⟨5625, by decide⟩ ⟨5626, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134577) = [(5624, 2), (5625, 2), (5626, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum007 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum008 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum009 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R028.datum007 (mem028 Elkies28.K28R028.datum007 hm0) ⟨5624, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R028.datum008 (mem028 Elkies28.K28R028.datum008 hm1) ⟨5625, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R028.datum009 (mem028 Elkies28.K28R028.datum009 hm2) ⟨5626, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134577

namespace Row134578
local instance : Fact (Nat.Prime 56131) := ⟨Elkies28.K28R028.datum012.prime⟩
noncomputable def split : SplitData 56131 where
  t0 := Elkies28.K28R028.datum012.translatedRoot
  t1 := Elkies28.K28R028.datum013.translatedRoot
  t2 := Elkies28.K28R028.datum014.translatedRoot
  exponent := Elkies28.K28R028.datum012.exponent
  root0 := Elkies28.K28R028.datum012.root
  root1 := Elkies28.K28R028.datum013.root
  root2 := Elkies28.K28R028.datum014.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134578)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5629, by decide⟩ ⟨5630, by decide⟩ ⟨5631, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134578) = [(5629, 2), (5630, 2), (5631, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum012 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum013 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum014 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R028.datum012 (mem028 Elkies28.K28R028.datum012 hm0) ⟨5629, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R028.datum013 (mem028 Elkies28.K28R028.datum013 hm1) ⟨5630, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R028.datum014 (mem028 Elkies28.K28R028.datum014 hm2) ⟨5631, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134578

namespace Row134579
local instance : Fact (Nat.Prime 56179) := ⟨Elkies28.K28R028.datum016.prime⟩
noncomputable def split : SplitData 56179 where
  t0 := Elkies28.K28R028.datum016.translatedRoot
  t1 := Elkies28.K28R028.datum017.translatedRoot
  t2 := Elkies28.K28R028.datum018.translatedRoot
  exponent := Elkies28.K28R028.datum016.exponent
  root0 := Elkies28.K28R028.datum016.root
  root1 := Elkies28.K28R028.datum017.root
  root2 := Elkies28.K28R028.datum018.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134579)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5633, by decide⟩ ⟨5634, by decide⟩ ⟨5635, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134579) = [(5633, 2), (5634, 2), (5635, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum016 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum017 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum018 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R028.datum016 (mem028 Elkies28.K28R028.datum016 hm0) ⟨5633, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R028.datum017 (mem028 Elkies28.K28R028.datum017 hm1) ⟨5634, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R028.datum018 (mem028 Elkies28.K28R028.datum018 hm2) ⟨5635, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134579

namespace Row134580
local instance : Fact (Nat.Prime 56209) := ⟨Elkies28.K28R028.datum021.prime⟩
noncomputable def split : SplitData 56209 where
  t0 := Elkies28.K28R028.datum021.translatedRoot
  t1 := Elkies28.K28R028.datum022.translatedRoot
  t2 := Elkies28.K28R028.datum023.translatedRoot
  exponent := Elkies28.K28R028.datum021.exponent
  root0 := Elkies28.K28R028.datum021.root
  root1 := Elkies28.K28R028.datum022.root
  root2 := Elkies28.K28R028.datum023.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134580)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5638, by decide⟩ ⟨5639, by decide⟩ ⟨5640, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134580) = [(5638, 2), (5639, 2), (5640, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum021 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum022 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum023 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R028.datum021 (mem028 Elkies28.K28R028.datum021 hm0) ⟨5638, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R028.datum022 (mem028 Elkies28.K28R028.datum022 hm1) ⟨5639, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R028.datum023 (mem028 Elkies28.K28R028.datum023 hm2) ⟨5640, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134580

namespace Row134581
local instance : Fact (Nat.Prime 56263) := ⟨Elkies28.K28R028.datum027.prime⟩
noncomputable def split : SplitData 56263 where
  t0 := Elkies28.K28R028.datum027.translatedRoot
  t1 := Elkies28.K28R028.datum028.translatedRoot
  t2 := Elkies28.K28R028.datum029.translatedRoot
  exponent := Elkies28.K28R028.datum027.exponent
  root0 := Elkies28.K28R028.datum027.root
  root1 := Elkies28.K28R028.datum028.root
  root2 := Elkies28.K28R028.datum029.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134581)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5644, by decide⟩ ⟨5645, by decide⟩ ⟨5646, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134581) = [(5644, 2), (5645, 2), (5646, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum027 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum028 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum029 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R028.datum027 (mem028 Elkies28.K28R028.datum027 hm0) ⟨5644, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R028.datum028 (mem028 Elkies28.K28R028.datum028 hm1) ⟨5645, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R028.datum029 (mem028 Elkies28.K28R028.datum029 hm2) ⟨5646, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134581

namespace Row134582
local instance : Fact (Nat.Prime 56267) := ⟨Elkies28.K28R028.datum030.prime⟩
noncomputable def split : SplitData 56267 where
  t0 := Elkies28.K28R028.datum030.translatedRoot
  t1 := Elkies28.K28R028.datum031.translatedRoot
  t2 := Elkies28.K28R028.datum032.translatedRoot
  exponent := Elkies28.K28R028.datum030.exponent
  root0 := Elkies28.K28R028.datum030.root
  root1 := Elkies28.K28R028.datum031.root
  root2 := Elkies28.K28R028.datum032.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134582)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5647, by decide⟩ ⟨5648, by decide⟩ ⟨5649, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134582) = [(5647, 2), (5648, 2), (5649, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum030 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum031 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum032 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R028.datum030 (mem028 Elkies28.K28R028.datum030 hm0) ⟨5647, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R028.datum031 (mem028 Elkies28.K28R028.datum031 hm1) ⟨5648, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R028.datum032 (mem028 Elkies28.K28R028.datum032 hm2) ⟨5649, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134582

namespace Row134583
local instance : Fact (Nat.Prime 56269) := ⟨Elkies28.K28R028.datum033.prime⟩
noncomputable def split : SplitData 56269 where
  t0 := Elkies28.K28R028.datum033.translatedRoot
  t1 := Elkies28.K28R028.datum034.translatedRoot
  t2 := Elkies28.K28R028.datum035.translatedRoot
  exponent := Elkies28.K28R028.datum033.exponent
  root0 := Elkies28.K28R028.datum033.root
  root1 := Elkies28.K28R028.datum034.root
  root2 := Elkies28.K28R028.datum035.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134583)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5650, by decide⟩ ⟨5651, by decide⟩ ⟨5652, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134583) = [(5650, 2), (5651, 2), (5652, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum033 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum034 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum035 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R028.datum033 (mem028 Elkies28.K28R028.datum033 hm0) ⟨5650, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R028.datum034 (mem028 Elkies28.K28R028.datum034 hm1) ⟨5651, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R028.datum035 (mem028 Elkies28.K28R028.datum035 hm2) ⟨5652, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134583

namespace Row134584
local instance : Fact (Nat.Prime 56311) := ⟨Elkies28.K28R028.datum037.prime⟩
noncomputable def split : SplitData 56311 where
  t0 := Elkies28.K28R028.datum037.translatedRoot
  t1 := Elkies28.K28R028.datum038.translatedRoot
  t2 := Elkies28.K28R028.datum039.translatedRoot
  exponent := Elkies28.K28R028.datum037.exponent
  root0 := Elkies28.K28R028.datum037.root
  root1 := Elkies28.K28R028.datum038.root
  root2 := Elkies28.K28R028.datum039.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134584)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5654, by decide⟩ ⟨5655, by decide⟩ ⟨5656, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134584) = [(5654, 2), (5655, 2), (5656, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum037 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum038 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum039 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R028.datum037 (mem028 Elkies28.K28R028.datum037 hm0) ⟨5654, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R028.datum038 (mem028 Elkies28.K28R028.datum038 hm1) ⟨5655, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R028.datum039 (mem028 Elkies28.K28R028.datum039 hm2) ⟨5656, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134584

namespace Row134585
local instance : Fact (Nat.Prime 56369) := ⟨Elkies28.K28R028.datum041.prime⟩
noncomputable def split : SplitData 56369 where
  t0 := Elkies28.K28R028.datum041.translatedRoot
  t1 := Elkies28.K28R028.datum042.translatedRoot
  t2 := Elkies28.K28R028.datum043.translatedRoot
  exponent := Elkies28.K28R028.datum041.exponent
  root0 := Elkies28.K28R028.datum041.root
  root1 := Elkies28.K28R028.datum042.root
  root2 := Elkies28.K28R028.datum043.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134585)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5658, by decide⟩ ⟨5659, by decide⟩ ⟨5660, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134585) = [(5658, 2), (5659, 2), (5660, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum041 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum042 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum043 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R028.datum041 (mem028 Elkies28.K28R028.datum041 hm0) ⟨5658, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R028.datum042 (mem028 Elkies28.K28R028.datum042 hm1) ⟨5659, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R028.datum043 (mem028 Elkies28.K28R028.datum043 hm2) ⟨5660, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134585

namespace Row134586
local instance : Fact (Nat.Prime 56417) := ⟨Elkies28.K28R028.datum046.prime⟩
noncomputable def split : SplitData 56417 where
  t0 := Elkies28.K28R028.datum046.translatedRoot
  t1 := Elkies28.K28R028.datum047.translatedRoot
  t2 := Elkies28.K28R028.datum048.translatedRoot
  exponent := Elkies28.K28R028.datum046.exponent
  root0 := Elkies28.K28R028.datum046.root
  root1 := Elkies28.K28R028.datum047.root
  root2 := Elkies28.K28R028.datum048.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134586)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5663, by decide⟩ ⟨5664, by decide⟩ ⟨5665, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134586) = [(5663, 2), (5664, 2), (5665, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum046 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum047 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum048 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R028.datum046 (mem028 Elkies28.K28R028.datum046 hm0) ⟨5663, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R028.datum047 (mem028 Elkies28.K28R028.datum047 hm1) ⟨5664, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R028.datum048 (mem028 Elkies28.K28R028.datum048 hm2) ⟨5665, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134586

namespace Row134587
local instance : Fact (Nat.Prime 56453) := ⟨Elkies28.K28R028.datum049.prime⟩
noncomputable def split : SplitData 56453 where
  t0 := Elkies28.K28R028.datum049.translatedRoot
  t1 := Elkies28.K28R028.datum050.translatedRoot
  t2 := Elkies28.K28R028.datum051.translatedRoot
  exponent := Elkies28.K28R028.datum049.exponent
  root0 := Elkies28.K28R028.datum049.root
  root1 := Elkies28.K28R028.datum050.root
  root2 := Elkies28.K28R028.datum051.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134587)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5666, by decide⟩ ⟨5667, by decide⟩ ⟨5668, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134587) = [(5666, 2), (5667, 2), (5668, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum049 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum050 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum051 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R028.datum049 (mem028 Elkies28.K28R028.datum049 hm0) ⟨5666, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R028.datum050 (mem028 Elkies28.K28R028.datum050 hm1) ⟨5667, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R028.datum051 (mem028 Elkies28.K28R028.datum051 hm2) ⟨5668, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134587

namespace Row134588
local instance : Fact (Nat.Prime 56597) := ⟨Elkies28.K28R028.datum060.prime⟩
noncomputable def split : SplitData 56597 where
  t0 := Elkies28.K28R028.datum060.translatedRoot
  t1 := Elkies28.K28R028.datum061.translatedRoot
  t2 := Elkies28.K28R028.datum062.translatedRoot
  exponent := Elkies28.K28R028.datum060.exponent
  root0 := Elkies28.K28R028.datum060.root
  root1 := Elkies28.K28R028.datum061.root
  root2 := Elkies28.K28R028.datum062.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134588)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5677, by decide⟩ ⟨5678, by decide⟩ ⟨5679, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134588) = [(5677, 2), (5678, 2), (5679, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum060 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum061 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum062 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R028.datum060 (mem028 Elkies28.K28R028.datum060 hm0) ⟨5677, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R028.datum061 (mem028 Elkies28.K28R028.datum061 hm1) ⟨5678, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R028.datum062 (mem028 Elkies28.K28R028.datum062 hm2) ⟨5679, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134588

namespace Row134589
local instance : Fact (Nat.Prime 56783) := ⟨Elkies28.K28R028.datum074.prime⟩
noncomputable def split : SplitData 56783 where
  t0 := Elkies28.K28R028.datum074.translatedRoot
  t1 := Elkies28.K28R028.datum075.translatedRoot
  t2 := Elkies28.K28R028.datum076.translatedRoot
  exponent := Elkies28.K28R028.datum074.exponent
  root0 := Elkies28.K28R028.datum074.root
  root1 := Elkies28.K28R028.datum075.root
  root2 := Elkies28.K28R028.datum076.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134589)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5691, by decide⟩ ⟨5692, by decide⟩ ⟨5693, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134589) = [(5691, 2), (5692, 2), (5693, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum074 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum075 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum076 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R028.datum074 (mem028 Elkies28.K28R028.datum074 hm0) ⟨5691, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R028.datum075 (mem028 Elkies28.K28R028.datum075 hm1) ⟨5692, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R028.datum076 (mem028 Elkies28.K28R028.datum076 hm2) ⟨5693, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134589

namespace Row134590
local instance : Fact (Nat.Prime 56929) := ⟨Elkies28.K28R028.datum087.prime⟩
noncomputable def split : SplitData 56929 where
  t0 := Elkies28.K28R028.datum087.translatedRoot
  t1 := Elkies28.K28R028.datum088.translatedRoot
  t2 := Elkies28.K28R028.datum089.translatedRoot
  exponent := Elkies28.K28R028.datum087.exponent
  root0 := Elkies28.K28R028.datum087.root
  root1 := Elkies28.K28R028.datum088.root
  root2 := Elkies28.K28R028.datum089.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134590)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5704, by decide⟩ ⟨5705, by decide⟩ ⟨5706, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134590) = [(5704, 2), (5705, 2), (5706, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum087 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum088 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum089 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R028.datum087 (mem028 Elkies28.K28R028.datum087 hm0) ⟨5704, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R028.datum088 (mem028 Elkies28.K28R028.datum088 hm1) ⟨5705, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R028.datum089 (mem028 Elkies28.K28R028.datum089 hm2) ⟨5706, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134590

namespace Row134591
local instance : Fact (Nat.Prime 56951) := ⟨Elkies28.K28R028.datum091.prime⟩
noncomputable def split : SplitData 56951 where
  t0 := Elkies28.K28R028.datum091.translatedRoot
  t1 := Elkies28.K28R028.datum092.translatedRoot
  t2 := Elkies28.K28R028.datum093.translatedRoot
  exponent := Elkies28.K28R028.datum091.exponent
  root0 := Elkies28.K28R028.datum091.root
  root1 := Elkies28.K28R028.datum092.root
  root2 := Elkies28.K28R028.datum093.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134591)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5708, by decide⟩ ⟨5709, by decide⟩ ⟨5710, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134591) = [(5708, 2), (5709, 2), (5710, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum091 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum092 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum093 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R028.datum091 (mem028 Elkies28.K28R028.datum091 hm0) ⟨5708, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R028.datum092 (mem028 Elkies28.K28R028.datum092 hm1) ⟨5709, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R028.datum093 (mem028 Elkies28.K28R028.datum093 hm2) ⟨5710, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134591

namespace Row134592
local instance : Fact (Nat.Prime 56993) := ⟨Elkies28.K28R028.datum096.prime⟩
noncomputable def split : SplitData 56993 where
  t0 := Elkies28.K28R028.datum096.translatedRoot
  t1 := Elkies28.K28R028.datum097.translatedRoot
  t2 := Elkies28.K28R028.datum098.translatedRoot
  exponent := Elkies28.K28R028.datum096.exponent
  root0 := Elkies28.K28R028.datum096.root
  root1 := Elkies28.K28R028.datum097.root
  root2 := Elkies28.K28R028.datum098.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134592)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5713, by decide⟩ ⟨5714, by decide⟩ ⟨5715, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134592) = [(5713, 2), (5714, 2), (5715, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum096 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum097 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum098 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R028.datum096 (mem028 Elkies28.K28R028.datum096 hm0) ⟨5713, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R028.datum097 (mem028 Elkies28.K28R028.datum097 hm1) ⟨5714, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R028.datum098 (mem028 Elkies28.K28R028.datum098 hm2) ⟨5715, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134592

namespace Row134593
local instance : Fact (Nat.Prime 56999) := ⟨Elkies28.K28R028.datum099.prime⟩
noncomputable def split : SplitData 56999 where
  t0 := Elkies28.K28R028.datum099.translatedRoot
  t1 := Elkies28.K28R028.datum100.translatedRoot
  t2 := Elkies28.K28R028.datum101.translatedRoot
  exponent := Elkies28.K28R028.datum099.exponent
  root0 := Elkies28.K28R028.datum099.root
  root1 := Elkies28.K28R028.datum100.root
  root2 := Elkies28.K28R028.datum101.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134593)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5716, by decide⟩ ⟨5717, by decide⟩ ⟨5718, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134593) = [(5716, 2), (5717, 2), (5718, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum099 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum100 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum101 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R028.datum099 (mem028 Elkies28.K28R028.datum099 hm0) ⟨5716, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R028.datum100 (mem028 Elkies28.K28R028.datum100 hm1) ⟨5717, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R028.datum101 (mem028 Elkies28.K28R028.datum101 hm2) ⟨5718, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134593

namespace Row134594
local instance : Fact (Nat.Prime 57097) := ⟨Elkies28.K28R028.datum106.prime⟩
noncomputable def split : SplitData 57097 where
  t0 := Elkies28.K28R028.datum106.translatedRoot
  t1 := Elkies28.K28R028.datum107.translatedRoot
  t2 := Elkies28.K28R028.datum108.translatedRoot
  exponent := Elkies28.K28R028.datum106.exponent
  root0 := Elkies28.K28R028.datum106.root
  root1 := Elkies28.K28R028.datum107.root
  root2 := Elkies28.K28R028.datum108.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134594)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5723, by decide⟩ ⟨5724, by decide⟩ ⟨5725, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134594) = [(5723, 2), (5724, 2), (5725, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum106 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum107 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum108 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R028.datum106 (mem028 Elkies28.K28R028.datum106 hm0) ⟨5723, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R028.datum107 (mem028 Elkies28.K28R028.datum107 hm1) ⟨5724, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R028.datum108 (mem028 Elkies28.K28R028.datum108 hm2) ⟨5725, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134594

namespace Row134595
local instance : Fact (Nat.Prime 57283) := ⟨Elkies28.K28R028.datum120.prime⟩
noncomputable def split : SplitData 57283 where
  t0 := Elkies28.K28R028.datum120.translatedRoot
  t1 := Elkies28.K28R028.datum121.translatedRoot
  t2 := Elkies28.K28R028.datum122.translatedRoot
  exponent := Elkies28.K28R028.datum120.exponent
  root0 := Elkies28.K28R028.datum120.root
  root1 := Elkies28.K28R028.datum121.root
  root2 := Elkies28.K28R028.datum122.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134595)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5737, by decide⟩ ⟨5738, by decide⟩ ⟨5739, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134595) = [(5737, 2), (5738, 2), (5739, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum120 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum121 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum122 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R028.datum120 (mem028 Elkies28.K28R028.datum120 hm0) ⟨5737, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R028.datum121 (mem028 Elkies28.K28R028.datum121 hm1) ⟨5738, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R028.datum122 (mem028 Elkies28.K28R028.datum122 hm2) ⟨5739, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134595

namespace Row134596
local instance : Fact (Nat.Prime 57347) := ⟨Elkies28.K28R028.datum125.prime⟩
noncomputable def split : SplitData 57347 where
  t0 := Elkies28.K28R028.datum125.translatedRoot
  t1 := Elkies28.K28R028.datum126.translatedRoot
  t2 := Elkies28.K28R028.datum127.translatedRoot
  exponent := Elkies28.K28R028.datum125.exponent
  root0 := Elkies28.K28R028.datum125.root
  root1 := Elkies28.K28R028.datum126.root
  root2 := Elkies28.K28R028.datum127.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134596)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5742, by decide⟩ ⟨5743, by decide⟩ ⟨5744, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134596) = [(5742, 2), (5743, 2), (5744, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum125 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum126 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum127 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R028.datum125 (mem028 Elkies28.K28R028.datum125 hm0) ⟨5742, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R028.datum126 (mem028 Elkies28.K28R028.datum126 hm1) ⟨5743, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R028.datum127 (mem028 Elkies28.K28R028.datum127 hm2) ⟨5744, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134596

namespace Row134597
local instance : Fact (Nat.Prime 57373) := ⟨Elkies28.K28R028.datum130.prime⟩
noncomputable def split : SplitData 57373 where
  t0 := Elkies28.K28R028.datum130.translatedRoot
  t1 := Elkies28.K28R028.datum131.translatedRoot
  t2 := Elkies28.K28R028.datum132.translatedRoot
  exponent := Elkies28.K28R028.datum130.exponent
  root0 := Elkies28.K28R028.datum130.root
  root1 := Elkies28.K28R028.datum131.root
  root2 := Elkies28.K28R028.datum132.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134597)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5747, by decide⟩ ⟨5748, by decide⟩ ⟨5749, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134597) = [(5747, 2), (5748, 2), (5749, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum130 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum131 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum132 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R028.datum130 (mem028 Elkies28.K28R028.datum130 hm0) ⟨5747, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R028.datum131 (mem028 Elkies28.K28R028.datum131 hm1) ⟨5748, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R028.datum132 (mem028 Elkies28.K28R028.datum132 hm2) ⟨5749, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134597

namespace Row134598
local instance : Fact (Nat.Prime 57389) := ⟨Elkies28.K28R028.datum134.prime⟩
noncomputable def split : SplitData 57389 where
  t0 := Elkies28.K28R028.datum134.translatedRoot
  t1 := Elkies28.K28R028.datum135.translatedRoot
  t2 := Elkies28.K28R028.datum136.translatedRoot
  exponent := Elkies28.K28R028.datum134.exponent
  root0 := Elkies28.K28R028.datum134.root
  root1 := Elkies28.K28R028.datum135.root
  root2 := Elkies28.K28R028.datum136.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134598)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5751, by decide⟩ ⟨5752, by decide⟩ ⟨5753, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134598) = [(5751, 2), (5752, 2), (5753, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum134 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum135 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum136 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R028.datum134 (mem028 Elkies28.K28R028.datum134 hm0) ⟨5751, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R028.datum135 (mem028 Elkies28.K28R028.datum135 hm1) ⟨5752, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R028.datum136 (mem028 Elkies28.K28R028.datum136 hm2) ⟨5753, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134598

namespace Row134599
local instance : Fact (Nat.Prime 57413) := ⟨Elkies28.K28R028.datum137.prime⟩
noncomputable def split : SplitData 57413 where
  t0 := Elkies28.K28R028.datum137.translatedRoot
  t1 := Elkies28.K28R028.datum138.translatedRoot
  t2 := Elkies28.K28R028.datum139.translatedRoot
  exponent := Elkies28.K28R028.datum137.exponent
  root0 := Elkies28.K28R028.datum137.root
  root1 := Elkies28.K28R028.datum138.root
  root2 := Elkies28.K28R028.datum139.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134599)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5754, by decide⟩ ⟨5755, by decide⟩ ⟨5756, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134599) = [(5754, 2), (5755, 2), (5756, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum137 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum138 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum139 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R028.datum137 (mem028 Elkies28.K28R028.datum137 hm0) ⟨5754, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R028.datum138 (mem028 Elkies28.K28R028.datum138 hm1) ⟨5755, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R028.datum139 (mem028 Elkies28.K28R028.datum139 hm2) ⟨5756, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134599

namespace Row134600
local instance : Fact (Nat.Prime 57529) := ⟨Elkies28.K28R028.datum145.prime⟩
noncomputable def split : SplitData 57529 where
  t0 := Elkies28.K28R028.datum145.translatedRoot
  t1 := Elkies28.K28R028.datum146.translatedRoot
  t2 := Elkies28.K28R028.datum147.translatedRoot
  exponent := Elkies28.K28R028.datum145.exponent
  root0 := Elkies28.K28R028.datum145.root
  root1 := Elkies28.K28R028.datum146.root
  root2 := Elkies28.K28R028.datum147.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134600)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5762, by decide⟩ ⟨5763, by decide⟩ ⟨5764, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134600) = [(5762, 2), (5763, 2), (5764, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum145 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum146 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum147 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R028.datum145 (mem028 Elkies28.K28R028.datum145 hm0) ⟨5762, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R028.datum146 (mem028 Elkies28.K28R028.datum146 hm1) ⟨5763, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R028.datum147 (mem028 Elkies28.K28R028.datum147 hm2) ⟨5764, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134600

namespace Row134601
local instance : Fact (Nat.Prime 57601) := ⟨Elkies28.K28R028.datum151.prime⟩
noncomputable def split : SplitData 57601 where
  t0 := Elkies28.K28R028.datum151.translatedRoot
  t1 := Elkies28.K28R028.datum152.translatedRoot
  t2 := Elkies28.K28R028.datum153.translatedRoot
  exponent := Elkies28.K28R028.datum151.exponent
  root0 := Elkies28.K28R028.datum151.root
  root1 := Elkies28.K28R028.datum152.root
  root2 := Elkies28.K28R028.datum153.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134601)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5768, by decide⟩ ⟨5769, by decide⟩ ⟨5770, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134601) = [(5768, 2), (5769, 2), (5770, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum151 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum152 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum153 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R028.datum151 (mem028 Elkies28.K28R028.datum151 hm0) ⟨5768, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R028.datum152 (mem028 Elkies28.K28R028.datum152 hm1) ⟨5769, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R028.datum153 (mem028 Elkies28.K28R028.datum153 hm2) ⟨5770, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134601

namespace Row134602
local instance : Fact (Nat.Prime 57709) := ⟨Elkies28.K28R028.datum160.prime⟩
noncomputable def split : SplitData 57709 where
  t0 := Elkies28.K28R028.datum160.translatedRoot
  t1 := Elkies28.K28R028.datum161.translatedRoot
  t2 := Elkies28.K28R028.datum162.translatedRoot
  exponent := Elkies28.K28R028.datum160.exponent
  root0 := Elkies28.K28R028.datum160.root
  root1 := Elkies28.K28R028.datum161.root
  root2 := Elkies28.K28R028.datum162.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134602)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5777, by decide⟩ ⟨5778, by decide⟩ ⟨5779, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134602) = [(5777, 2), (5778, 2), (5779, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum160 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum161 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum162 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R028.datum160 (mem028 Elkies28.K28R028.datum160 hm0) ⟨5777, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R028.datum161 (mem028 Elkies28.K28R028.datum161 hm1) ⟨5778, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R028.datum162 (mem028 Elkies28.K28R028.datum162 hm2) ⟨5779, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134602

namespace Row134603
local instance : Fact (Nat.Prime 57713) := ⟨Elkies28.K28R028.datum163.prime⟩
noncomputable def split : SplitData 57713 where
  t0 := Elkies28.K28R028.datum163.translatedRoot
  t1 := Elkies28.K28R028.datum164.translatedRoot
  t2 := Elkies28.K28R028.datum165.translatedRoot
  exponent := Elkies28.K28R028.datum163.exponent
  root0 := Elkies28.K28R028.datum163.root
  root1 := Elkies28.K28R028.datum164.root
  root2 := Elkies28.K28R028.datum165.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134603)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5780, by decide⟩ ⟨5781, by decide⟩ ⟨5782, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134603) = [(5780, 2), (5781, 2), (5782, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum163 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum164 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum165 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R028.datum163 (mem028 Elkies28.K28R028.datum163 hm0) ⟨5780, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R028.datum164 (mem028 Elkies28.K28R028.datum164 hm1) ⟨5781, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R028.datum165 (mem028 Elkies28.K28R028.datum165 hm2) ⟨5782, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134603

namespace Row134604
local instance : Fact (Nat.Prime 57751) := ⟨Elkies28.K28R028.datum169.prime⟩
noncomputable def split : SplitData 57751 where
  t0 := Elkies28.K28R028.datum169.translatedRoot
  t1 := Elkies28.K28R028.datum170.translatedRoot
  t2 := Elkies28.K28R028.datum171.translatedRoot
  exponent := Elkies28.K28R028.datum169.exponent
  root0 := Elkies28.K28R028.datum169.root
  root1 := Elkies28.K28R028.datum170.root
  root2 := Elkies28.K28R028.datum171.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134604)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5786, by decide⟩ ⟨5787, by decide⟩ ⟨5788, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134604) = [(5786, 2), (5787, 2), (5788, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum169 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum170 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum171 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R028.datum169 (mem028 Elkies28.K28R028.datum169 hm0) ⟨5786, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R028.datum170 (mem028 Elkies28.K28R028.datum170 hm1) ⟨5787, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R028.datum171 (mem028 Elkies28.K28R028.datum171 hm2) ⟨5788, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134604

namespace Row134605
local instance : Fact (Nat.Prime 57793) := ⟨Elkies28.K28R028.datum174.prime⟩
noncomputable def split : SplitData 57793 where
  t0 := Elkies28.K28R028.datum174.translatedRoot
  t1 := Elkies28.K28R028.datum175.translatedRoot
  t2 := Elkies28.K28R028.datum176.translatedRoot
  exponent := Elkies28.K28R028.datum174.exponent
  root0 := Elkies28.K28R028.datum174.root
  root1 := Elkies28.K28R028.datum175.root
  root2 := Elkies28.K28R028.datum176.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134605)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5791, by decide⟩ ⟨5792, by decide⟩ ⟨5793, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134605) = [(5791, 2), (5792, 2), (5793, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum174 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum175 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum176 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R028.datum174 (mem028 Elkies28.K28R028.datum174 hm0) ⟨5791, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R028.datum175 (mem028 Elkies28.K28R028.datum175 hm1) ⟨5792, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R028.datum176 (mem028 Elkies28.K28R028.datum176 hm2) ⟨5793, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134605

namespace Row134606
local instance : Fact (Nat.Prime 57809) := ⟨Elkies28.K28R028.datum177.prime⟩
noncomputable def split : SplitData 57809 where
  t0 := Elkies28.K28R028.datum177.translatedRoot
  t1 := Elkies28.K28R028.datum178.translatedRoot
  t2 := Elkies28.K28R028.datum179.translatedRoot
  exponent := Elkies28.K28R028.datum177.exponent
  root0 := Elkies28.K28R028.datum177.root
  root1 := Elkies28.K28R028.datum178.root
  root2 := Elkies28.K28R028.datum179.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134606)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5794, by decide⟩ ⟨5795, by decide⟩ ⟨5796, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134606) = [(5794, 2), (5795, 2), (5796, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum177 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum178 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum179 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R028.datum177 (mem028 Elkies28.K28R028.datum177 hm0) ⟨5794, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R028.datum178 (mem028 Elkies28.K28R028.datum178 hm1) ⟨5795, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R028.datum179 (mem028 Elkies28.K28R028.datum179 hm2) ⟨5796, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134606

namespace Row134607
local instance : Fact (Nat.Prime 57847) := ⟨Elkies28.K28R028.datum182.prime⟩
noncomputable def split : SplitData 57847 where
  t0 := Elkies28.K28R028.datum182.translatedRoot
  t1 := Elkies28.K28R028.datum183.translatedRoot
  t2 := Elkies28.K28R028.datum184.translatedRoot
  exponent := Elkies28.K28R028.datum182.exponent
  root0 := Elkies28.K28R028.datum182.root
  root1 := Elkies28.K28R028.datum183.root
  root2 := Elkies28.K28R028.datum184.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134607)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5799, by decide⟩ ⟨5800, by decide⟩ ⟨5801, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134607) = [(5799, 2), (5800, 2), (5801, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum182 ∈ Elkies28.K28C028.rawData := by simp [Elkies28.K28C028.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum183 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum184 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R028.datum182 (mem028 Elkies28.K28R028.datum182 hm0) ⟨5799, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R028.datum183 (mem029 Elkies28.K28R028.datum183 hm1) ⟨5800, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R028.datum184 (mem029 Elkies28.K28R028.datum184 hm2) ⟨5801, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134607

namespace Row134608
local instance : Fact (Nat.Prime 57853) := ⟨Elkies28.K28R028.datum185.prime⟩
noncomputable def split : SplitData 57853 where
  t0 := Elkies28.K28R028.datum185.translatedRoot
  t1 := Elkies28.K28R028.datum186.translatedRoot
  t2 := Elkies28.K28R028.datum187.translatedRoot
  exponent := Elkies28.K28R028.datum185.exponent
  root0 := Elkies28.K28R028.datum185.root
  root1 := Elkies28.K28R028.datum186.root
  root2 := Elkies28.K28R028.datum187.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134608)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5802, by decide⟩ ⟨5803, by decide⟩ ⟨5804, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134608) = [(5802, 2), (5803, 2), (5804, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum185 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum186 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum187 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R028.datum185 (mem029 Elkies28.K28R028.datum185 hm0) ⟨5802, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R028.datum186 (mem029 Elkies28.K28R028.datum186 hm1) ⟨5803, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R028.datum187 (mem029 Elkies28.K28R028.datum187 hm2) ⟨5804, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134608

namespace Row134609
local instance : Fact (Nat.Prime 57899) := ⟨Elkies28.K28R028.datum188.prime⟩
noncomputable def split : SplitData 57899 where
  t0 := Elkies28.K28R028.datum188.translatedRoot
  t1 := Elkies28.K28R028.datum189.translatedRoot
  t2 := Elkies28.K28R028.datum190.translatedRoot
  exponent := Elkies28.K28R028.datum188.exponent
  root0 := Elkies28.K28R028.datum188.root
  root1 := Elkies28.K28R028.datum189.root
  root2 := Elkies28.K28R028.datum190.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134609)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5805, by decide⟩ ⟨5806, by decide⟩ ⟨5807, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134609) = [(5805, 2), (5806, 2), (5807, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum188 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum189 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum190 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R028.datum188 (mem029 Elkies28.K28R028.datum188 hm0) ⟨5805, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R028.datum189 (mem029 Elkies28.K28R028.datum189 hm1) ⟨5806, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R028.datum190 (mem029 Elkies28.K28R028.datum190 hm2) ⟨5807, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134609

namespace Row134610
local instance : Fact (Nat.Prime 57923) := ⟨Elkies28.K28R028.datum191.prime⟩
noncomputable def split : SplitData 57923 where
  t0 := Elkies28.K28R028.datum191.translatedRoot
  t1 := Elkies28.K28R028.datum192.translatedRoot
  t2 := Elkies28.K28R028.datum193.translatedRoot
  exponent := Elkies28.K28R028.datum191.exponent
  root0 := Elkies28.K28R028.datum191.root
  root1 := Elkies28.K28R028.datum192.root
  root2 := Elkies28.K28R028.datum193.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134610)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5808, by decide⟩ ⟨5809, by decide⟩ ⟨5810, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134610) = [(5808, 2), (5809, 2), (5810, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum191 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum192 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum193 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R028.datum191 (mem029 Elkies28.K28R028.datum191 hm0) ⟨5808, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R028.datum192 (mem029 Elkies28.K28R028.datum192 hm1) ⟨5809, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R028.datum193 (mem029 Elkies28.K28R028.datum193 hm2) ⟨5810, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134610

namespace Row134611
local instance : Fact (Nat.Prime 58031) := ⟨Elkies28.K28R028.datum196.prime⟩
noncomputable def split : SplitData 58031 where
  t0 := Elkies28.K28R028.datum196.translatedRoot
  t1 := Elkies28.K28R028.datum197.translatedRoot
  t2 := Elkies28.K28R028.datum198.translatedRoot
  exponent := Elkies28.K28R028.datum196.exponent
  root0 := Elkies28.K28R028.datum196.root
  root1 := Elkies28.K28R028.datum197.root
  root2 := Elkies28.K28R028.datum198.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134611)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5813, by decide⟩ ⟨5814, by decide⟩ ⟨5815, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134611) = [(5813, 2), (5814, 2), (5815, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum196 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum197 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum198 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R028.datum196 (mem029 Elkies28.K28R028.datum196 hm0) ⟨5813, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R028.datum197 (mem029 Elkies28.K28R028.datum197 hm1) ⟨5814, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R028.datum198 (mem029 Elkies28.K28R028.datum198 hm2) ⟨5815, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134611

namespace Row134612
local instance : Fact (Nat.Prime 58271) := ⟨Elkies28.K28R029.datum014.prime⟩
noncomputable def split : SplitData 58271 where
  t0 := Elkies28.K28R029.datum014.translatedRoot
  t1 := Elkies28.K28R029.datum015.translatedRoot
  t2 := Elkies28.K28R029.datum016.translatedRoot
  exponent := Elkies28.K28R029.datum014.exponent
  root0 := Elkies28.K28R029.datum014.root
  root1 := Elkies28.K28R029.datum015.root
  root2 := Elkies28.K28R029.datum016.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134612)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5831, by decide⟩ ⟨5832, by decide⟩ ⟨5833, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134612) = [(5831, 2), (5832, 2), (5833, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum014 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum015 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum016 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R029.datum014 (mem029 Elkies28.K28R029.datum014 hm0) ⟨5831, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R029.datum015 (mem029 Elkies28.K28R029.datum015 hm1) ⟨5832, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R029.datum016 (mem029 Elkies28.K28R029.datum016 hm2) ⟨5833, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134612

namespace Row134613
local instance : Fact (Nat.Prime 58369) := ⟨Elkies28.K28R029.datum019.prime⟩
noncomputable def split : SplitData 58369 where
  t0 := Elkies28.K28R029.datum019.translatedRoot
  t1 := Elkies28.K28R029.datum020.translatedRoot
  t2 := Elkies28.K28R029.datum021.translatedRoot
  exponent := Elkies28.K28R029.datum019.exponent
  root0 := Elkies28.K28R029.datum019.root
  root1 := Elkies28.K28R029.datum020.root
  root2 := Elkies28.K28R029.datum021.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134613)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5836, by decide⟩ ⟨5837, by decide⟩ ⟨5838, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134613) = [(5836, 2), (5837, 2), (5838, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum019 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum020 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum021 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R029.datum019 (mem029 Elkies28.K28R029.datum019 hm0) ⟨5836, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R029.datum020 (mem029 Elkies28.K28R029.datum020 hm1) ⟨5837, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R029.datum021 (mem029 Elkies28.K28R029.datum021 hm2) ⟨5838, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134613

namespace Row134614
local instance : Fact (Nat.Prime 58393) := ⟨Elkies28.K28R029.datum023.prime⟩
noncomputable def split : SplitData 58393 where
  t0 := Elkies28.K28R029.datum023.translatedRoot
  t1 := Elkies28.K28R029.datum024.translatedRoot
  t2 := Elkies28.K28R029.datum025.translatedRoot
  exponent := Elkies28.K28R029.datum023.exponent
  root0 := Elkies28.K28R029.datum023.root
  root1 := Elkies28.K28R029.datum024.root
  root2 := Elkies28.K28R029.datum025.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134614)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5840, by decide⟩ ⟨5841, by decide⟩ ⟨5842, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134614) = [(5840, 2), (5841, 2), (5842, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum023 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum024 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum025 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R029.datum023 (mem029 Elkies28.K28R029.datum023 hm0) ⟨5840, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R029.datum024 (mem029 Elkies28.K28R029.datum024 hm1) ⟨5841, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R029.datum025 (mem029 Elkies28.K28R029.datum025 hm2) ⟨5842, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134614

namespace Row134615
local instance : Fact (Nat.Prime 58481) := ⟨Elkies28.K28R029.datum031.prime⟩
noncomputable def split : SplitData 58481 where
  t0 := Elkies28.K28R029.datum031.translatedRoot
  t1 := Elkies28.K28R029.datum032.translatedRoot
  t2 := Elkies28.K28R029.datum033.translatedRoot
  exponent := Elkies28.K28R029.datum031.exponent
  root0 := Elkies28.K28R029.datum031.root
  root1 := Elkies28.K28R029.datum032.root
  root2 := Elkies28.K28R029.datum033.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134615)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5848, by decide⟩ ⟨5849, by decide⟩ ⟨5850, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134615) = [(5848, 2), (5849, 2), (5850, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum031 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum032 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum033 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R029.datum031 (mem029 Elkies28.K28R029.datum031 hm0) ⟨5848, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R029.datum032 (mem029 Elkies28.K28R029.datum032 hm1) ⟨5849, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R029.datum033 (mem029 Elkies28.K28R029.datum033 hm2) ⟨5850, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134615

namespace Row134616
local instance : Fact (Nat.Prime 58511) := ⟨Elkies28.K28R029.datum034.prime⟩
noncomputable def split : SplitData 58511 where
  t0 := Elkies28.K28R029.datum034.translatedRoot
  t1 := Elkies28.K28R029.datum035.translatedRoot
  t2 := Elkies28.K28R029.datum036.translatedRoot
  exponent := Elkies28.K28R029.datum034.exponent
  root0 := Elkies28.K28R029.datum034.root
  root1 := Elkies28.K28R029.datum035.root
  root2 := Elkies28.K28R029.datum036.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134616)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5851, by decide⟩ ⟨5852, by decide⟩ ⟨5853, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134616) = [(5851, 2), (5852, 2), (5853, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum034 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum035 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum036 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R029.datum034 (mem029 Elkies28.K28R029.datum034 hm0) ⟨5851, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R029.datum035 (mem029 Elkies28.K28R029.datum035 hm1) ⟨5852, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R029.datum036 (mem029 Elkies28.K28R029.datum036 hm2) ⟨5853, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134616

namespace Row134617
local instance : Fact (Nat.Prime 58537) := ⟨Elkies28.K28R029.datum037.prime⟩
noncomputable def split : SplitData 58537 where
  t0 := Elkies28.K28R029.datum037.translatedRoot
  t1 := Elkies28.K28R029.datum038.translatedRoot
  t2 := Elkies28.K28R029.datum039.translatedRoot
  exponent := Elkies28.K28R029.datum037.exponent
  root0 := Elkies28.K28R029.datum037.root
  root1 := Elkies28.K28R029.datum038.root
  root2 := Elkies28.K28R029.datum039.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134617)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5854, by decide⟩ ⟨5855, by decide⟩ ⟨5856, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134617) = [(5854, 2), (5855, 2), (5856, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum037 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum038 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum039 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R029.datum037 (mem029 Elkies28.K28R029.datum037 hm0) ⟨5854, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R029.datum038 (mem029 Elkies28.K28R029.datum038 hm1) ⟨5855, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R029.datum039 (mem029 Elkies28.K28R029.datum039 hm2) ⟨5856, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134617

namespace Row134618
local instance : Fact (Nat.Prime 58567) := ⟨Elkies28.K28R029.datum041.prime⟩
noncomputable def split : SplitData 58567 where
  t0 := Elkies28.K28R029.datum041.translatedRoot
  t1 := Elkies28.K28R029.datum042.translatedRoot
  t2 := Elkies28.K28R029.datum043.translatedRoot
  exponent := Elkies28.K28R029.datum041.exponent
  root0 := Elkies28.K28R029.datum041.root
  root1 := Elkies28.K28R029.datum042.root
  root2 := Elkies28.K28R029.datum043.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134618)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5858, by decide⟩ ⟨5859, by decide⟩ ⟨5860, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134618) = [(5858, 2), (5859, 2), (5860, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum041 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum042 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum043 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R029.datum041 (mem029 Elkies28.K28R029.datum041 hm0) ⟨5858, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R029.datum042 (mem029 Elkies28.K28R029.datum042 hm1) ⟨5859, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R029.datum043 (mem029 Elkies28.K28R029.datum043 hm2) ⟨5860, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134618

namespace Row134619
local instance : Fact (Nat.Prime 58601) := ⟨Elkies28.K28R029.datum045.prime⟩
noncomputable def split : SplitData 58601 where
  t0 := Elkies28.K28R029.datum045.translatedRoot
  t1 := Elkies28.K28R029.datum046.translatedRoot
  t2 := Elkies28.K28R029.datum047.translatedRoot
  exponent := Elkies28.K28R029.datum045.exponent
  root0 := Elkies28.K28R029.datum045.root
  root1 := Elkies28.K28R029.datum046.root
  root2 := Elkies28.K28R029.datum047.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134619)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5862, by decide⟩ ⟨5863, by decide⟩ ⟨5864, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134619) = [(5862, 2), (5863, 2), (5864, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum045 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum046 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum047 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R029.datum045 (mem029 Elkies28.K28R029.datum045 hm0) ⟨5862, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R029.datum046 (mem029 Elkies28.K28R029.datum046 hm1) ⟨5863, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R029.datum047 (mem029 Elkies28.K28R029.datum047 hm2) ⟨5864, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134619

namespace Row134620
local instance : Fact (Nat.Prime 58657) := ⟨Elkies28.K28R029.datum051.prime⟩
noncomputable def split : SplitData 58657 where
  t0 := Elkies28.K28R029.datum051.translatedRoot
  t1 := Elkies28.K28R029.datum052.translatedRoot
  t2 := Elkies28.K28R029.datum053.translatedRoot
  exponent := Elkies28.K28R029.datum051.exponent
  root0 := Elkies28.K28R029.datum051.root
  root1 := Elkies28.K28R029.datum052.root
  root2 := Elkies28.K28R029.datum053.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134620)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5868, by decide⟩ ⟨5869, by decide⟩ ⟨5870, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134620) = [(5868, 2), (5869, 2), (5870, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum051 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum052 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum053 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R029.datum051 (mem029 Elkies28.K28R029.datum051 hm0) ⟨5868, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R029.datum052 (mem029 Elkies28.K28R029.datum052 hm1) ⟨5869, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R029.datum053 (mem029 Elkies28.K28R029.datum053 hm2) ⟨5870, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134620

namespace Row134621
local instance : Fact (Nat.Prime 58661) := ⟨Elkies28.K28R029.datum054.prime⟩
noncomputable def split : SplitData 58661 where
  t0 := Elkies28.K28R029.datum054.translatedRoot
  t1 := Elkies28.K28R029.datum055.translatedRoot
  t2 := Elkies28.K28R029.datum056.translatedRoot
  exponent := Elkies28.K28R029.datum054.exponent
  root0 := Elkies28.K28R029.datum054.root
  root1 := Elkies28.K28R029.datum055.root
  root2 := Elkies28.K28R029.datum056.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134621)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5871, by decide⟩ ⟨5872, by decide⟩ ⟨5873, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134621) = [(5871, 2), (5872, 2), (5873, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum054 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum055 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum056 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R029.datum054 (mem029 Elkies28.K28R029.datum054 hm0) ⟨5871, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R029.datum055 (mem029 Elkies28.K28R029.datum055 hm1) ⟨5872, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R029.datum056 (mem029 Elkies28.K28R029.datum056 hm2) ⟨5873, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134621

namespace Row134622
local instance : Fact (Nat.Prime 58679) := ⟨Elkies28.K28R029.datum057.prime⟩
noncomputable def split : SplitData 58679 where
  t0 := Elkies28.K28R029.datum057.translatedRoot
  t1 := Elkies28.K28R029.datum058.translatedRoot
  t2 := Elkies28.K28R029.datum059.translatedRoot
  exponent := Elkies28.K28R029.datum057.exponent
  root0 := Elkies28.K28R029.datum057.root
  root1 := Elkies28.K28R029.datum058.root
  root2 := Elkies28.K28R029.datum059.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134622)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5874, by decide⟩ ⟨5875, by decide⟩ ⟨5876, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134622) = [(5874, 2), (5875, 2), (5876, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum057 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum058 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum059 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R029.datum057 (mem029 Elkies28.K28R029.datum057 hm0) ⟨5874, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R029.datum058 (mem029 Elkies28.K28R029.datum058 hm1) ⟨5875, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R029.datum059 (mem029 Elkies28.K28R029.datum059 hm2) ⟨5876, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134622

namespace Row134623
local instance : Fact (Nat.Prime 58787) := ⟨Elkies28.K28R029.datum065.prime⟩
noncomputable def split : SplitData 58787 where
  t0 := Elkies28.K28R029.datum065.translatedRoot
  t1 := Elkies28.K28R029.datum066.translatedRoot
  t2 := Elkies28.K28R029.datum067.translatedRoot
  exponent := Elkies28.K28R029.datum065.exponent
  root0 := Elkies28.K28R029.datum065.root
  root1 := Elkies28.K28R029.datum066.root
  root2 := Elkies28.K28R029.datum067.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134623)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5882, by decide⟩ ⟨5883, by decide⟩ ⟨5884, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134623) = [(5882, 2), (5883, 2), (5884, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum065 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum066 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum067 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R029.datum065 (mem029 Elkies28.K28R029.datum065 hm0) ⟨5882, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R029.datum066 (mem029 Elkies28.K28R029.datum066 hm1) ⟨5883, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R029.datum067 (mem029 Elkies28.K28R029.datum067 hm2) ⟨5884, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134623

namespace Row134624
local instance : Fact (Nat.Prime 58907) := ⟨Elkies28.K28R029.datum070.prime⟩
noncomputable def split : SplitData 58907 where
  t0 := Elkies28.K28R029.datum070.translatedRoot
  t1 := Elkies28.K28R029.datum071.translatedRoot
  t2 := Elkies28.K28R029.datum072.translatedRoot
  exponent := Elkies28.K28R029.datum070.exponent
  root0 := Elkies28.K28R029.datum070.root
  root1 := Elkies28.K28R029.datum071.root
  root2 := Elkies28.K28R029.datum072.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134624)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5887, by decide⟩ ⟨5888, by decide⟩ ⟨5889, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134624) = [(5887, 2), (5888, 2), (5889, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum070 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum071 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum072 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R029.datum070 (mem029 Elkies28.K28R029.datum070 hm0) ⟨5887, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R029.datum071 (mem029 Elkies28.K28R029.datum071 hm1) ⟨5888, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R029.datum072 (mem029 Elkies28.K28R029.datum072 hm2) ⟨5889, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134624

namespace Row134625
local instance : Fact (Nat.Prime 58921) := ⟨Elkies28.K28R029.datum074.prime⟩
noncomputable def split : SplitData 58921 where
  t0 := Elkies28.K28R029.datum074.translatedRoot
  t1 := Elkies28.K28R029.datum075.translatedRoot
  t2 := Elkies28.K28R029.datum076.translatedRoot
  exponent := Elkies28.K28R029.datum074.exponent
  root0 := Elkies28.K28R029.datum074.root
  root1 := Elkies28.K28R029.datum075.root
  root2 := Elkies28.K28R029.datum076.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134625)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5891, by decide⟩ ⟨5892, by decide⟩ ⟨5893, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134625) = [(5891, 2), (5892, 2), (5893, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum074 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum075 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum076 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R029.datum074 (mem029 Elkies28.K28R029.datum074 hm0) ⟨5891, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R029.datum075 (mem029 Elkies28.K28R029.datum075 hm1) ⟨5892, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R029.datum076 (mem029 Elkies28.K28R029.datum076 hm2) ⟨5893, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134625

namespace Row134626
local instance : Fact (Nat.Prime 58979) := ⟨Elkies28.K28R029.datum081.prime⟩
noncomputable def split : SplitData 58979 where
  t0 := Elkies28.K28R029.datum081.translatedRoot
  t1 := Elkies28.K28R029.datum082.translatedRoot
  t2 := Elkies28.K28R029.datum083.translatedRoot
  exponent := Elkies28.K28R029.datum081.exponent
  root0 := Elkies28.K28R029.datum081.root
  root1 := Elkies28.K28R029.datum082.root
  root2 := Elkies28.K28R029.datum083.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134626)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5898, by decide⟩ ⟨5899, by decide⟩ ⟨5900, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134626) = [(5898, 2), (5899, 2), (5900, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum081 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum082 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum083 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R029.datum081 (mem029 Elkies28.K28R029.datum081 hm0) ⟨5898, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R029.datum082 (mem029 Elkies28.K28R029.datum082 hm1) ⟨5899, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R029.datum083 (mem029 Elkies28.K28R029.datum083 hm2) ⟨5900, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134626

namespace Row134627
local instance : Fact (Nat.Prime 59053) := ⟨Elkies28.K28R029.datum090.prime⟩
noncomputable def split : SplitData 59053 where
  t0 := Elkies28.K28R029.datum090.translatedRoot
  t1 := Elkies28.K28R029.datum091.translatedRoot
  t2 := Elkies28.K28R029.datum092.translatedRoot
  exponent := Elkies28.K28R029.datum090.exponent
  root0 := Elkies28.K28R029.datum090.root
  root1 := Elkies28.K28R029.datum091.root
  root2 := Elkies28.K28R029.datum092.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134627)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5907, by decide⟩ ⟨5908, by decide⟩ ⟨5909, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134627) = [(5907, 2), (5908, 2), (5909, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum090 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum091 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum092 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R029.datum090 (mem029 Elkies28.K28R029.datum090 hm0) ⟨5907, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R029.datum091 (mem029 Elkies28.K28R029.datum091 hm1) ⟨5908, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R029.datum092 (mem029 Elkies28.K28R029.datum092 hm2) ⟨5909, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134627

namespace Row134628
local instance : Fact (Nat.Prime 59063) := ⟨Elkies28.K28R029.datum093.prime⟩
noncomputable def split : SplitData 59063 where
  t0 := Elkies28.K28R029.datum093.translatedRoot
  t1 := Elkies28.K28R029.datum094.translatedRoot
  t2 := Elkies28.K28R029.datum095.translatedRoot
  exponent := Elkies28.K28R029.datum093.exponent
  root0 := Elkies28.K28R029.datum093.root
  root1 := Elkies28.K28R029.datum094.root
  root2 := Elkies28.K28R029.datum095.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134628)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5910, by decide⟩ ⟨5911, by decide⟩ ⟨5912, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134628) = [(5910, 2), (5911, 2), (5912, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum093 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum094 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum095 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R029.datum093 (mem029 Elkies28.K28R029.datum093 hm0) ⟨5910, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R029.datum094 (mem029 Elkies28.K28R029.datum094 hm1) ⟨5911, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R029.datum095 (mem029 Elkies28.K28R029.datum095 hm2) ⟨5912, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134628

namespace Row134629
local instance : Fact (Nat.Prime 59119) := ⟨Elkies28.K28R029.datum101.prime⟩
noncomputable def split : SplitData 59119 where
  t0 := Elkies28.K28R029.datum101.translatedRoot
  t1 := Elkies28.K28R029.datum102.translatedRoot
  t2 := Elkies28.K28R029.datum103.translatedRoot
  exponent := Elkies28.K28R029.datum101.exponent
  root0 := Elkies28.K28R029.datum101.root
  root1 := Elkies28.K28R029.datum102.root
  root2 := Elkies28.K28R029.datum103.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134629)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5918, by decide⟩ ⟨5919, by decide⟩ ⟨5920, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134629) = [(5918, 2), (5919, 2), (5920, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum101 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum102 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum103 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R029.datum101 (mem029 Elkies28.K28R029.datum101 hm0) ⟨5918, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R029.datum102 (mem029 Elkies28.K28R029.datum102 hm1) ⟨5919, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R029.datum103 (mem029 Elkies28.K28R029.datum103 hm2) ⟨5920, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134629

namespace Row134630
local instance : Fact (Nat.Prime 59341) := ⟨Elkies28.K28R029.datum114.prime⟩
noncomputable def split : SplitData 59341 where
  t0 := Elkies28.K28R029.datum114.translatedRoot
  t1 := Elkies28.K28R029.datum115.translatedRoot
  t2 := Elkies28.K28R029.datum116.translatedRoot
  exponent := Elkies28.K28R029.datum114.exponent
  root0 := Elkies28.K28R029.datum114.root
  root1 := Elkies28.K28R029.datum115.root
  root2 := Elkies28.K28R029.datum116.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134630)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5931, by decide⟩ ⟨5932, by decide⟩ ⟨5933, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134630) = [(5931, 2), (5932, 2), (5933, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum114 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum115 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum116 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R029.datum114 (mem029 Elkies28.K28R029.datum114 hm0) ⟨5931, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R029.datum115 (mem029 Elkies28.K28R029.datum115 hm1) ⟨5932, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R029.datum116 (mem029 Elkies28.K28R029.datum116 hm2) ⟨5933, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134630

namespace Row134631
local instance : Fact (Nat.Prime 59359) := ⟨Elkies28.K28R029.datum117.prime⟩
noncomputable def split : SplitData 59359 where
  t0 := Elkies28.K28R029.datum117.translatedRoot
  t1 := Elkies28.K28R029.datum118.translatedRoot
  t2 := Elkies28.K28R029.datum119.translatedRoot
  exponent := Elkies28.K28R029.datum117.exponent
  root0 := Elkies28.K28R029.datum117.root
  root1 := Elkies28.K28R029.datum118.root
  root2 := Elkies28.K28R029.datum119.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134631)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5934, by decide⟩ ⟨5935, by decide⟩ ⟨5936, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134631) = [(5934, 2), (5935, 2), (5936, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum117 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum118 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum119 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R029.datum117 (mem029 Elkies28.K28R029.datum117 hm0) ⟨5934, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R029.datum118 (mem029 Elkies28.K28R029.datum118 hm1) ⟨5935, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R029.datum119 (mem029 Elkies28.K28R029.datum119 hm2) ⟨5936, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134631

namespace Row134632
local instance : Fact (Nat.Prime 59393) := ⟨Elkies28.K28R029.datum122.prime⟩
noncomputable def split : SplitData 59393 where
  t0 := Elkies28.K28R029.datum122.translatedRoot
  t1 := Elkies28.K28R029.datum123.translatedRoot
  t2 := Elkies28.K28R029.datum124.translatedRoot
  exponent := Elkies28.K28R029.datum122.exponent
  root0 := Elkies28.K28R029.datum122.root
  root1 := Elkies28.K28R029.datum123.root
  root2 := Elkies28.K28R029.datum124.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134632)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5939, by decide⟩ ⟨5940, by decide⟩ ⟨5941, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134632) = [(5939, 2), (5940, 2), (5941, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum122 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum123 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum124 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R029.datum122 (mem029 Elkies28.K28R029.datum122 hm0) ⟨5939, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R029.datum123 (mem029 Elkies28.K28R029.datum123 hm1) ⟨5940, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R029.datum124 (mem029 Elkies28.K28R029.datum124 hm2) ⟨5941, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134632

namespace Row134633
local instance : Fact (Nat.Prime 59611) := ⟨Elkies28.K28R029.datum136.prime⟩
noncomputable def split : SplitData 59611 where
  t0 := Elkies28.K28R029.datum136.translatedRoot
  t1 := Elkies28.K28R029.datum137.translatedRoot
  t2 := Elkies28.K28R029.datum138.translatedRoot
  exponent := Elkies28.K28R029.datum136.exponent
  root0 := Elkies28.K28R029.datum136.root
  root1 := Elkies28.K28R029.datum137.root
  root2 := Elkies28.K28R029.datum138.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134633)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5953, by decide⟩ ⟨5954, by decide⟩ ⟨5955, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134633) = [(5953, 2), (5954, 2), (5955, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum136 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum137 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum138 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R029.datum136 (mem029 Elkies28.K28R029.datum136 hm0) ⟨5953, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R029.datum137 (mem029 Elkies28.K28R029.datum137 hm1) ⟨5954, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R029.datum138 (mem029 Elkies28.K28R029.datum138 hm2) ⟨5955, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134633

namespace Row134634
local instance : Fact (Nat.Prime 59617) := ⟨Elkies28.K28R029.datum139.prime⟩
noncomputable def split : SplitData 59617 where
  t0 := Elkies28.K28R029.datum139.translatedRoot
  t1 := Elkies28.K28R029.datum140.translatedRoot
  t2 := Elkies28.K28R029.datum141.translatedRoot
  exponent := Elkies28.K28R029.datum139.exponent
  root0 := Elkies28.K28R029.datum139.root
  root1 := Elkies28.K28R029.datum140.root
  root2 := Elkies28.K28R029.datum141.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134634)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5956, by decide⟩ ⟨5957, by decide⟩ ⟨5958, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134634) = [(5956, 2), (5957, 2), (5958, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum139 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum140 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum141 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R029.datum139 (mem029 Elkies28.K28R029.datum139 hm0) ⟨5956, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R029.datum140 (mem029 Elkies28.K28R029.datum140 hm1) ⟨5957, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R029.datum141 (mem029 Elkies28.K28R029.datum141 hm2) ⟨5958, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134634

namespace Row134635
local instance : Fact (Nat.Prime 59629) := ⟨Elkies28.K28R029.datum144.prime⟩
noncomputable def split : SplitData 59629 where
  t0 := Elkies28.K28R029.datum144.translatedRoot
  t1 := Elkies28.K28R029.datum145.translatedRoot
  t2 := Elkies28.K28R029.datum146.translatedRoot
  exponent := Elkies28.K28R029.datum144.exponent
  root0 := Elkies28.K28R029.datum144.root
  root1 := Elkies28.K28R029.datum145.root
  root2 := Elkies28.K28R029.datum146.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134635)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5961, by decide⟩ ⟨5962, by decide⟩ ⟨5963, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134635) = [(5961, 2), (5962, 2), (5963, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum144 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum145 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum146 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R029.datum144 (mem029 Elkies28.K28R029.datum144 hm0) ⟨5961, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R029.datum145 (mem029 Elkies28.K28R029.datum145 hm1) ⟨5962, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R029.datum146 (mem029 Elkies28.K28R029.datum146 hm2) ⟨5963, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134635

namespace Row134636
local instance : Fact (Nat.Prime 59669) := ⟨Elkies28.K28R029.datum148.prime⟩
noncomputable def split : SplitData 59669 where
  t0 := Elkies28.K28R029.datum148.translatedRoot
  t1 := Elkies28.K28R029.datum149.translatedRoot
  t2 := Elkies28.K28R029.datum150.translatedRoot
  exponent := Elkies28.K28R029.datum148.exponent
  root0 := Elkies28.K28R029.datum148.root
  root1 := Elkies28.K28R029.datum149.root
  root2 := Elkies28.K28R029.datum150.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134636)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5965, by decide⟩ ⟨5966, by decide⟩ ⟨5967, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134636) = [(5965, 2), (5966, 2), (5967, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum148 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum149 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum150 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R029.datum148 (mem029 Elkies28.K28R029.datum148 hm0) ⟨5965, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R029.datum149 (mem029 Elkies28.K28R029.datum149 hm1) ⟨5966, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R029.datum150 (mem029 Elkies28.K28R029.datum150 hm2) ⟨5967, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134636

namespace Row134637
local instance : Fact (Nat.Prime 59729) := ⟨Elkies28.K28R029.datum155.prime⟩
noncomputable def split : SplitData 59729 where
  t0 := Elkies28.K28R029.datum155.translatedRoot
  t1 := Elkies28.K28R029.datum156.translatedRoot
  t2 := Elkies28.K28R029.datum157.translatedRoot
  exponent := Elkies28.K28R029.datum155.exponent
  root0 := Elkies28.K28R029.datum155.root
  root1 := Elkies28.K28R029.datum156.root
  root2 := Elkies28.K28R029.datum157.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134637)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5972, by decide⟩ ⟨5973, by decide⟩ ⟨5974, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134637) = [(5972, 2), (5973, 2), (5974, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum155 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum156 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum157 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R029.datum155 (mem029 Elkies28.K28R029.datum155 hm0) ⟨5972, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R029.datum156 (mem029 Elkies28.K28R029.datum156 hm1) ⟨5973, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R029.datum157 (mem029 Elkies28.K28R029.datum157 hm2) ⟨5974, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134637

namespace Row134638
local instance : Fact (Nat.Prime 59887) := ⟨Elkies28.K28R029.datum167.prime⟩
noncomputable def split : SplitData 59887 where
  t0 := Elkies28.K28R029.datum167.translatedRoot
  t1 := Elkies28.K28R029.datum168.translatedRoot
  t2 := Elkies28.K28R029.datum169.translatedRoot
  exponent := Elkies28.K28R029.datum167.exponent
  root0 := Elkies28.K28R029.datum167.root
  root1 := Elkies28.K28R029.datum168.root
  root2 := Elkies28.K28R029.datum169.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134638)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5984, by decide⟩ ⟨5985, by decide⟩ ⟨5986, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134638) = [(5984, 2), (5985, 2), (5986, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum167 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum168 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum169 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R029.datum167 (mem029 Elkies28.K28R029.datum167 hm0) ⟨5984, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R029.datum168 (mem029 Elkies28.K28R029.datum168 hm1) ⟨5985, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R029.datum169 (mem029 Elkies28.K28R029.datum169 hm2) ⟨5986, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134638

namespace Row134639
local instance : Fact (Nat.Prime 59921) := ⟨Elkies28.K28R029.datum170.prime⟩
noncomputable def split : SplitData 59921 where
  t0 := Elkies28.K28R029.datum170.translatedRoot
  t1 := Elkies28.K28R029.datum171.translatedRoot
  t2 := Elkies28.K28R029.datum172.translatedRoot
  exponent := Elkies28.K28R029.datum170.exponent
  root0 := Elkies28.K28R029.datum170.root
  root1 := Elkies28.K28R029.datum171.root
  root2 := Elkies28.K28R029.datum172.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134639)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5987, by decide⟩ ⟨5988, by decide⟩ ⟨5989, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134639) = [(5987, 2), (5988, 2), (5989, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum170 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum171 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum172 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R029.datum170 (mem029 Elkies28.K28R029.datum170 hm0) ⟨5987, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R029.datum171 (mem029 Elkies28.K28R029.datum171 hm1) ⟨5988, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R029.datum172 (mem029 Elkies28.K28R029.datum172 hm2) ⟨5989, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134639

namespace Row134640
local instance : Fact (Nat.Prime 60029) := ⟨Elkies28.K28R029.datum181.prime⟩
noncomputable def split : SplitData 60029 where
  t0 := Elkies28.K28R029.datum181.translatedRoot
  t1 := Elkies28.K28R029.datum182.translatedRoot
  t2 := Elkies28.K28R029.datum183.translatedRoot
  exponent := Elkies28.K28R029.datum181.exponent
  root0 := Elkies28.K28R029.datum181.root
  root1 := Elkies28.K28R029.datum182.root
  root2 := Elkies28.K28R029.datum183.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134640)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5998, by decide⟩ ⟨5999, by decide⟩ ⟨6000, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134640) = [(5998, 2), (5999, 2), (6000, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum181 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum182 ∈ Elkies28.K28C029.rawData := by simp [Elkies28.K28C029.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum183 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R029.datum181 (mem029 Elkies28.K28R029.datum181 hm0) ⟨5998, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R029.datum182 (mem029 Elkies28.K28R029.datum182 hm1) ⟨5999, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R029.datum183 (mem030 Elkies28.K28R029.datum183 hm2) ⟨6000, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134640

namespace Row134641
local instance : Fact (Nat.Prime 60101) := ⟨Elkies28.K28R029.datum186.prime⟩
noncomputable def split : SplitData 60101 where
  t0 := Elkies28.K28R029.datum186.translatedRoot
  t1 := Elkies28.K28R029.datum187.translatedRoot
  t2 := Elkies28.K28R029.datum188.translatedRoot
  exponent := Elkies28.K28R029.datum186.exponent
  root0 := Elkies28.K28R029.datum186.root
  root1 := Elkies28.K28R029.datum187.root
  root2 := Elkies28.K28R029.datum188.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134641)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6003, by decide⟩ ⟨6004, by decide⟩ ⟨6005, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134641) = [(6003, 2), (6004, 2), (6005, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum186 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum187 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum188 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R029.datum186 (mem030 Elkies28.K28R029.datum186 hm0) ⟨6003, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R029.datum187 (mem030 Elkies28.K28R029.datum187 hm1) ⟨6004, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R029.datum188 (mem030 Elkies28.K28R029.datum188 hm2) ⟨6005, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134641

namespace Row134642
local instance : Fact (Nat.Prime 60259) := ⟨Elkies28.K28R029.datum198.prime⟩
noncomputable def split : SplitData 60259 where
  t0 := Elkies28.K28R029.datum198.translatedRoot
  t1 := Elkies28.K28R029.datum199.translatedRoot
  t2 := Elkies28.K28R030.datum000.translatedRoot
  exponent := Elkies28.K28R029.datum198.exponent
  root0 := Elkies28.K28R029.datum198.root
  root1 := Elkies28.K28R029.datum199.root
  root2 := Elkies28.K28R030.datum000.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134642)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6015, by decide⟩ ⟨6016, by decide⟩ ⟨6017, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134642) = [(6015, 2), (6016, 2), (6017, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum198 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum199 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum000 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R029.datum198 (mem030 Elkies28.K28R029.datum198 hm0) ⟨6015, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R029.datum199 (mem030 Elkies28.K28R029.datum199 hm1) ⟨6016, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R030.datum000 (mem030 Elkies28.K28R030.datum000 hm2) ⟨6017, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134642

namespace Row134643
local instance : Fact (Nat.Prime 60509) := ⟨Elkies28.K28R030.datum016.prime⟩
noncomputable def split : SplitData 60509 where
  t0 := Elkies28.K28R030.datum016.translatedRoot
  t1 := Elkies28.K28R030.datum017.translatedRoot
  t2 := Elkies28.K28R030.datum018.translatedRoot
  exponent := Elkies28.K28R030.datum016.exponent
  root0 := Elkies28.K28R030.datum016.root
  root1 := Elkies28.K28R030.datum017.root
  root2 := Elkies28.K28R030.datum018.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134643)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6033, by decide⟩ ⟨6034, by decide⟩ ⟨6035, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134643) = [(6033, 2), (6034, 2), (6035, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum016 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum017 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum018 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R030.datum016 (mem030 Elkies28.K28R030.datum016 hm0) ⟨6033, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R030.datum017 (mem030 Elkies28.K28R030.datum017 hm1) ⟨6034, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R030.datum018 (mem030 Elkies28.K28R030.datum018 hm2) ⟨6035, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134643

namespace Row134644
local instance : Fact (Nat.Prime 60589) := ⟨Elkies28.K28R030.datum022.prime⟩
noncomputable def split : SplitData 60589 where
  t0 := Elkies28.K28R030.datum022.translatedRoot
  t1 := Elkies28.K28R030.datum023.translatedRoot
  t2 := Elkies28.K28R030.datum024.translatedRoot
  exponent := Elkies28.K28R030.datum022.exponent
  root0 := Elkies28.K28R030.datum022.root
  root1 := Elkies28.K28R030.datum023.root
  root2 := Elkies28.K28R030.datum024.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134644)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6039, by decide⟩ ⟨6040, by decide⟩ ⟨6041, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134644) = [(6039, 2), (6040, 2), (6041, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum022 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum023 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum024 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R030.datum022 (mem030 Elkies28.K28R030.datum022 hm0) ⟨6039, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R030.datum023 (mem030 Elkies28.K28R030.datum023 hm1) ⟨6040, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R030.datum024 (mem030 Elkies28.K28R030.datum024 hm2) ⟨6041, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134644

namespace Row134645
local instance : Fact (Nat.Prime 60623) := ⟨Elkies28.K28R030.datum026.prime⟩
noncomputable def split : SplitData 60623 where
  t0 := Elkies28.K28R030.datum026.translatedRoot
  t1 := Elkies28.K28R030.datum027.translatedRoot
  t2 := Elkies28.K28R030.datum028.translatedRoot
  exponent := Elkies28.K28R030.datum026.exponent
  root0 := Elkies28.K28R030.datum026.root
  root1 := Elkies28.K28R030.datum027.root
  root2 := Elkies28.K28R030.datum028.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134645)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6043, by decide⟩ ⟨6044, by decide⟩ ⟨6045, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134645) = [(6043, 2), (6044, 2), (6045, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum026 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum027 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum028 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R030.datum026 (mem030 Elkies28.K28R030.datum026 hm0) ⟨6043, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R030.datum027 (mem030 Elkies28.K28R030.datum027 hm1) ⟨6044, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R030.datum028 (mem030 Elkies28.K28R030.datum028 hm2) ⟨6045, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134645

namespace Row134646
local instance : Fact (Nat.Prime 60647) := ⟨Elkies28.K28R030.datum030.prime⟩
noncomputable def split : SplitData 60647 where
  t0 := Elkies28.K28R030.datum030.translatedRoot
  t1 := Elkies28.K28R030.datum031.translatedRoot
  t2 := Elkies28.K28R030.datum032.translatedRoot
  exponent := Elkies28.K28R030.datum030.exponent
  root0 := Elkies28.K28R030.datum030.root
  root1 := Elkies28.K28R030.datum031.root
  root2 := Elkies28.K28R030.datum032.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134646)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6047, by decide⟩ ⟨6048, by decide⟩ ⟨6049, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134646) = [(6047, 2), (6048, 2), (6049, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum030 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum031 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum032 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R030.datum030 (mem030 Elkies28.K28R030.datum030 hm0) ⟨6047, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R030.datum031 (mem030 Elkies28.K28R030.datum031 hm1) ⟨6048, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R030.datum032 (mem030 Elkies28.K28R030.datum032 hm2) ⟨6049, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134646

namespace Row134647
local instance : Fact (Nat.Prime 60649) := ⟨Elkies28.K28R030.datum033.prime⟩
noncomputable def split : SplitData 60649 where
  t0 := Elkies28.K28R030.datum033.translatedRoot
  t1 := Elkies28.K28R030.datum034.translatedRoot
  t2 := Elkies28.K28R030.datum035.translatedRoot
  exponent := Elkies28.K28R030.datum033.exponent
  root0 := Elkies28.K28R030.datum033.root
  root1 := Elkies28.K28R030.datum034.root
  root2 := Elkies28.K28R030.datum035.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134647)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6050, by decide⟩ ⟨6051, by decide⟩ ⟨6052, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134647) = [(6050, 2), (6051, 2), (6052, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum033 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum034 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum035 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R030.datum033 (mem030 Elkies28.K28R030.datum033 hm0) ⟨6050, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R030.datum034 (mem030 Elkies28.K28R030.datum034 hm1) ⟨6051, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R030.datum035 (mem030 Elkies28.K28R030.datum035 hm2) ⟨6052, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134647

def part000 : List (Fin 149155) := [rowFin 134548, rowFin 134549, rowFin 134550, rowFin 134551, rowFin 134552, rowFin 134553, rowFin 134554, rowFin 134555, rowFin 134556, rowFin 134557]

def part001 : List (Fin 149155) := [rowFin 134558, rowFin 134559, rowFin 134560, rowFin 134561, rowFin 134562, rowFin 134563, rowFin 134564, rowFin 134565, rowFin 134566, rowFin 134567]

def part002 : List (Fin 149155) := [rowFin 134568, rowFin 134569, rowFin 134570, rowFin 134571, rowFin 134572, rowFin 134573, rowFin 134574, rowFin 134575, rowFin 134576, rowFin 134577]

def part003 : List (Fin 149155) := [rowFin 134578, rowFin 134579, rowFin 134580, rowFin 134581, rowFin 134582, rowFin 134583, rowFin 134584, rowFin 134585, rowFin 134586, rowFin 134587]

def part004 : List (Fin 149155) := [rowFin 134588, rowFin 134589, rowFin 134590, rowFin 134591, rowFin 134592, rowFin 134593, rowFin 134594, rowFin 134595, rowFin 134596, rowFin 134597]

def part005 : List (Fin 149155) := [rowFin 134598, rowFin 134599, rowFin 134600, rowFin 134601, rowFin 134602, rowFin 134603, rowFin 134604, rowFin 134605, rowFin 134606, rowFin 134607]

def part006 : List (Fin 149155) := [rowFin 134608, rowFin 134609, rowFin 134610, rowFin 134611, rowFin 134612, rowFin 134613, rowFin 134614, rowFin 134615, rowFin 134616, rowFin 134617]

def part007 : List (Fin 149155) := [rowFin 134618, rowFin 134619, rowFin 134620, rowFin 134621, rowFin 134622, rowFin 134623, rowFin 134624, rowFin 134625, rowFin 134626, rowFin 134627]

def part008 : List (Fin 149155) := [rowFin 134628, rowFin 134629, rowFin 134630, rowFin 134631, rowFin 134632, rowFin 134633, rowFin 134634, rowFin 134635, rowFin 134636, rowFin 134637]

def part009 : List (Fin 149155) := [rowFin 134638, rowFin 134639, rowFin 134640, rowFin 134641, rowFin 134642, rowFin 134643, rowFin 134644, rowFin 134645, rowFin 134646, rowFin 134647]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134548.done (And.intro Row134549.done (And.intro Row134550.done (And.intro Row134551.done (And.intro Row134552.done (And.intro Row134553.done (And.intro Row134554.done (And.intro Row134555.done (And.intro Row134556.done (Row134557.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134558.done (And.intro Row134559.done (And.intro Row134560.done (And.intro Row134561.done (And.intro Row134562.done (And.intro Row134563.done (And.intro Row134564.done (And.intro Row134565.done (And.intro Row134566.done (Row134567.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134568.done (And.intro Row134569.done (And.intro Row134570.done (And.intro Row134571.done (And.intro Row134572.done (And.intro Row134573.done (And.intro Row134574.done (And.intro Row134575.done (And.intro Row134576.done (Row134577.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134578.done (And.intro Row134579.done (And.intro Row134580.done (And.intro Row134581.done (And.intro Row134582.done (And.intro Row134583.done (And.intro Row134584.done (And.intro Row134585.done (And.intro Row134586.done (Row134587.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134588.done (And.intro Row134589.done (And.intro Row134590.done (And.intro Row134591.done (And.intro Row134592.done (And.intro Row134593.done (And.intro Row134594.done (And.intro Row134595.done (And.intro Row134596.done (Row134597.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134598.done (And.intro Row134599.done (And.intro Row134600.done (And.intro Row134601.done (And.intro Row134602.done (And.intro Row134603.done (And.intro Row134604.done (And.intro Row134605.done (And.intro Row134606.done (Row134607.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134608.done (And.intro Row134609.done (And.intro Row134610.done (And.intro Row134611.done (And.intro Row134612.done (And.intro Row134613.done (And.intro Row134614.done (And.intro Row134615.done (And.intro Row134616.done (Row134617.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134618.done (And.intro Row134619.done (And.intro Row134620.done (And.intro Row134621.done (And.intro Row134622.done (And.intro Row134623.done (And.intro Row134624.done (And.intro Row134625.done (And.intro Row134626.done (Row134627.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134628.done (And.intro Row134629.done (And.intro Row134630.done (And.intro Row134631.done (And.intro Row134632.done (And.intro Row134633.done (And.intro Row134634.done (And.intro Row134635.done (And.intro Row134636.done (Row134637.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134638.done (And.intro Row134639.done (And.intro Row134640.done (And.intro Row134641.done (And.intro Row134642.done (And.intro Row134643.done (And.intro Row134644.done (And.intro Row134645.done (And.intro Row134646.done (Row134647.done)))))))))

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
end Elkies28.ScalarShards.G010
