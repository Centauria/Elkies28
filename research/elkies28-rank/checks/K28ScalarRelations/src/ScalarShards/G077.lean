import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Q070
import roots.K28Q071

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G077
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem227 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C227.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N003.rawData,
    Elkies28.K28T00N028.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))

private lemma mem228 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C228.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N003.rawData,
    Elkies28.K28T00N028.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))

private lemma mem229 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C229.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N003.rawData,
    Elkies28.K28T00N028.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))

private lemma mem230 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C230.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N003.rawData,
    Elkies28.K28T00N028.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr h))))))))))))))

namespace Row141248
local instance : Fact (Nat.Prime 553699) := ⟨Elkies28.K28Q070.datum075.prime⟩
noncomputable def split : SplitData 553699 where
  t0 := Elkies28.K28Q070.datum075.translatedRoot
  t1 := Elkies28.K28Q070.datum076.translatedRoot
  t2 := Elkies28.K28Q070.datum077.translatedRoot
  exponent := Elkies28.K28Q070.datum075.exponent
  root0 := Elkies28.K28Q070.datum075.root
  root1 := Elkies28.K28Q070.datum076.root
  root2 := Elkies28.K28Q070.datum077.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141248)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45492, by decide⟩ ⟨45493, by decide⟩ ⟨45494, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141248) = [(45492, 2), (45493, 2), (45494, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum075 ∈ Elkies28.K28C227.rawData := by simp [Elkies28.K28C227.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum076 ∈ Elkies28.K28C227.rawData := by simp [Elkies28.K28C227.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum077 ∈ Elkies28.K28C227.rawData := by simp [Elkies28.K28C227.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q070.datum075 (mem227 Elkies28.K28Q070.datum075 hm0) ⟨45492, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum076 (mem227 Elkies28.K28Q070.datum076 hm1) ⟨45493, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum077 (mem227 Elkies28.K28Q070.datum077 hm2) ⟨45494, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141248

namespace Row141249
local instance : Fact (Nat.Prime 553703) := ⟨Elkies28.K28Q070.datum078.prime⟩
noncomputable def split : SplitData 553703 where
  t0 := Elkies28.K28Q070.datum078.translatedRoot
  t1 := Elkies28.K28Q070.datum079.translatedRoot
  t2 := Elkies28.K28Q070.datum080.translatedRoot
  exponent := Elkies28.K28Q070.datum078.exponent
  root0 := Elkies28.K28Q070.datum078.root
  root1 := Elkies28.K28Q070.datum079.root
  root2 := Elkies28.K28Q070.datum080.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141249)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45495, by decide⟩ ⟨45496, by decide⟩ ⟨45497, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141249) = [(45495, 2), (45496, 2), (45497, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum078 ∈ Elkies28.K28C227.rawData := by simp [Elkies28.K28C227.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum079 ∈ Elkies28.K28C227.rawData := by simp [Elkies28.K28C227.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum080 ∈ Elkies28.K28C227.rawData := by simp [Elkies28.K28C227.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q070.datum078 (mem227 Elkies28.K28Q070.datum078 hm0) ⟨45495, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum079 (mem227 Elkies28.K28Q070.datum079 hm1) ⟨45496, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum080 (mem227 Elkies28.K28Q070.datum080 hm2) ⟨45497, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141249

namespace Row141250
local instance : Fact (Nat.Prime 553769) := ⟨Elkies28.K28Q070.datum085.prime⟩
noncomputable def split : SplitData 553769 where
  t0 := Elkies28.K28Q070.datum085.translatedRoot
  t1 := Elkies28.K28Q070.datum086.translatedRoot
  t2 := Elkies28.K28Q070.datum087.translatedRoot
  exponent := Elkies28.K28Q070.datum085.exponent
  root0 := Elkies28.K28Q070.datum085.root
  root1 := Elkies28.K28Q070.datum086.root
  root2 := Elkies28.K28Q070.datum087.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141250)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45502, by decide⟩ ⟨45503, by decide⟩ ⟨45504, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141250) = [(45502, 2), (45503, 2), (45504, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum085 ∈ Elkies28.K28C227.rawData := by simp [Elkies28.K28C227.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum086 ∈ Elkies28.K28C227.rawData := by simp [Elkies28.K28C227.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum087 ∈ Elkies28.K28C227.rawData := by simp [Elkies28.K28C227.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q070.datum085 (mem227 Elkies28.K28Q070.datum085 hm0) ⟨45502, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum086 (mem227 Elkies28.K28Q070.datum086 hm1) ⟨45503, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum087 (mem227 Elkies28.K28Q070.datum087 hm2) ⟨45504, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141250

namespace Row141251
local instance : Fact (Nat.Prime 553867) := ⟨Elkies28.K28Q070.datum089.prime⟩
noncomputable def split : SplitData 553867 where
  t0 := Elkies28.K28Q070.datum089.translatedRoot
  t1 := Elkies28.K28Q070.datum090.translatedRoot
  t2 := Elkies28.K28Q070.datum091.translatedRoot
  exponent := Elkies28.K28Q070.datum089.exponent
  root0 := Elkies28.K28Q070.datum089.root
  root1 := Elkies28.K28Q070.datum090.root
  root2 := Elkies28.K28Q070.datum091.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141251)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45506, by decide⟩ ⟨45507, by decide⟩ ⟨45508, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141251) = [(45506, 2), (45507, 2), (45508, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum089 ∈ Elkies28.K28C227.rawData := by simp [Elkies28.K28C227.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum090 ∈ Elkies28.K28C227.rawData := by simp [Elkies28.K28C227.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum091 ∈ Elkies28.K28C227.rawData := by simp [Elkies28.K28C227.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q070.datum089 (mem227 Elkies28.K28Q070.datum089 hm0) ⟨45506, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum090 (mem227 Elkies28.K28Q070.datum090 hm1) ⟨45507, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum091 (mem227 Elkies28.K28Q070.datum091 hm2) ⟨45508, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141251

namespace Row141252
local instance : Fact (Nat.Prime 554087) := ⟨Elkies28.K28Q070.datum103.prime⟩
noncomputable def split : SplitData 554087 where
  t0 := Elkies28.K28Q070.datum103.translatedRoot
  t1 := Elkies28.K28Q070.datum104.translatedRoot
  t2 := Elkies28.K28Q070.datum105.translatedRoot
  exponent := Elkies28.K28Q070.datum103.exponent
  root0 := Elkies28.K28Q070.datum103.root
  root1 := Elkies28.K28Q070.datum104.root
  root2 := Elkies28.K28Q070.datum105.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141252)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45520, by decide⟩ ⟨45521, by decide⟩ ⟨45522, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141252) = [(45520, 2), (45521, 2), (45522, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum103 ∈ Elkies28.K28C227.rawData := by simp [Elkies28.K28C227.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum104 ∈ Elkies28.K28C227.rawData := by simp [Elkies28.K28C227.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum105 ∈ Elkies28.K28C227.rawData := by simp [Elkies28.K28C227.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q070.datum103 (mem227 Elkies28.K28Q070.datum103 hm0) ⟨45520, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum104 (mem227 Elkies28.K28Q070.datum104 hm1) ⟨45521, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum105 (mem227 Elkies28.K28Q070.datum105 hm2) ⟨45522, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141252

namespace Row141253
local instance : Fact (Nat.Prime 554129) := ⟨Elkies28.K28Q070.datum108.prime⟩
noncomputable def split : SplitData 554129 where
  t0 := Elkies28.K28Q070.datum108.translatedRoot
  t1 := Elkies28.K28Q070.datum109.translatedRoot
  t2 := Elkies28.K28Q070.datum110.translatedRoot
  exponent := Elkies28.K28Q070.datum108.exponent
  root0 := Elkies28.K28Q070.datum108.root
  root1 := Elkies28.K28Q070.datum109.root
  root2 := Elkies28.K28Q070.datum110.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141253)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45525, by decide⟩ ⟨45526, by decide⟩ ⟨45527, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141253) = [(45525, 2), (45526, 2), (45527, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum108 ∈ Elkies28.K28C227.rawData := by simp [Elkies28.K28C227.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum109 ∈ Elkies28.K28C227.rawData := by simp [Elkies28.K28C227.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum110 ∈ Elkies28.K28C227.rawData := by simp [Elkies28.K28C227.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q070.datum108 (mem227 Elkies28.K28Q070.datum108 hm0) ⟨45525, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum109 (mem227 Elkies28.K28Q070.datum109 hm1) ⟨45526, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum110 (mem227 Elkies28.K28Q070.datum110 hm2) ⟨45527, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141253

namespace Row141254
local instance : Fact (Nat.Prime 554137) := ⟨Elkies28.K28Q070.datum111.prime⟩
noncomputable def split : SplitData 554137 where
  t0 := Elkies28.K28Q070.datum111.translatedRoot
  t1 := Elkies28.K28Q070.datum112.translatedRoot
  t2 := Elkies28.K28Q070.datum113.translatedRoot
  exponent := Elkies28.K28Q070.datum111.exponent
  root0 := Elkies28.K28Q070.datum111.root
  root1 := Elkies28.K28Q070.datum112.root
  root2 := Elkies28.K28Q070.datum113.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141254)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45528, by decide⟩ ⟨45529, by decide⟩ ⟨45530, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141254) = [(45528, 2), (45529, 2), (45530, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum111 ∈ Elkies28.K28C227.rawData := by simp [Elkies28.K28C227.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum112 ∈ Elkies28.K28C227.rawData := by simp [Elkies28.K28C227.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum113 ∈ Elkies28.K28C227.rawData := by simp [Elkies28.K28C227.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q070.datum111 (mem227 Elkies28.K28Q070.datum111 hm0) ⟨45528, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum112 (mem227 Elkies28.K28Q070.datum112 hm1) ⟨45529, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum113 (mem227 Elkies28.K28Q070.datum113 hm2) ⟨45530, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141254

namespace Row141255
local instance : Fact (Nat.Prime 554467) := ⟨Elkies28.K28Q070.datum130.prime⟩
noncomputable def split : SplitData 554467 where
  t0 := Elkies28.K28Q070.datum130.translatedRoot
  t1 := Elkies28.K28Q070.datum131.translatedRoot
  t2 := Elkies28.K28Q070.datum132.translatedRoot
  exponent := Elkies28.K28Q070.datum130.exponent
  root0 := Elkies28.K28Q070.datum130.root
  root1 := Elkies28.K28Q070.datum131.root
  root2 := Elkies28.K28Q070.datum132.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141255)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45547, by decide⟩ ⟨45548, by decide⟩ ⟨45549, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141255) = [(45547, 2), (45548, 2), (45549, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum130 ∈ Elkies28.K28C227.rawData := by simp [Elkies28.K28C227.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum131 ∈ Elkies28.K28C227.rawData := by simp [Elkies28.K28C227.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum132 ∈ Elkies28.K28C227.rawData := by simp [Elkies28.K28C227.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q070.datum130 (mem227 Elkies28.K28Q070.datum130 hm0) ⟨45547, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum131 (mem227 Elkies28.K28Q070.datum131 hm1) ⟨45548, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum132 (mem227 Elkies28.K28Q070.datum132 hm2) ⟨45549, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141255

namespace Row141256
local instance : Fact (Nat.Prime 554531) := ⟨Elkies28.K28Q070.datum134.prime⟩
noncomputable def split : SplitData 554531 where
  t0 := Elkies28.K28Q070.datum134.translatedRoot
  t1 := Elkies28.K28Q070.datum135.translatedRoot
  t2 := Elkies28.K28Q070.datum136.translatedRoot
  exponent := Elkies28.K28Q070.datum134.exponent
  root0 := Elkies28.K28Q070.datum134.root
  root1 := Elkies28.K28Q070.datum135.root
  root2 := Elkies28.K28Q070.datum136.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141256)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45551, by decide⟩ ⟨45552, by decide⟩ ⟨45553, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141256) = [(45551, 2), (45552, 2), (45553, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum134 ∈ Elkies28.K28C227.rawData := by simp [Elkies28.K28C227.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum135 ∈ Elkies28.K28C227.rawData := by simp [Elkies28.K28C227.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum136 ∈ Elkies28.K28C227.rawData := by simp [Elkies28.K28C227.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q070.datum134 (mem227 Elkies28.K28Q070.datum134 hm0) ⟨45551, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum135 (mem227 Elkies28.K28Q070.datum135 hm1) ⟨45552, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum136 (mem227 Elkies28.K28Q070.datum136 hm2) ⟨45553, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141256

namespace Row141257
local instance : Fact (Nat.Prime 554611) := ⟨Elkies28.K28Q070.datum140.prime⟩
noncomputable def split : SplitData 554611 where
  t0 := Elkies28.K28Q070.datum140.translatedRoot
  t1 := Elkies28.K28Q070.datum141.translatedRoot
  t2 := Elkies28.K28Q070.datum142.translatedRoot
  exponent := Elkies28.K28Q070.datum140.exponent
  root0 := Elkies28.K28Q070.datum140.root
  root1 := Elkies28.K28Q070.datum141.root
  root2 := Elkies28.K28Q070.datum142.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141257)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45557, by decide⟩ ⟨45558, by decide⟩ ⟨45559, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141257) = [(45557, 2), (45558, 2), (45559, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum140 ∈ Elkies28.K28C227.rawData := by simp [Elkies28.K28C227.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum141 ∈ Elkies28.K28C227.rawData := by simp [Elkies28.K28C227.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum142 ∈ Elkies28.K28C227.rawData := by simp [Elkies28.K28C227.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q070.datum140 (mem227 Elkies28.K28Q070.datum140 hm0) ⟨45557, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum141 (mem227 Elkies28.K28Q070.datum141 hm1) ⟨45558, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum142 (mem227 Elkies28.K28Q070.datum142 hm2) ⟨45559, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141257

namespace Row141258
local instance : Fact (Nat.Prime 554639) := ⟨Elkies28.K28Q070.datum144.prime⟩
noncomputable def split : SplitData 554639 where
  t0 := Elkies28.K28Q070.datum144.translatedRoot
  t1 := Elkies28.K28Q070.datum145.translatedRoot
  t2 := Elkies28.K28Q070.datum146.translatedRoot
  exponent := Elkies28.K28Q070.datum144.exponent
  root0 := Elkies28.K28Q070.datum144.root
  root1 := Elkies28.K28Q070.datum145.root
  root2 := Elkies28.K28Q070.datum146.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141258)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45561, by decide⟩ ⟨45562, by decide⟩ ⟨45563, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141258) = [(45561, 2), (45562, 2), (45563, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum144 ∈ Elkies28.K28C227.rawData := by simp [Elkies28.K28C227.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum145 ∈ Elkies28.K28C227.rawData := by simp [Elkies28.K28C227.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum146 ∈ Elkies28.K28C227.rawData := by simp [Elkies28.K28C227.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q070.datum144 (mem227 Elkies28.K28Q070.datum144 hm0) ⟨45561, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum145 (mem227 Elkies28.K28Q070.datum145 hm1) ⟨45562, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum146 (mem227 Elkies28.K28Q070.datum146 hm2) ⟨45563, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141258

namespace Row141259
local instance : Fact (Nat.Prime 554753) := ⟨Elkies28.K28Q070.datum155.prime⟩
noncomputable def split : SplitData 554753 where
  t0 := Elkies28.K28Q070.datum155.translatedRoot
  t1 := Elkies28.K28Q070.datum156.translatedRoot
  t2 := Elkies28.K28Q070.datum157.translatedRoot
  exponent := Elkies28.K28Q070.datum155.exponent
  root0 := Elkies28.K28Q070.datum155.root
  root1 := Elkies28.K28Q070.datum156.root
  root2 := Elkies28.K28Q070.datum157.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141259)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45572, by decide⟩ ⟨45573, by decide⟩ ⟨45574, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141259) = [(45572, 2), (45573, 2), (45574, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum155 ∈ Elkies28.K28C227.rawData := by simp [Elkies28.K28C227.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum156 ∈ Elkies28.K28C227.rawData := by simp [Elkies28.K28C227.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum157 ∈ Elkies28.K28C227.rawData := by simp [Elkies28.K28C227.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q070.datum155 (mem227 Elkies28.K28Q070.datum155 hm0) ⟨45572, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum156 (mem227 Elkies28.K28Q070.datum156 hm1) ⟨45573, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum157 (mem227 Elkies28.K28Q070.datum157 hm2) ⟨45574, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141259

namespace Row141260
local instance : Fact (Nat.Prime 554767) := ⟨Elkies28.K28Q070.datum159.prime⟩
noncomputable def split : SplitData 554767 where
  t0 := Elkies28.K28Q070.datum159.translatedRoot
  t1 := Elkies28.K28Q070.datum160.translatedRoot
  t2 := Elkies28.K28Q070.datum161.translatedRoot
  exponent := Elkies28.K28Q070.datum159.exponent
  root0 := Elkies28.K28Q070.datum159.root
  root1 := Elkies28.K28Q070.datum160.root
  root2 := Elkies28.K28Q070.datum161.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141260)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45576, by decide⟩ ⟨45577, by decide⟩ ⟨45578, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141260) = [(45576, 2), (45577, 2), (45578, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum159 ∈ Elkies28.K28C227.rawData := by simp [Elkies28.K28C227.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum160 ∈ Elkies28.K28C227.rawData := by simp [Elkies28.K28C227.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum161 ∈ Elkies28.K28C227.rawData := by simp [Elkies28.K28C227.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q070.datum159 (mem227 Elkies28.K28Q070.datum159 hm0) ⟨45576, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum160 (mem227 Elkies28.K28Q070.datum160 hm1) ⟨45577, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum161 (mem227 Elkies28.K28Q070.datum161 hm2) ⟨45578, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141260

namespace Row141261
local instance : Fact (Nat.Prime 554789) := ⟨Elkies28.K28Q070.datum163.prime⟩
noncomputable def split : SplitData 554789 where
  t0 := Elkies28.K28Q070.datum163.translatedRoot
  t1 := Elkies28.K28Q070.datum164.translatedRoot
  t2 := Elkies28.K28Q070.datum165.translatedRoot
  exponent := Elkies28.K28Q070.datum163.exponent
  root0 := Elkies28.K28Q070.datum163.root
  root1 := Elkies28.K28Q070.datum164.root
  root2 := Elkies28.K28Q070.datum165.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141261)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45580, by decide⟩ ⟨45581, by decide⟩ ⟨45582, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141261) = [(45580, 2), (45581, 2), (45582, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum163 ∈ Elkies28.K28C227.rawData := by simp [Elkies28.K28C227.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum164 ∈ Elkies28.K28C227.rawData := by simp [Elkies28.K28C227.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum165 ∈ Elkies28.K28C227.rawData := by simp [Elkies28.K28C227.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q070.datum163 (mem227 Elkies28.K28Q070.datum163 hm0) ⟨45580, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum164 (mem227 Elkies28.K28Q070.datum164 hm1) ⟨45581, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum165 (mem227 Elkies28.K28Q070.datum165 hm2) ⟨45582, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141261

namespace Row141262
local instance : Fact (Nat.Prime 555119) := ⟨Elkies28.K28Q070.datum185.prime⟩
noncomputable def split : SplitData 555119 where
  t0 := Elkies28.K28Q070.datum185.translatedRoot
  t1 := Elkies28.K28Q070.datum186.translatedRoot
  t2 := Elkies28.K28Q070.datum187.translatedRoot
  exponent := Elkies28.K28Q070.datum185.exponent
  root0 := Elkies28.K28Q070.datum185.root
  root1 := Elkies28.K28Q070.datum186.root
  root2 := Elkies28.K28Q070.datum187.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141262)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45602, by decide⟩ ⟨45603, by decide⟩ ⟨45604, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141262) = [(45602, 2), (45603, 2), (45604, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum185 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum186 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum187 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q070.datum185 (mem228 Elkies28.K28Q070.datum185 hm0) ⟨45602, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum186 (mem228 Elkies28.K28Q070.datum186 hm1) ⟨45603, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum187 (mem228 Elkies28.K28Q070.datum187 hm2) ⟨45604, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141262

namespace Row141263
local instance : Fact (Nat.Prime 555167) := ⟨Elkies28.K28Q070.datum188.prime⟩
noncomputable def split : SplitData 555167 where
  t0 := Elkies28.K28Q070.datum188.translatedRoot
  t1 := Elkies28.K28Q070.datum189.translatedRoot
  t2 := Elkies28.K28Q070.datum190.translatedRoot
  exponent := Elkies28.K28Q070.datum188.exponent
  root0 := Elkies28.K28Q070.datum188.root
  root1 := Elkies28.K28Q070.datum189.root
  root2 := Elkies28.K28Q070.datum190.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141263)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45605, by decide⟩ ⟨45606, by decide⟩ ⟨45607, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141263) = [(45605, 2), (45606, 2), (45607, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum188 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum189 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum190 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q070.datum188 (mem228 Elkies28.K28Q070.datum188 hm0) ⟨45605, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum189 (mem228 Elkies28.K28Q070.datum189 hm1) ⟨45606, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum190 (mem228 Elkies28.K28Q070.datum190 hm2) ⟨45607, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141263

namespace Row141264
local instance : Fact (Nat.Prime 555391) := ⟨Elkies28.K28Q070.datum201.prime⟩
noncomputable def split : SplitData 555391 where
  t0 := Elkies28.K28Q070.datum201.translatedRoot
  t1 := Elkies28.K28Q070.datum202.translatedRoot
  t2 := Elkies28.K28Q070.datum203.translatedRoot
  exponent := Elkies28.K28Q070.datum201.exponent
  root0 := Elkies28.K28Q070.datum201.root
  root1 := Elkies28.K28Q070.datum202.root
  root2 := Elkies28.K28Q070.datum203.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141264)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45618, by decide⟩ ⟨45619, by decide⟩ ⟨45620, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141264) = [(45618, 2), (45619, 2), (45620, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum201 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum202 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum203 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q070.datum201 (mem228 Elkies28.K28Q070.datum201 hm0) ⟨45618, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum202 (mem228 Elkies28.K28Q070.datum202 hm1) ⟨45619, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum203 (mem228 Elkies28.K28Q070.datum203 hm2) ⟨45620, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141264

namespace Row141265
local instance : Fact (Nat.Prime 555461) := ⟨Elkies28.K28Q070.datum205.prime⟩
noncomputable def split : SplitData 555461 where
  t0 := Elkies28.K28Q070.datum205.translatedRoot
  t1 := Elkies28.K28Q070.datum206.translatedRoot
  t2 := Elkies28.K28Q070.datum207.translatedRoot
  exponent := Elkies28.K28Q070.datum205.exponent
  root0 := Elkies28.K28Q070.datum205.root
  root1 := Elkies28.K28Q070.datum206.root
  root2 := Elkies28.K28Q070.datum207.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141265)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45622, by decide⟩ ⟨45623, by decide⟩ ⟨45624, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141265) = [(45622, 2), (45623, 2), (45624, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum205 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum206 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum207 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q070.datum205 (mem228 Elkies28.K28Q070.datum205 hm0) ⟨45622, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum206 (mem228 Elkies28.K28Q070.datum206 hm1) ⟨45623, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum207 (mem228 Elkies28.K28Q070.datum207 hm2) ⟨45624, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141265

namespace Row141266
local instance : Fact (Nat.Prime 555523) := ⟨Elkies28.K28Q070.datum209.prime⟩
noncomputable def split : SplitData 555523 where
  t0 := Elkies28.K28Q070.datum209.translatedRoot
  t1 := Elkies28.K28Q070.datum210.translatedRoot
  t2 := Elkies28.K28Q070.datum211.translatedRoot
  exponent := Elkies28.K28Q070.datum209.exponent
  root0 := Elkies28.K28Q070.datum209.root
  root1 := Elkies28.K28Q070.datum210.root
  root2 := Elkies28.K28Q070.datum211.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141266)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45626, by decide⟩ ⟨45627, by decide⟩ ⟨45628, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141266) = [(45626, 2), (45627, 2), (45628, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum209 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum210 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum211 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q070.datum209 (mem228 Elkies28.K28Q070.datum209 hm0) ⟨45626, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum210 (mem228 Elkies28.K28Q070.datum210 hm1) ⟨45627, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum211 (mem228 Elkies28.K28Q070.datum211 hm2) ⟨45628, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141266

namespace Row141267
local instance : Fact (Nat.Prime 555677) := ⟨Elkies28.K28Q070.datum217.prime⟩
noncomputable def split : SplitData 555677 where
  t0 := Elkies28.K28Q070.datum217.translatedRoot
  t1 := Elkies28.K28Q070.datum218.translatedRoot
  t2 := Elkies28.K28Q070.datum219.translatedRoot
  exponent := Elkies28.K28Q070.datum217.exponent
  root0 := Elkies28.K28Q070.datum217.root
  root1 := Elkies28.K28Q070.datum218.root
  root2 := Elkies28.K28Q070.datum219.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141267)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45634, by decide⟩ ⟨45635, by decide⟩ ⟨45636, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141267) = [(45634, 2), (45635, 2), (45636, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum217 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum218 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum219 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q070.datum217 (mem228 Elkies28.K28Q070.datum217 hm0) ⟨45634, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum218 (mem228 Elkies28.K28Q070.datum218 hm1) ⟨45635, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum219 (mem228 Elkies28.K28Q070.datum219 hm2) ⟨45636, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141267

namespace Row141268
local instance : Fact (Nat.Prime 555827) := ⟨Elkies28.K28Q070.datum225.prime⟩
noncomputable def split : SplitData 555827 where
  t0 := Elkies28.K28Q070.datum225.translatedRoot
  t1 := Elkies28.K28Q070.datum226.translatedRoot
  t2 := Elkies28.K28Q070.datum227.translatedRoot
  exponent := Elkies28.K28Q070.datum225.exponent
  root0 := Elkies28.K28Q070.datum225.root
  root1 := Elkies28.K28Q070.datum226.root
  root2 := Elkies28.K28Q070.datum227.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141268)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45642, by decide⟩ ⟨45643, by decide⟩ ⟨45644, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141268) = [(45642, 2), (45643, 2), (45644, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum225 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum226 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum227 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q070.datum225 (mem228 Elkies28.K28Q070.datum225 hm0) ⟨45642, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum226 (mem228 Elkies28.K28Q070.datum226 hm1) ⟨45643, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum227 (mem228 Elkies28.K28Q070.datum227 hm2) ⟨45644, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141268

namespace Row141269
local instance : Fact (Nat.Prime 555829) := ⟨Elkies28.K28Q070.datum228.prime⟩
noncomputable def split : SplitData 555829 where
  t0 := Elkies28.K28Q070.datum228.translatedRoot
  t1 := Elkies28.K28Q070.datum229.translatedRoot
  t2 := Elkies28.K28Q070.datum230.translatedRoot
  exponent := Elkies28.K28Q070.datum228.exponent
  root0 := Elkies28.K28Q070.datum228.root
  root1 := Elkies28.K28Q070.datum229.root
  root2 := Elkies28.K28Q070.datum230.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141269)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45645, by decide⟩ ⟨45646, by decide⟩ ⟨45647, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141269) = [(45645, 2), (45646, 2), (45647, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum228 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum229 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum230 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q070.datum228 (mem228 Elkies28.K28Q070.datum228 hm0) ⟨45645, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum229 (mem228 Elkies28.K28Q070.datum229 hm1) ⟨45646, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum230 (mem228 Elkies28.K28Q070.datum230 hm2) ⟨45647, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141269

namespace Row141270
local instance : Fact (Nat.Prime 555967) := ⟨Elkies28.K28Q070.datum235.prime⟩
noncomputable def split : SplitData 555967 where
  t0 := Elkies28.K28Q070.datum235.translatedRoot
  t1 := Elkies28.K28Q070.datum236.translatedRoot
  t2 := Elkies28.K28Q070.datum237.translatedRoot
  exponent := Elkies28.K28Q070.datum235.exponent
  root0 := Elkies28.K28Q070.datum235.root
  root1 := Elkies28.K28Q070.datum236.root
  root2 := Elkies28.K28Q070.datum237.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141270)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45652, by decide⟩ ⟨45653, by decide⟩ ⟨45654, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141270) = [(45652, 2), (45653, 2), (45654, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum235 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum236 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum237 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q070.datum235 (mem228 Elkies28.K28Q070.datum235 hm0) ⟨45652, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum236 (mem228 Elkies28.K28Q070.datum236 hm1) ⟨45653, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum237 (mem228 Elkies28.K28Q070.datum237 hm2) ⟨45654, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141270

namespace Row141271
local instance : Fact (Nat.Prime 556067) := ⟨Elkies28.K28Q070.datum239.prime⟩
noncomputable def split : SplitData 556067 where
  t0 := Elkies28.K28Q070.datum239.translatedRoot
  t1 := Elkies28.K28Q070.datum240.translatedRoot
  t2 := Elkies28.K28Q070.datum241.translatedRoot
  exponent := Elkies28.K28Q070.datum239.exponent
  root0 := Elkies28.K28Q070.datum239.root
  root1 := Elkies28.K28Q070.datum240.root
  root2 := Elkies28.K28Q070.datum241.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141271)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45656, by decide⟩ ⟨45657, by decide⟩ ⟨45658, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141271) = [(45656, 2), (45657, 2), (45658, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum239 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum240 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum241 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q070.datum239 (mem228 Elkies28.K28Q070.datum239 hm0) ⟨45656, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum240 (mem228 Elkies28.K28Q070.datum240 hm1) ⟨45657, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum241 (mem228 Elkies28.K28Q070.datum241 hm2) ⟨45658, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141271

namespace Row141272
local instance : Fact (Nat.Prime 556069) := ⟨Elkies28.K28Q070.datum242.prime⟩
noncomputable def split : SplitData 556069 where
  t0 := Elkies28.K28Q070.datum242.translatedRoot
  t1 := Elkies28.K28Q070.datum243.translatedRoot
  t2 := Elkies28.K28Q070.datum244.translatedRoot
  exponent := Elkies28.K28Q070.datum242.exponent
  root0 := Elkies28.K28Q070.datum242.root
  root1 := Elkies28.K28Q070.datum243.root
  root2 := Elkies28.K28Q070.datum244.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141272)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45659, by decide⟩ ⟨45660, by decide⟩ ⟨45661, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141272) = [(45659, 2), (45660, 2), (45661, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum242 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum243 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum244 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q070.datum242 (mem228 Elkies28.K28Q070.datum242 hm0) ⟨45659, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum243 (mem228 Elkies28.K28Q070.datum243 hm1) ⟨45660, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum244 (mem228 Elkies28.K28Q070.datum244 hm2) ⟨45661, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141272

namespace Row141273
local instance : Fact (Nat.Prime 556093) := ⟨Elkies28.K28Q070.datum245.prime⟩
noncomputable def split : SplitData 556093 where
  t0 := Elkies28.K28Q070.datum245.translatedRoot
  t1 := Elkies28.K28Q070.datum246.translatedRoot
  t2 := Elkies28.K28Q070.datum247.translatedRoot
  exponent := Elkies28.K28Q070.datum245.exponent
  root0 := Elkies28.K28Q070.datum245.root
  root1 := Elkies28.K28Q070.datum246.root
  root2 := Elkies28.K28Q070.datum247.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141273)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45662, by decide⟩ ⟨45663, by decide⟩ ⟨45664, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141273) = [(45662, 2), (45663, 2), (45664, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum245 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum246 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum247 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q070.datum245 (mem228 Elkies28.K28Q070.datum245 hm0) ⟨45662, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum246 (mem228 Elkies28.K28Q070.datum246 hm1) ⟨45663, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum247 (mem228 Elkies28.K28Q070.datum247 hm2) ⟨45664, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141273

namespace Row141274
local instance : Fact (Nat.Prime 556351) := ⟨Elkies28.K28Q070.datum260.prime⟩
noncomputable def split : SplitData 556351 where
  t0 := Elkies28.K28Q070.datum260.translatedRoot
  t1 := Elkies28.K28Q070.datum261.translatedRoot
  t2 := Elkies28.K28Q070.datum262.translatedRoot
  exponent := Elkies28.K28Q070.datum260.exponent
  root0 := Elkies28.K28Q070.datum260.root
  root1 := Elkies28.K28Q070.datum261.root
  root2 := Elkies28.K28Q070.datum262.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141274)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45677, by decide⟩ ⟨45678, by decide⟩ ⟨45679, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141274) = [(45677, 2), (45678, 2), (45679, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum260 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum261 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum262 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q070.datum260 (mem228 Elkies28.K28Q070.datum260 hm0) ⟨45677, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum261 (mem228 Elkies28.K28Q070.datum261 hm1) ⟨45678, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum262 (mem228 Elkies28.K28Q070.datum262 hm2) ⟨45679, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141274

namespace Row141275
local instance : Fact (Nat.Prime 556403) := ⟨Elkies28.K28Q070.datum264.prime⟩
noncomputable def split : SplitData 556403 where
  t0 := Elkies28.K28Q070.datum264.translatedRoot
  t1 := Elkies28.K28Q070.datum265.translatedRoot
  t2 := Elkies28.K28Q070.datum266.translatedRoot
  exponent := Elkies28.K28Q070.datum264.exponent
  root0 := Elkies28.K28Q070.datum264.root
  root1 := Elkies28.K28Q070.datum265.root
  root2 := Elkies28.K28Q070.datum266.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141275)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45681, by decide⟩ ⟨45682, by decide⟩ ⟨45683, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141275) = [(45681, 2), (45682, 2), (45683, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum264 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum265 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum266 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q070.datum264 (mem228 Elkies28.K28Q070.datum264 hm0) ⟨45681, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum265 (mem228 Elkies28.K28Q070.datum265 hm1) ⟨45682, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum266 (mem228 Elkies28.K28Q070.datum266 hm2) ⟨45683, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141275

namespace Row141276
local instance : Fact (Nat.Prime 556477) := ⟨Elkies28.K28Q070.datum269.prime⟩
noncomputable def split : SplitData 556477 where
  t0 := Elkies28.K28Q070.datum269.translatedRoot
  t1 := Elkies28.K28Q070.datum270.translatedRoot
  t2 := Elkies28.K28Q070.datum271.translatedRoot
  exponent := Elkies28.K28Q070.datum269.exponent
  root0 := Elkies28.K28Q070.datum269.root
  root1 := Elkies28.K28Q070.datum270.root
  root2 := Elkies28.K28Q070.datum271.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141276)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45686, by decide⟩ ⟨45687, by decide⟩ ⟨45688, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141276) = [(45686, 2), (45687, 2), (45688, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum269 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum270 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum271 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q070.datum269 (mem228 Elkies28.K28Q070.datum269 hm0) ⟨45686, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum270 (mem228 Elkies28.K28Q070.datum270 hm1) ⟨45687, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum271 (mem228 Elkies28.K28Q070.datum271 hm2) ⟨45688, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141276

namespace Row141277
local instance : Fact (Nat.Prime 556513) := ⟨Elkies28.K28Q070.datum273.prime⟩
noncomputable def split : SplitData 556513 where
  t0 := Elkies28.K28Q070.datum273.translatedRoot
  t1 := Elkies28.K28Q070.datum274.translatedRoot
  t2 := Elkies28.K28Q070.datum275.translatedRoot
  exponent := Elkies28.K28Q070.datum273.exponent
  root0 := Elkies28.K28Q070.datum273.root
  root1 := Elkies28.K28Q070.datum274.root
  root2 := Elkies28.K28Q070.datum275.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141277)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45690, by decide⟩ ⟨45691, by decide⟩ ⟨45692, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141277) = [(45690, 2), (45691, 2), (45692, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum273 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum274 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum275 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q070.datum273 (mem228 Elkies28.K28Q070.datum273 hm0) ⟨45690, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum274 (mem228 Elkies28.K28Q070.datum274 hm1) ⟨45691, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum275 (mem228 Elkies28.K28Q070.datum275 hm2) ⟨45692, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141277

namespace Row141278
local instance : Fact (Nat.Prime 556583) := ⟨Elkies28.K28Q070.datum277.prime⟩
noncomputable def split : SplitData 556583 where
  t0 := Elkies28.K28Q070.datum277.translatedRoot
  t1 := Elkies28.K28Q070.datum278.translatedRoot
  t2 := Elkies28.K28Q070.datum279.translatedRoot
  exponent := Elkies28.K28Q070.datum277.exponent
  root0 := Elkies28.K28Q070.datum277.root
  root1 := Elkies28.K28Q070.datum278.root
  root2 := Elkies28.K28Q070.datum279.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141278)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45694, by decide⟩ ⟨45695, by decide⟩ ⟨45696, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141278) = [(45694, 2), (45695, 2), (45696, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum277 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum278 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum279 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q070.datum277 (mem228 Elkies28.K28Q070.datum277 hm0) ⟨45694, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum278 (mem228 Elkies28.K28Q070.datum278 hm1) ⟨45695, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum279 (mem228 Elkies28.K28Q070.datum279 hm2) ⟨45696, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141278

namespace Row141279
local instance : Fact (Nat.Prime 556627) := ⟨Elkies28.K28Q070.datum283.prime⟩
noncomputable def split : SplitData 556627 where
  t0 := Elkies28.K28Q070.datum283.translatedRoot
  t1 := Elkies28.K28Q070.datum284.translatedRoot
  t2 := Elkies28.K28Q070.datum285.translatedRoot
  exponent := Elkies28.K28Q070.datum283.exponent
  root0 := Elkies28.K28Q070.datum283.root
  root1 := Elkies28.K28Q070.datum284.root
  root2 := Elkies28.K28Q070.datum285.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141279)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45700, by decide⟩ ⟨45701, by decide⟩ ⟨45702, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141279) = [(45700, 2), (45701, 2), (45702, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum283 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum284 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum285 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q070.datum283 (mem228 Elkies28.K28Q070.datum283 hm0) ⟨45700, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum284 (mem228 Elkies28.K28Q070.datum284 hm1) ⟨45701, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum285 (mem228 Elkies28.K28Q070.datum285 hm2) ⟨45702, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141279

namespace Row141280
local instance : Fact (Nat.Prime 556651) := ⟨Elkies28.K28Q070.datum287.prime⟩
noncomputable def split : SplitData 556651 where
  t0 := Elkies28.K28Q070.datum287.translatedRoot
  t1 := Elkies28.K28Q070.datum288.translatedRoot
  t2 := Elkies28.K28Q070.datum289.translatedRoot
  exponent := Elkies28.K28Q070.datum287.exponent
  root0 := Elkies28.K28Q070.datum287.root
  root1 := Elkies28.K28Q070.datum288.root
  root2 := Elkies28.K28Q070.datum289.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141280)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45704, by decide⟩ ⟨45705, by decide⟩ ⟨45706, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141280) = [(45704, 2), (45705, 2), (45706, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum287 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum288 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum289 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q070.datum287 (mem228 Elkies28.K28Q070.datum287 hm0) ⟨45704, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum288 (mem228 Elkies28.K28Q070.datum288 hm1) ⟨45705, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum289 (mem228 Elkies28.K28Q070.datum289 hm2) ⟨45706, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141280

namespace Row141281
local instance : Fact (Nat.Prime 556781) := ⟨Elkies28.K28Q070.datum297.prime⟩
noncomputable def split : SplitData 556781 where
  t0 := Elkies28.K28Q070.datum297.translatedRoot
  t1 := Elkies28.K28Q070.datum298.translatedRoot
  t2 := Elkies28.K28Q070.datum299.translatedRoot
  exponent := Elkies28.K28Q070.datum297.exponent
  root0 := Elkies28.K28Q070.datum297.root
  root1 := Elkies28.K28Q070.datum298.root
  root2 := Elkies28.K28Q070.datum299.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141281)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45714, by decide⟩ ⟨45715, by decide⟩ ⟨45716, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141281) = [(45714, 2), (45715, 2), (45716, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum297 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum298 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum299 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q070.datum297 (mem228 Elkies28.K28Q070.datum297 hm0) ⟨45714, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum298 (mem228 Elkies28.K28Q070.datum298 hm1) ⟨45715, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum299 (mem228 Elkies28.K28Q070.datum299 hm2) ⟨45716, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141281

namespace Row141282
local instance : Fact (Nat.Prime 556867) := ⟨Elkies28.K28Q070.datum305.prime⟩
noncomputable def split : SplitData 556867 where
  t0 := Elkies28.K28Q070.datum305.translatedRoot
  t1 := Elkies28.K28Q070.datum306.translatedRoot
  t2 := Elkies28.K28Q070.datum307.translatedRoot
  exponent := Elkies28.K28Q070.datum305.exponent
  root0 := Elkies28.K28Q070.datum305.root
  root1 := Elkies28.K28Q070.datum306.root
  root2 := Elkies28.K28Q070.datum307.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141282)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45722, by decide⟩ ⟨45723, by decide⟩ ⟨45724, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141282) = [(45722, 2), (45723, 2), (45724, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum305 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum306 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum307 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q070.datum305 (mem228 Elkies28.K28Q070.datum305 hm0) ⟨45722, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum306 (mem228 Elkies28.K28Q070.datum306 hm1) ⟨45723, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum307 (mem228 Elkies28.K28Q070.datum307 hm2) ⟨45724, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141282

namespace Row141283
local instance : Fact (Nat.Prime 556891) := ⟨Elkies28.K28Q070.datum308.prime⟩
noncomputable def split : SplitData 556891 where
  t0 := Elkies28.K28Q070.datum308.translatedRoot
  t1 := Elkies28.K28Q070.datum309.translatedRoot
  t2 := Elkies28.K28Q070.datum310.translatedRoot
  exponent := Elkies28.K28Q070.datum308.exponent
  root0 := Elkies28.K28Q070.datum308.root
  root1 := Elkies28.K28Q070.datum309.root
  root2 := Elkies28.K28Q070.datum310.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141283)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45725, by decide⟩ ⟨45726, by decide⟩ ⟨45727, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141283) = [(45725, 2), (45726, 2), (45727, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum308 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum309 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum310 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q070.datum308 (mem228 Elkies28.K28Q070.datum308 hm0) ⟨45725, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum309 (mem228 Elkies28.K28Q070.datum309 hm1) ⟨45726, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum310 (mem228 Elkies28.K28Q070.datum310 hm2) ⟨45727, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141283

namespace Row141284
local instance : Fact (Nat.Prime 556931) := ⟨Elkies28.K28Q070.datum311.prime⟩
noncomputable def split : SplitData 556931 where
  t0 := Elkies28.K28Q070.datum311.translatedRoot
  t1 := Elkies28.K28Q070.datum312.translatedRoot
  t2 := Elkies28.K28Q070.datum313.translatedRoot
  exponent := Elkies28.K28Q070.datum311.exponent
  root0 := Elkies28.K28Q070.datum311.root
  root1 := Elkies28.K28Q070.datum312.root
  root2 := Elkies28.K28Q070.datum313.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141284)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45728, by decide⟩ ⟨45729, by decide⟩ ⟨45730, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141284) = [(45728, 2), (45729, 2), (45730, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum311 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum312 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum313 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q070.datum311 (mem228 Elkies28.K28Q070.datum311 hm0) ⟨45728, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum312 (mem228 Elkies28.K28Q070.datum312 hm1) ⟨45729, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum313 (mem228 Elkies28.K28Q070.datum313 hm2) ⟨45730, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141284

namespace Row141285
local instance : Fact (Nat.Prime 556967) := ⟨Elkies28.K28Q070.datum317.prime⟩
noncomputable def split : SplitData 556967 where
  t0 := Elkies28.K28Q070.datum317.translatedRoot
  t1 := Elkies28.K28Q070.datum318.translatedRoot
  t2 := Elkies28.K28Q070.datum319.translatedRoot
  exponent := Elkies28.K28Q070.datum317.exponent
  root0 := Elkies28.K28Q070.datum317.root
  root1 := Elkies28.K28Q070.datum318.root
  root2 := Elkies28.K28Q070.datum319.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141285)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45734, by decide⟩ ⟨45735, by decide⟩ ⟨45736, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141285) = [(45734, 2), (45735, 2), (45736, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum317 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum318 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum319 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q070.datum317 (mem228 Elkies28.K28Q070.datum317 hm0) ⟨45734, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum318 (mem228 Elkies28.K28Q070.datum318 hm1) ⟨45735, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum319 (mem228 Elkies28.K28Q070.datum319 hm2) ⟨45736, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141285

namespace Row141286
local instance : Fact (Nat.Prime 557027) := ⟨Elkies28.K28Q070.datum324.prime⟩
noncomputable def split : SplitData 557027 where
  t0 := Elkies28.K28Q070.datum324.translatedRoot
  t1 := Elkies28.K28Q070.datum325.translatedRoot
  t2 := Elkies28.K28Q070.datum326.translatedRoot
  exponent := Elkies28.K28Q070.datum324.exponent
  root0 := Elkies28.K28Q070.datum324.root
  root1 := Elkies28.K28Q070.datum325.root
  root2 := Elkies28.K28Q070.datum326.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141286)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45741, by decide⟩ ⟨45742, by decide⟩ ⟨45743, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141286) = [(45741, 2), (45742, 2), (45743, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum324 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum325 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum326 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q070.datum324 (mem228 Elkies28.K28Q070.datum324 hm0) ⟨45741, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum325 (mem228 Elkies28.K28Q070.datum325 hm1) ⟨45742, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum326 (mem228 Elkies28.K28Q070.datum326 hm2) ⟨45743, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141286

namespace Row141287
local instance : Fact (Nat.Prime 557087) := ⟨Elkies28.K28Q070.datum331.prime⟩
noncomputable def split : SplitData 557087 where
  t0 := Elkies28.K28Q070.datum331.translatedRoot
  t1 := Elkies28.K28Q070.datum332.translatedRoot
  t2 := Elkies28.K28Q070.datum333.translatedRoot
  exponent := Elkies28.K28Q070.datum331.exponent
  root0 := Elkies28.K28Q070.datum331.root
  root1 := Elkies28.K28Q070.datum332.root
  root2 := Elkies28.K28Q070.datum333.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141287)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45748, by decide⟩ ⟨45749, by decide⟩ ⟨45750, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141287) = [(45748, 2), (45749, 2), (45750, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum331 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum332 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum333 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q070.datum331 (mem228 Elkies28.K28Q070.datum331 hm0) ⟨45748, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum332 (mem228 Elkies28.K28Q070.datum332 hm1) ⟨45749, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum333 (mem228 Elkies28.K28Q070.datum333 hm2) ⟨45750, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141287

namespace Row141288
local instance : Fact (Nat.Prime 557159) := ⟨Elkies28.K28Q070.datum336.prime⟩
noncomputable def split : SplitData 557159 where
  t0 := Elkies28.K28Q070.datum336.translatedRoot
  t1 := Elkies28.K28Q070.datum337.translatedRoot
  t2 := Elkies28.K28Q070.datum338.translatedRoot
  exponent := Elkies28.K28Q070.datum336.exponent
  root0 := Elkies28.K28Q070.datum336.root
  root1 := Elkies28.K28Q070.datum337.root
  root2 := Elkies28.K28Q070.datum338.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141288)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45753, by decide⟩ ⟨45754, by decide⟩ ⟨45755, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141288) = [(45753, 2), (45754, 2), (45755, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum336 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum337 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum338 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q070.datum336 (mem228 Elkies28.K28Q070.datum336 hm0) ⟨45753, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum337 (mem228 Elkies28.K28Q070.datum337 hm1) ⟨45754, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum338 (mem228 Elkies28.K28Q070.datum338 hm2) ⟨45755, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141288

namespace Row141289
local instance : Fact (Nat.Prime 557197) := ⟨Elkies28.K28Q070.datum339.prime⟩
noncomputable def split : SplitData 557197 where
  t0 := Elkies28.K28Q070.datum339.translatedRoot
  t1 := Elkies28.K28Q070.datum340.translatedRoot
  t2 := Elkies28.K28Q070.datum341.translatedRoot
  exponent := Elkies28.K28Q070.datum339.exponent
  root0 := Elkies28.K28Q070.datum339.root
  root1 := Elkies28.K28Q070.datum340.root
  root2 := Elkies28.K28Q070.datum341.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141289)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45756, by decide⟩ ⟨45757, by decide⟩ ⟨45758, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141289) = [(45756, 2), (45757, 2), (45758, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum339 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum340 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum341 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q070.datum339 (mem228 Elkies28.K28Q070.datum339 hm0) ⟨45756, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum340 (mem228 Elkies28.K28Q070.datum340 hm1) ⟨45757, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum341 (mem228 Elkies28.K28Q070.datum341 hm2) ⟨45758, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141289

namespace Row141290
local instance : Fact (Nat.Prime 557309) := ⟨Elkies28.K28Q070.datum348.prime⟩
noncomputable def split : SplitData 557309 where
  t0 := Elkies28.K28Q070.datum348.translatedRoot
  t1 := Elkies28.K28Q070.datum349.translatedRoot
  t2 := Elkies28.K28Q070.datum350.translatedRoot
  exponent := Elkies28.K28Q070.datum348.exponent
  root0 := Elkies28.K28Q070.datum348.root
  root1 := Elkies28.K28Q070.datum349.root
  root2 := Elkies28.K28Q070.datum350.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141290)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45765, by decide⟩ ⟨45766, by decide⟩ ⟨45767, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141290) = [(45765, 2), (45766, 2), (45767, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum348 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum349 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum350 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q070.datum348 (mem228 Elkies28.K28Q070.datum348 hm0) ⟨45765, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum349 (mem228 Elkies28.K28Q070.datum349 hm1) ⟨45766, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum350 (mem228 Elkies28.K28Q070.datum350 hm2) ⟨45767, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141290

namespace Row141291
local instance : Fact (Nat.Prime 557371) := ⟨Elkies28.K28Q070.datum353.prime⟩
noncomputable def split : SplitData 557371 where
  t0 := Elkies28.K28Q070.datum353.translatedRoot
  t1 := Elkies28.K28Q070.datum354.translatedRoot
  t2 := Elkies28.K28Q070.datum355.translatedRoot
  exponent := Elkies28.K28Q070.datum353.exponent
  root0 := Elkies28.K28Q070.datum353.root
  root1 := Elkies28.K28Q070.datum354.root
  root2 := Elkies28.K28Q070.datum355.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141291)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45770, by decide⟩ ⟨45771, by decide⟩ ⟨45772, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141291) = [(45770, 2), (45771, 2), (45772, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum353 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum354 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum355 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q070.datum353 (mem228 Elkies28.K28Q070.datum353 hm0) ⟨45770, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum354 (mem228 Elkies28.K28Q070.datum354 hm1) ⟨45771, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum355 (mem228 Elkies28.K28Q070.datum355 hm2) ⟨45772, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141291

namespace Row141292
local instance : Fact (Nat.Prime 557377) := ⟨Elkies28.K28Q070.datum356.prime⟩
noncomputable def split : SplitData 557377 where
  t0 := Elkies28.K28Q070.datum356.translatedRoot
  t1 := Elkies28.K28Q070.datum357.translatedRoot
  t2 := Elkies28.K28Q070.datum358.translatedRoot
  exponent := Elkies28.K28Q070.datum356.exponent
  root0 := Elkies28.K28Q070.datum356.root
  root1 := Elkies28.K28Q070.datum357.root
  root2 := Elkies28.K28Q070.datum358.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141292)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45773, by decide⟩ ⟨45774, by decide⟩ ⟨45775, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141292) = [(45773, 2), (45774, 2), (45775, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum356 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum357 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum358 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q070.datum356 (mem228 Elkies28.K28Q070.datum356 hm0) ⟨45773, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum357 (mem228 Elkies28.K28Q070.datum357 hm1) ⟨45774, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum358 (mem228 Elkies28.K28Q070.datum358 hm2) ⟨45775, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141292

namespace Row141293
local instance : Fact (Nat.Prime 557483) := ⟨Elkies28.K28Q070.datum361.prime⟩
noncomputable def split : SplitData 557483 where
  t0 := Elkies28.K28Q070.datum361.translatedRoot
  t1 := Elkies28.K28Q070.datum362.translatedRoot
  t2 := Elkies28.K28Q070.datum363.translatedRoot
  exponent := Elkies28.K28Q070.datum361.exponent
  root0 := Elkies28.K28Q070.datum361.root
  root1 := Elkies28.K28Q070.datum362.root
  root2 := Elkies28.K28Q070.datum363.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141293)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45778, by decide⟩ ⟨45779, by decide⟩ ⟨45780, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141293) = [(45778, 2), (45779, 2), (45780, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum361 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum362 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum363 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q070.datum361 (mem228 Elkies28.K28Q070.datum361 hm0) ⟨45778, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum362 (mem228 Elkies28.K28Q070.datum362 hm1) ⟨45779, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum363 (mem228 Elkies28.K28Q070.datum363 hm2) ⟨45780, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141293

namespace Row141294
local instance : Fact (Nat.Prime 557519) := ⟨Elkies28.K28Q070.datum365.prime⟩
noncomputable def split : SplitData 557519 where
  t0 := Elkies28.K28Q070.datum365.translatedRoot
  t1 := Elkies28.K28Q070.datum366.translatedRoot
  t2 := Elkies28.K28Q070.datum367.translatedRoot
  exponent := Elkies28.K28Q070.datum365.exponent
  root0 := Elkies28.K28Q070.datum365.root
  root1 := Elkies28.K28Q070.datum366.root
  root2 := Elkies28.K28Q070.datum367.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141294)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45782, by decide⟩ ⟨45783, by decide⟩ ⟨45784, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141294) = [(45782, 2), (45783, 2), (45784, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum365 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum366 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum367 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q070.datum365 (mem228 Elkies28.K28Q070.datum365 hm0) ⟨45782, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum366 (mem228 Elkies28.K28Q070.datum366 hm1) ⟨45783, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum367 (mem228 Elkies28.K28Q070.datum367 hm2) ⟨45784, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141294

namespace Row141295
local instance : Fact (Nat.Prime 557537) := ⟨Elkies28.K28Q070.datum369.prime⟩
noncomputable def split : SplitData 557537 where
  t0 := Elkies28.K28Q070.datum369.translatedRoot
  t1 := Elkies28.K28Q070.datum370.translatedRoot
  t2 := Elkies28.K28Q070.datum371.translatedRoot
  exponent := Elkies28.K28Q070.datum369.exponent
  root0 := Elkies28.K28Q070.datum369.root
  root1 := Elkies28.K28Q070.datum370.root
  root2 := Elkies28.K28Q070.datum371.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141295)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45786, by decide⟩ ⟨45787, by decide⟩ ⟨45788, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141295) = [(45786, 2), (45787, 2), (45788, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum369 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum370 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum371 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q070.datum369 (mem228 Elkies28.K28Q070.datum369 hm0) ⟨45786, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum370 (mem228 Elkies28.K28Q070.datum370 hm1) ⟨45787, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum371 (mem228 Elkies28.K28Q070.datum371 hm2) ⟨45788, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141295

namespace Row141296
local instance : Fact (Nat.Prime 557729) := ⟨Elkies28.K28Q070.datum379.prime⟩
noncomputable def split : SplitData 557729 where
  t0 := Elkies28.K28Q070.datum379.translatedRoot
  t1 := Elkies28.K28Q070.datum380.translatedRoot
  t2 := Elkies28.K28Q070.datum381.translatedRoot
  exponent := Elkies28.K28Q070.datum379.exponent
  root0 := Elkies28.K28Q070.datum379.root
  root1 := Elkies28.K28Q070.datum380.root
  root2 := Elkies28.K28Q070.datum381.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141296)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45796, by decide⟩ ⟨45797, by decide⟩ ⟨45798, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141296) = [(45796, 2), (45797, 2), (45798, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum379 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum380 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum381 ∈ Elkies28.K28C228.rawData := by simp [Elkies28.K28C228.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q070.datum379 (mem228 Elkies28.K28Q070.datum379 hm0) ⟨45796, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum380 (mem228 Elkies28.K28Q070.datum380 hm1) ⟨45797, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum381 (mem228 Elkies28.K28Q070.datum381 hm2) ⟨45798, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141296

namespace Row141297
local instance : Fact (Nat.Prime 557861) := ⟨Elkies28.K28Q070.datum391.prime⟩
noncomputable def split : SplitData 557861 where
  t0 := Elkies28.K28Q070.datum391.translatedRoot
  t1 := Elkies28.K28Q070.datum392.translatedRoot
  t2 := Elkies28.K28Q070.datum393.translatedRoot
  exponent := Elkies28.K28Q070.datum391.exponent
  root0 := Elkies28.K28Q070.datum391.root
  root1 := Elkies28.K28Q070.datum392.root
  root2 := Elkies28.K28Q070.datum393.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141297)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45808, by decide⟩ ⟨45809, by decide⟩ ⟨45810, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141297) = [(45808, 2), (45809, 2), (45810, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum391 ∈ Elkies28.K28C229.rawData := by simp [Elkies28.K28C229.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum392 ∈ Elkies28.K28C229.rawData := by simp [Elkies28.K28C229.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum393 ∈ Elkies28.K28C229.rawData := by simp [Elkies28.K28C229.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q070.datum391 (mem229 Elkies28.K28Q070.datum391 hm0) ⟨45808, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum392 (mem229 Elkies28.K28Q070.datum392 hm1) ⟨45809, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q070.datum393 (mem229 Elkies28.K28Q070.datum393 hm2) ⟨45810, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141297

namespace Row141298
local instance : Fact (Nat.Prime 558179) := ⟨Elkies28.K28Q071.datum006.prime⟩
noncomputable def split : SplitData 558179 where
  t0 := Elkies28.K28Q071.datum006.translatedRoot
  t1 := Elkies28.K28Q071.datum007.translatedRoot
  t2 := Elkies28.K28Q071.datum008.translatedRoot
  exponent := Elkies28.K28Q071.datum006.exponent
  root0 := Elkies28.K28Q071.datum006.root
  root1 := Elkies28.K28Q071.datum007.root
  root2 := Elkies28.K28Q071.datum008.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141298)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45823, by decide⟩ ⟨45824, by decide⟩ ⟨45825, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141298) = [(45823, 2), (45824, 2), (45825, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum006 ∈ Elkies28.K28C229.rawData := by simp [Elkies28.K28C229.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum007 ∈ Elkies28.K28C229.rawData := by simp [Elkies28.K28C229.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum008 ∈ Elkies28.K28C229.rawData := by simp [Elkies28.K28C229.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q071.datum006 (mem229 Elkies28.K28Q071.datum006 hm0) ⟨45823, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum007 (mem229 Elkies28.K28Q071.datum007 hm1) ⟨45824, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum008 (mem229 Elkies28.K28Q071.datum008 hm2) ⟨45825, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141298

namespace Row141299
local instance : Fact (Nat.Prime 558197) := ⟨Elkies28.K28Q071.datum009.prime⟩
noncomputable def split : SplitData 558197 where
  t0 := Elkies28.K28Q071.datum009.translatedRoot
  t1 := Elkies28.K28Q071.datum010.translatedRoot
  t2 := Elkies28.K28Q071.datum011.translatedRoot
  exponent := Elkies28.K28Q071.datum009.exponent
  root0 := Elkies28.K28Q071.datum009.root
  root1 := Elkies28.K28Q071.datum010.root
  root2 := Elkies28.K28Q071.datum011.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141299)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45826, by decide⟩ ⟨45827, by decide⟩ ⟨45828, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141299) = [(45826, 2), (45827, 2), (45828, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum009 ∈ Elkies28.K28C229.rawData := by simp [Elkies28.K28C229.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum010 ∈ Elkies28.K28C229.rawData := by simp [Elkies28.K28C229.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum011 ∈ Elkies28.K28C229.rawData := by simp [Elkies28.K28C229.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q071.datum009 (mem229 Elkies28.K28Q071.datum009 hm0) ⟨45826, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum010 (mem229 Elkies28.K28Q071.datum010 hm1) ⟨45827, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum011 (mem229 Elkies28.K28Q071.datum011 hm2) ⟨45828, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141299

namespace Row141300
local instance : Fact (Nat.Prime 558457) := ⟨Elkies28.K28Q071.datum018.prime⟩
noncomputable def split : SplitData 558457 where
  t0 := Elkies28.K28Q071.datum018.translatedRoot
  t1 := Elkies28.K28Q071.datum019.translatedRoot
  t2 := Elkies28.K28Q071.datum020.translatedRoot
  exponent := Elkies28.K28Q071.datum018.exponent
  root0 := Elkies28.K28Q071.datum018.root
  root1 := Elkies28.K28Q071.datum019.root
  root2 := Elkies28.K28Q071.datum020.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141300)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45835, by decide⟩ ⟨45836, by decide⟩ ⟨45837, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141300) = [(45835, 2), (45836, 2), (45837, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum018 ∈ Elkies28.K28C229.rawData := by simp [Elkies28.K28C229.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum019 ∈ Elkies28.K28C229.rawData := by simp [Elkies28.K28C229.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum020 ∈ Elkies28.K28C229.rawData := by simp [Elkies28.K28C229.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q071.datum018 (mem229 Elkies28.K28Q071.datum018 hm0) ⟨45835, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum019 (mem229 Elkies28.K28Q071.datum019 hm1) ⟨45836, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum020 (mem229 Elkies28.K28Q071.datum020 hm2) ⟨45837, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141300

namespace Row141301
local instance : Fact (Nat.Prime 558473) := ⟨Elkies28.K28Q071.datum022.prime⟩
noncomputable def split : SplitData 558473 where
  t0 := Elkies28.K28Q071.datum022.translatedRoot
  t1 := Elkies28.K28Q071.datum023.translatedRoot
  t2 := Elkies28.K28Q071.datum024.translatedRoot
  exponent := Elkies28.K28Q071.datum022.exponent
  root0 := Elkies28.K28Q071.datum022.root
  root1 := Elkies28.K28Q071.datum023.root
  root2 := Elkies28.K28Q071.datum024.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141301)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45839, by decide⟩ ⟨45840, by decide⟩ ⟨45841, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141301) = [(45839, 2), (45840, 2), (45841, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum022 ∈ Elkies28.K28C229.rawData := by simp [Elkies28.K28C229.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum023 ∈ Elkies28.K28C229.rawData := by simp [Elkies28.K28C229.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum024 ∈ Elkies28.K28C229.rawData := by simp [Elkies28.K28C229.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q071.datum022 (mem229 Elkies28.K28Q071.datum022 hm0) ⟨45839, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum023 (mem229 Elkies28.K28Q071.datum023 hm1) ⟨45840, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum024 (mem229 Elkies28.K28Q071.datum024 hm2) ⟨45841, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141301

namespace Row141302
local instance : Fact (Nat.Prime 558541) := ⟨Elkies28.K28Q071.datum032.prime⟩
noncomputable def split : SplitData 558541 where
  t0 := Elkies28.K28Q071.datum032.translatedRoot
  t1 := Elkies28.K28Q071.datum033.translatedRoot
  t2 := Elkies28.K28Q071.datum034.translatedRoot
  exponent := Elkies28.K28Q071.datum032.exponent
  root0 := Elkies28.K28Q071.datum032.root
  root1 := Elkies28.K28Q071.datum033.root
  root2 := Elkies28.K28Q071.datum034.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141302)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45849, by decide⟩ ⟨45850, by decide⟩ ⟨45851, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141302) = [(45849, 2), (45850, 2), (45851, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum032 ∈ Elkies28.K28C229.rawData := by simp [Elkies28.K28C229.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum033 ∈ Elkies28.K28C229.rawData := by simp [Elkies28.K28C229.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum034 ∈ Elkies28.K28C229.rawData := by simp [Elkies28.K28C229.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q071.datum032 (mem229 Elkies28.K28Q071.datum032 hm0) ⟨45849, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum033 (mem229 Elkies28.K28Q071.datum033 hm1) ⟨45850, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum034 (mem229 Elkies28.K28Q071.datum034 hm2) ⟨45851, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141302

namespace Row141303
local instance : Fact (Nat.Prime 558931) := ⟨Elkies28.K28Q071.datum055.prime⟩
noncomputable def split : SplitData 558931 where
  t0 := Elkies28.K28Q071.datum055.translatedRoot
  t1 := Elkies28.K28Q071.datum056.translatedRoot
  t2 := Elkies28.K28Q071.datum057.translatedRoot
  exponent := Elkies28.K28Q071.datum055.exponent
  root0 := Elkies28.K28Q071.datum055.root
  root1 := Elkies28.K28Q071.datum056.root
  root2 := Elkies28.K28Q071.datum057.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141303)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45872, by decide⟩ ⟨45873, by decide⟩ ⟨45874, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141303) = [(45872, 2), (45873, 2), (45874, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum055 ∈ Elkies28.K28C229.rawData := by simp [Elkies28.K28C229.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum056 ∈ Elkies28.K28C229.rawData := by simp [Elkies28.K28C229.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum057 ∈ Elkies28.K28C229.rawData := by simp [Elkies28.K28C229.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q071.datum055 (mem229 Elkies28.K28Q071.datum055 hm0) ⟨45872, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum056 (mem229 Elkies28.K28Q071.datum056 hm1) ⟨45873, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum057 (mem229 Elkies28.K28Q071.datum057 hm2) ⟨45874, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141303

namespace Row141304
local instance : Fact (Nat.Prime 558947) := ⟨Elkies28.K28Q071.datum058.prime⟩
noncomputable def split : SplitData 558947 where
  t0 := Elkies28.K28Q071.datum058.translatedRoot
  t1 := Elkies28.K28Q071.datum059.translatedRoot
  t2 := Elkies28.K28Q071.datum060.translatedRoot
  exponent := Elkies28.K28Q071.datum058.exponent
  root0 := Elkies28.K28Q071.datum058.root
  root1 := Elkies28.K28Q071.datum059.root
  root2 := Elkies28.K28Q071.datum060.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141304)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45875, by decide⟩ ⟨45876, by decide⟩ ⟨45877, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141304) = [(45875, 2), (45876, 2), (45877, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum058 ∈ Elkies28.K28C229.rawData := by simp [Elkies28.K28C229.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum059 ∈ Elkies28.K28C229.rawData := by simp [Elkies28.K28C229.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum060 ∈ Elkies28.K28C229.rawData := by simp [Elkies28.K28C229.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q071.datum058 (mem229 Elkies28.K28Q071.datum058 hm0) ⟨45875, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum059 (mem229 Elkies28.K28Q071.datum059 hm1) ⟨45876, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum060 (mem229 Elkies28.K28Q071.datum060 hm2) ⟨45877, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141304

namespace Row141305
local instance : Fact (Nat.Prime 559049) := ⟨Elkies28.K28Q071.datum062.prime⟩
noncomputable def split : SplitData 559049 where
  t0 := Elkies28.K28Q071.datum062.translatedRoot
  t1 := Elkies28.K28Q071.datum063.translatedRoot
  t2 := Elkies28.K28Q071.datum064.translatedRoot
  exponent := Elkies28.K28Q071.datum062.exponent
  root0 := Elkies28.K28Q071.datum062.root
  root1 := Elkies28.K28Q071.datum063.root
  root2 := Elkies28.K28Q071.datum064.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141305)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45879, by decide⟩ ⟨45880, by decide⟩ ⟨45881, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141305) = [(45879, 2), (45880, 2), (45881, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum062 ∈ Elkies28.K28C229.rawData := by simp [Elkies28.K28C229.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum063 ∈ Elkies28.K28C229.rawData := by simp [Elkies28.K28C229.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum064 ∈ Elkies28.K28C229.rawData := by simp [Elkies28.K28C229.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q071.datum062 (mem229 Elkies28.K28Q071.datum062 hm0) ⟨45879, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum063 (mem229 Elkies28.K28Q071.datum063 hm1) ⟨45880, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum064 (mem229 Elkies28.K28Q071.datum064 hm2) ⟨45881, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141305

namespace Row141306
local instance : Fact (Nat.Prime 559123) := ⟨Elkies28.K28Q071.datum069.prime⟩
noncomputable def split : SplitData 559123 where
  t0 := Elkies28.K28Q071.datum069.translatedRoot
  t1 := Elkies28.K28Q071.datum070.translatedRoot
  t2 := Elkies28.K28Q071.datum071.translatedRoot
  exponent := Elkies28.K28Q071.datum069.exponent
  root0 := Elkies28.K28Q071.datum069.root
  root1 := Elkies28.K28Q071.datum070.root
  root2 := Elkies28.K28Q071.datum071.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141306)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45886, by decide⟩ ⟨45887, by decide⟩ ⟨45888, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141306) = [(45886, 2), (45887, 2), (45888, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum069 ∈ Elkies28.K28C229.rawData := by simp [Elkies28.K28C229.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum070 ∈ Elkies28.K28C229.rawData := by simp [Elkies28.K28C229.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum071 ∈ Elkies28.K28C229.rawData := by simp [Elkies28.K28C229.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q071.datum069 (mem229 Elkies28.K28Q071.datum069 hm0) ⟨45886, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum070 (mem229 Elkies28.K28Q071.datum070 hm1) ⟨45887, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum071 (mem229 Elkies28.K28Q071.datum071 hm2) ⟨45888, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141306

namespace Row141307
local instance : Fact (Nat.Prime 559157) := ⟨Elkies28.K28Q071.datum073.prime⟩
noncomputable def split : SplitData 559157 where
  t0 := Elkies28.K28Q071.datum073.translatedRoot
  t1 := Elkies28.K28Q071.datum074.translatedRoot
  t2 := Elkies28.K28Q071.datum075.translatedRoot
  exponent := Elkies28.K28Q071.datum073.exponent
  root0 := Elkies28.K28Q071.datum073.root
  root1 := Elkies28.K28Q071.datum074.root
  root2 := Elkies28.K28Q071.datum075.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141307)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45890, by decide⟩ ⟨45891, by decide⟩ ⟨45892, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141307) = [(45890, 2), (45891, 2), (45892, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum073 ∈ Elkies28.K28C229.rawData := by simp [Elkies28.K28C229.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum074 ∈ Elkies28.K28C229.rawData := by simp [Elkies28.K28C229.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum075 ∈ Elkies28.K28C229.rawData := by simp [Elkies28.K28C229.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q071.datum073 (mem229 Elkies28.K28Q071.datum073 hm0) ⟨45890, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum074 (mem229 Elkies28.K28Q071.datum074 hm1) ⟨45891, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum075 (mem229 Elkies28.K28Q071.datum075 hm2) ⟨45892, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141307

namespace Row141308
local instance : Fact (Nat.Prime 559183) := ⟨Elkies28.K28Q071.datum077.prime⟩
noncomputable def split : SplitData 559183 where
  t0 := Elkies28.K28Q071.datum077.translatedRoot
  t1 := Elkies28.K28Q071.datum078.translatedRoot
  t2 := Elkies28.K28Q071.datum079.translatedRoot
  exponent := Elkies28.K28Q071.datum077.exponent
  root0 := Elkies28.K28Q071.datum077.root
  root1 := Elkies28.K28Q071.datum078.root
  root2 := Elkies28.K28Q071.datum079.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141308)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45894, by decide⟩ ⟨45895, by decide⟩ ⟨45896, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141308) = [(45894, 2), (45895, 2), (45896, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum077 ∈ Elkies28.K28C229.rawData := by simp [Elkies28.K28C229.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum078 ∈ Elkies28.K28C229.rawData := by simp [Elkies28.K28C229.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum079 ∈ Elkies28.K28C229.rawData := by simp [Elkies28.K28C229.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q071.datum077 (mem229 Elkies28.K28Q071.datum077 hm0) ⟨45894, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum078 (mem229 Elkies28.K28Q071.datum078 hm1) ⟨45895, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum079 (mem229 Elkies28.K28Q071.datum079 hm2) ⟨45896, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141308

namespace Row141309
local instance : Fact (Nat.Prime 559211) := ⟨Elkies28.K28Q071.datum080.prime⟩
noncomputable def split : SplitData 559211 where
  t0 := Elkies28.K28Q071.datum080.translatedRoot
  t1 := Elkies28.K28Q071.datum081.translatedRoot
  t2 := Elkies28.K28Q071.datum082.translatedRoot
  exponent := Elkies28.K28Q071.datum080.exponent
  root0 := Elkies28.K28Q071.datum080.root
  root1 := Elkies28.K28Q071.datum081.root
  root2 := Elkies28.K28Q071.datum082.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141309)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45897, by decide⟩ ⟨45898, by decide⟩ ⟨45899, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141309) = [(45897, 2), (45898, 2), (45899, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum080 ∈ Elkies28.K28C229.rawData := by simp [Elkies28.K28C229.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum081 ∈ Elkies28.K28C229.rawData := by simp [Elkies28.K28C229.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum082 ∈ Elkies28.K28C229.rawData := by simp [Elkies28.K28C229.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q071.datum080 (mem229 Elkies28.K28Q071.datum080 hm0) ⟨45897, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum081 (mem229 Elkies28.K28Q071.datum081 hm1) ⟨45898, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum082 (mem229 Elkies28.K28Q071.datum082 hm2) ⟨45899, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141309

namespace Row141310
local instance : Fact (Nat.Prime 559319) := ⟨Elkies28.K28Q071.datum089.prime⟩
noncomputable def split : SplitData 559319 where
  t0 := Elkies28.K28Q071.datum089.translatedRoot
  t1 := Elkies28.K28Q071.datum090.translatedRoot
  t2 := Elkies28.K28Q071.datum091.translatedRoot
  exponent := Elkies28.K28Q071.datum089.exponent
  root0 := Elkies28.K28Q071.datum089.root
  root1 := Elkies28.K28Q071.datum090.root
  root2 := Elkies28.K28Q071.datum091.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141310)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45906, by decide⟩ ⟨45907, by decide⟩ ⟨45908, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141310) = [(45906, 2), (45907, 2), (45908, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum089 ∈ Elkies28.K28C229.rawData := by simp [Elkies28.K28C229.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum090 ∈ Elkies28.K28C229.rawData := by simp [Elkies28.K28C229.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum091 ∈ Elkies28.K28C229.rawData := by simp [Elkies28.K28C229.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q071.datum089 (mem229 Elkies28.K28Q071.datum089 hm0) ⟨45906, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum090 (mem229 Elkies28.K28Q071.datum090 hm1) ⟨45907, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum091 (mem229 Elkies28.K28Q071.datum091 hm2) ⟨45908, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141310

namespace Row141311
local instance : Fact (Nat.Prime 559421) := ⟨Elkies28.K28Q071.datum097.prime⟩
noncomputable def split : SplitData 559421 where
  t0 := Elkies28.K28Q071.datum097.translatedRoot
  t1 := Elkies28.K28Q071.datum098.translatedRoot
  t2 := Elkies28.K28Q071.datum099.translatedRoot
  exponent := Elkies28.K28Q071.datum097.exponent
  root0 := Elkies28.K28Q071.datum097.root
  root1 := Elkies28.K28Q071.datum098.root
  root2 := Elkies28.K28Q071.datum099.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141311)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45914, by decide⟩ ⟨45915, by decide⟩ ⟨45916, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141311) = [(45914, 2), (45915, 2), (45916, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum097 ∈ Elkies28.K28C229.rawData := by simp [Elkies28.K28C229.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum098 ∈ Elkies28.K28C229.rawData := by simp [Elkies28.K28C229.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum099 ∈ Elkies28.K28C229.rawData := by simp [Elkies28.K28C229.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q071.datum097 (mem229 Elkies28.K28Q071.datum097 hm0) ⟨45914, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum098 (mem229 Elkies28.K28Q071.datum098 hm1) ⟨45915, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum099 (mem229 Elkies28.K28Q071.datum099 hm2) ⟨45916, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141311

namespace Row141312
local instance : Fact (Nat.Prime 559541) := ⟨Elkies28.K28Q071.datum104.prime⟩
noncomputable def split : SplitData 559541 where
  t0 := Elkies28.K28Q071.datum104.translatedRoot
  t1 := Elkies28.K28Q071.datum105.translatedRoot
  t2 := Elkies28.K28Q071.datum106.translatedRoot
  exponent := Elkies28.K28Q071.datum104.exponent
  root0 := Elkies28.K28Q071.datum104.root
  root1 := Elkies28.K28Q071.datum105.root
  root2 := Elkies28.K28Q071.datum106.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141312)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45921, by decide⟩ ⟨45922, by decide⟩ ⟨45923, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141312) = [(45921, 2), (45922, 2), (45923, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum104 ∈ Elkies28.K28C229.rawData := by simp [Elkies28.K28C229.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum105 ∈ Elkies28.K28C229.rawData := by simp [Elkies28.K28C229.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum106 ∈ Elkies28.K28C229.rawData := by simp [Elkies28.K28C229.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q071.datum104 (mem229 Elkies28.K28Q071.datum104 hm0) ⟨45921, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum105 (mem229 Elkies28.K28Q071.datum105 hm1) ⟨45922, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum106 (mem229 Elkies28.K28Q071.datum106 hm2) ⟨45923, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141312

namespace Row141313
local instance : Fact (Nat.Prime 559547) := ⟨Elkies28.K28Q071.datum107.prime⟩
noncomputable def split : SplitData 559547 where
  t0 := Elkies28.K28Q071.datum107.translatedRoot
  t1 := Elkies28.K28Q071.datum108.translatedRoot
  t2 := Elkies28.K28Q071.datum109.translatedRoot
  exponent := Elkies28.K28Q071.datum107.exponent
  root0 := Elkies28.K28Q071.datum107.root
  root1 := Elkies28.K28Q071.datum108.root
  root2 := Elkies28.K28Q071.datum109.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141313)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45924, by decide⟩ ⟨45925, by decide⟩ ⟨45926, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141313) = [(45924, 2), (45925, 2), (45926, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum107 ∈ Elkies28.K28C229.rawData := by simp [Elkies28.K28C229.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum108 ∈ Elkies28.K28C229.rawData := by simp [Elkies28.K28C229.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum109 ∈ Elkies28.K28C229.rawData := by simp [Elkies28.K28C229.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q071.datum107 (mem229 Elkies28.K28Q071.datum107 hm0) ⟨45924, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum108 (mem229 Elkies28.K28Q071.datum108 hm1) ⟨45925, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum109 (mem229 Elkies28.K28Q071.datum109 hm2) ⟨45926, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141313

namespace Row141314
local instance : Fact (Nat.Prime 559709) := ⟨Elkies28.K28Q071.datum117.prime⟩
noncomputable def split : SplitData 559709 where
  t0 := Elkies28.K28Q071.datum117.translatedRoot
  t1 := Elkies28.K28Q071.datum118.translatedRoot
  t2 := Elkies28.K28Q071.datum119.translatedRoot
  exponent := Elkies28.K28Q071.datum117.exponent
  root0 := Elkies28.K28Q071.datum117.root
  root1 := Elkies28.K28Q071.datum118.root
  root2 := Elkies28.K28Q071.datum119.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141314)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45934, by decide⟩ ⟨45935, by decide⟩ ⟨45936, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141314) = [(45934, 2), (45935, 2), (45936, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum117 ∈ Elkies28.K28C229.rawData := by simp [Elkies28.K28C229.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum118 ∈ Elkies28.K28C229.rawData := by simp [Elkies28.K28C229.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum119 ∈ Elkies28.K28C229.rawData := by simp [Elkies28.K28C229.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q071.datum117 (mem229 Elkies28.K28Q071.datum117 hm0) ⟨45934, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum118 (mem229 Elkies28.K28Q071.datum118 hm1) ⟨45935, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum119 (mem229 Elkies28.K28Q071.datum119 hm2) ⟨45936, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141314

namespace Row141315
local instance : Fact (Nat.Prime 559739) := ⟨Elkies28.K28Q071.datum120.prime⟩
noncomputable def split : SplitData 559739 where
  t0 := Elkies28.K28Q071.datum120.translatedRoot
  t1 := Elkies28.K28Q071.datum121.translatedRoot
  t2 := Elkies28.K28Q071.datum122.translatedRoot
  exponent := Elkies28.K28Q071.datum120.exponent
  root0 := Elkies28.K28Q071.datum120.root
  root1 := Elkies28.K28Q071.datum121.root
  root2 := Elkies28.K28Q071.datum122.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141315)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45937, by decide⟩ ⟨45938, by decide⟩ ⟨45939, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141315) = [(45937, 2), (45938, 2), (45939, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum120 ∈ Elkies28.K28C229.rawData := by simp [Elkies28.K28C229.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum121 ∈ Elkies28.K28C229.rawData := by simp [Elkies28.K28C229.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum122 ∈ Elkies28.K28C229.rawData := by simp [Elkies28.K28C229.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q071.datum120 (mem229 Elkies28.K28Q071.datum120 hm0) ⟨45937, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum121 (mem229 Elkies28.K28Q071.datum121 hm1) ⟨45938, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum122 (mem229 Elkies28.K28Q071.datum122 hm2) ⟨45939, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141315

namespace Row141316
local instance : Fact (Nat.Prime 559747) := ⟨Elkies28.K28Q071.datum123.prime⟩
noncomputable def split : SplitData 559747 where
  t0 := Elkies28.K28Q071.datum123.translatedRoot
  t1 := Elkies28.K28Q071.datum124.translatedRoot
  t2 := Elkies28.K28Q071.datum125.translatedRoot
  exponent := Elkies28.K28Q071.datum123.exponent
  root0 := Elkies28.K28Q071.datum123.root
  root1 := Elkies28.K28Q071.datum124.root
  root2 := Elkies28.K28Q071.datum125.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141316)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45940, by decide⟩ ⟨45941, by decide⟩ ⟨45942, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141316) = [(45940, 2), (45941, 2), (45942, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum123 ∈ Elkies28.K28C229.rawData := by simp [Elkies28.K28C229.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum124 ∈ Elkies28.K28C229.rawData := by simp [Elkies28.K28C229.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum125 ∈ Elkies28.K28C229.rawData := by simp [Elkies28.K28C229.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q071.datum123 (mem229 Elkies28.K28Q071.datum123 hm0) ⟨45940, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum124 (mem229 Elkies28.K28Q071.datum124 hm1) ⟨45941, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum125 (mem229 Elkies28.K28Q071.datum125 hm2) ⟨45942, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141316

namespace Row141317
local instance : Fact (Nat.Prime 559813) := ⟨Elkies28.K28Q071.datum129.prime⟩
noncomputable def split : SplitData 559813 where
  t0 := Elkies28.K28Q071.datum129.translatedRoot
  t1 := Elkies28.K28Q071.datum130.translatedRoot
  t2 := Elkies28.K28Q071.datum131.translatedRoot
  exponent := Elkies28.K28Q071.datum129.exponent
  root0 := Elkies28.K28Q071.datum129.root
  root1 := Elkies28.K28Q071.datum130.root
  root2 := Elkies28.K28Q071.datum131.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141317)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45946, by decide⟩ ⟨45947, by decide⟩ ⟨45948, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141317) = [(45946, 2), (45947, 2), (45948, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum129 ∈ Elkies28.K28C229.rawData := by simp [Elkies28.K28C229.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum130 ∈ Elkies28.K28C229.rawData := by simp [Elkies28.K28C229.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum131 ∈ Elkies28.K28C229.rawData := by simp [Elkies28.K28C229.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q071.datum129 (mem229 Elkies28.K28Q071.datum129 hm0) ⟨45946, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum130 (mem229 Elkies28.K28Q071.datum130 hm1) ⟨45947, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum131 (mem229 Elkies28.K28Q071.datum131 hm2) ⟨45948, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141317

namespace Row141318
local instance : Fact (Nat.Prime 559859) := ⟨Elkies28.K28Q071.datum134.prime⟩
noncomputable def split : SplitData 559859 where
  t0 := Elkies28.K28Q071.datum134.translatedRoot
  t1 := Elkies28.K28Q071.datum135.translatedRoot
  t2 := Elkies28.K28Q071.datum136.translatedRoot
  exponent := Elkies28.K28Q071.datum134.exponent
  root0 := Elkies28.K28Q071.datum134.root
  root1 := Elkies28.K28Q071.datum135.root
  root2 := Elkies28.K28Q071.datum136.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141318)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45951, by decide⟩ ⟨45952, by decide⟩ ⟨45953, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141318) = [(45951, 2), (45952, 2), (45953, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum134 ∈ Elkies28.K28C229.rawData := by simp [Elkies28.K28C229.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum135 ∈ Elkies28.K28C229.rawData := by simp [Elkies28.K28C229.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum136 ∈ Elkies28.K28C229.rawData := by simp [Elkies28.K28C229.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q071.datum134 (mem229 Elkies28.K28Q071.datum134 hm0) ⟨45951, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum135 (mem229 Elkies28.K28Q071.datum135 hm1) ⟨45952, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum136 (mem229 Elkies28.K28Q071.datum136 hm2) ⟨45953, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141318

namespace Row141319
local instance : Fact (Nat.Prime 560093) := ⟨Elkies28.K28Q071.datum147.prime⟩
noncomputable def split : SplitData 560093 where
  t0 := Elkies28.K28Q071.datum147.translatedRoot
  t1 := Elkies28.K28Q071.datum148.translatedRoot
  t2 := Elkies28.K28Q071.datum149.translatedRoot
  exponent := Elkies28.K28Q071.datum147.exponent
  root0 := Elkies28.K28Q071.datum147.root
  root1 := Elkies28.K28Q071.datum148.root
  root2 := Elkies28.K28Q071.datum149.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141319)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45964, by decide⟩ ⟨45965, by decide⟩ ⟨45966, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141319) = [(45964, 2), (45965, 2), (45966, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum147 ∈ Elkies28.K28C229.rawData := by simp [Elkies28.K28C229.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum148 ∈ Elkies28.K28C229.rawData := by simp [Elkies28.K28C229.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum149 ∈ Elkies28.K28C229.rawData := by simp [Elkies28.K28C229.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q071.datum147 (mem229 Elkies28.K28Q071.datum147 hm0) ⟨45964, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum148 (mem229 Elkies28.K28Q071.datum148 hm1) ⟨45965, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum149 (mem229 Elkies28.K28Q071.datum149 hm2) ⟨45966, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141319

namespace Row141320
local instance : Fact (Nat.Prime 560171) := ⟨Elkies28.K28Q071.datum155.prime⟩
noncomputable def split : SplitData 560171 where
  t0 := Elkies28.K28Q071.datum155.translatedRoot
  t1 := Elkies28.K28Q071.datum156.translatedRoot
  t2 := Elkies28.K28Q071.datum157.translatedRoot
  exponent := Elkies28.K28Q071.datum155.exponent
  root0 := Elkies28.K28Q071.datum155.root
  root1 := Elkies28.K28Q071.datum156.root
  root2 := Elkies28.K28Q071.datum157.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141320)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45972, by decide⟩ ⟨45973, by decide⟩ ⟨45974, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141320) = [(45972, 2), (45973, 2), (45974, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum155 ∈ Elkies28.K28C229.rawData := by simp [Elkies28.K28C229.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum156 ∈ Elkies28.K28C229.rawData := by simp [Elkies28.K28C229.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum157 ∈ Elkies28.K28C229.rawData := by simp [Elkies28.K28C229.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q071.datum155 (mem229 Elkies28.K28Q071.datum155 hm0) ⟨45972, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum156 (mem229 Elkies28.K28Q071.datum156 hm1) ⟨45973, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum157 (mem229 Elkies28.K28Q071.datum157 hm2) ⟨45974, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141320

namespace Row141321
local instance : Fact (Nat.Prime 560239) := ⟨Elkies28.K28Q071.datum164.prime⟩
noncomputable def split : SplitData 560239 where
  t0 := Elkies28.K28Q071.datum164.translatedRoot
  t1 := Elkies28.K28Q071.datum165.translatedRoot
  t2 := Elkies28.K28Q071.datum166.translatedRoot
  exponent := Elkies28.K28Q071.datum164.exponent
  root0 := Elkies28.K28Q071.datum164.root
  root1 := Elkies28.K28Q071.datum165.root
  root2 := Elkies28.K28Q071.datum166.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141321)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45981, by decide⟩ ⟨45982, by decide⟩ ⟨45983, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141321) = [(45981, 2), (45982, 2), (45983, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum164 ∈ Elkies28.K28C229.rawData := by simp [Elkies28.K28C229.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum165 ∈ Elkies28.K28C229.rawData := by simp [Elkies28.K28C229.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum166 ∈ Elkies28.K28C229.rawData := by simp [Elkies28.K28C229.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q071.datum164 (mem229 Elkies28.K28Q071.datum164 hm0) ⟨45981, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum165 (mem229 Elkies28.K28Q071.datum165 hm1) ⟨45982, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum166 (mem229 Elkies28.K28Q071.datum166 hm2) ⟨45983, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141321

namespace Row141322
local instance : Fact (Nat.Prime 560297) := ⟨Elkies28.K28Q071.datum170.prime⟩
noncomputable def split : SplitData 560297 where
  t0 := Elkies28.K28Q071.datum170.translatedRoot
  t1 := Elkies28.K28Q071.datum171.translatedRoot
  t2 := Elkies28.K28Q071.datum172.translatedRoot
  exponent := Elkies28.K28Q071.datum170.exponent
  root0 := Elkies28.K28Q071.datum170.root
  root1 := Elkies28.K28Q071.datum171.root
  root2 := Elkies28.K28Q071.datum172.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141322)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45987, by decide⟩ ⟨45988, by decide⟩ ⟨45989, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141322) = [(45987, 2), (45988, 2), (45989, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum170 ∈ Elkies28.K28C229.rawData := by simp [Elkies28.K28C229.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum171 ∈ Elkies28.K28C229.rawData := by simp [Elkies28.K28C229.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum172 ∈ Elkies28.K28C229.rawData := by simp [Elkies28.K28C229.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q071.datum170 (mem229 Elkies28.K28Q071.datum170 hm0) ⟨45987, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum171 (mem229 Elkies28.K28Q071.datum171 hm1) ⟨45988, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum172 (mem229 Elkies28.K28Q071.datum172 hm2) ⟨45989, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141322

namespace Row141323
local instance : Fact (Nat.Prime 560299) := ⟨Elkies28.K28Q071.datum173.prime⟩
noncomputable def split : SplitData 560299 where
  t0 := Elkies28.K28Q071.datum173.translatedRoot
  t1 := Elkies28.K28Q071.datum174.translatedRoot
  t2 := Elkies28.K28Q071.datum175.translatedRoot
  exponent := Elkies28.K28Q071.datum173.exponent
  root0 := Elkies28.K28Q071.datum173.root
  root1 := Elkies28.K28Q071.datum174.root
  root2 := Elkies28.K28Q071.datum175.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141323)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45990, by decide⟩ ⟨45991, by decide⟩ ⟨45992, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141323) = [(45990, 2), (45991, 2), (45992, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum173 ∈ Elkies28.K28C229.rawData := by simp [Elkies28.K28C229.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum174 ∈ Elkies28.K28C229.rawData := by simp [Elkies28.K28C229.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum175 ∈ Elkies28.K28C229.rawData := by simp [Elkies28.K28C229.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q071.datum173 (mem229 Elkies28.K28Q071.datum173 hm0) ⟨45990, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum174 (mem229 Elkies28.K28Q071.datum174 hm1) ⟨45991, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum175 (mem229 Elkies28.K28Q071.datum175 hm2) ⟨45992, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141323

namespace Row141324
local instance : Fact (Nat.Prime 560341) := ⟨Elkies28.K28Q071.datum178.prime⟩
noncomputable def split : SplitData 560341 where
  t0 := Elkies28.K28Q071.datum178.translatedRoot
  t1 := Elkies28.K28Q071.datum179.translatedRoot
  t2 := Elkies28.K28Q071.datum180.translatedRoot
  exponent := Elkies28.K28Q071.datum178.exponent
  root0 := Elkies28.K28Q071.datum178.root
  root1 := Elkies28.K28Q071.datum179.root
  root2 := Elkies28.K28Q071.datum180.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141324)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨45995, by decide⟩ ⟨45996, by decide⟩ ⟨45997, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141324) = [(45995, 2), (45996, 2), (45997, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum178 ∈ Elkies28.K28C229.rawData := by simp [Elkies28.K28C229.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum179 ∈ Elkies28.K28C229.rawData := by simp [Elkies28.K28C229.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum180 ∈ Elkies28.K28C229.rawData := by simp [Elkies28.K28C229.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q071.datum178 (mem229 Elkies28.K28Q071.datum178 hm0) ⟨45995, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum179 (mem229 Elkies28.K28Q071.datum179 hm1) ⟨45996, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum180 (mem229 Elkies28.K28Q071.datum180 hm2) ⟨45997, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141324

namespace Row141325
local instance : Fact (Nat.Prime 560491) := ⟨Elkies28.K28Q071.datum186.prime⟩
noncomputable def split : SplitData 560491 where
  t0 := Elkies28.K28Q071.datum186.translatedRoot
  t1 := Elkies28.K28Q071.datum187.translatedRoot
  t2 := Elkies28.K28Q071.datum188.translatedRoot
  exponent := Elkies28.K28Q071.datum186.exponent
  root0 := Elkies28.K28Q071.datum186.root
  root1 := Elkies28.K28Q071.datum187.root
  root2 := Elkies28.K28Q071.datum188.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141325)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46003, by decide⟩ ⟨46004, by decide⟩ ⟨46005, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141325) = [(46003, 2), (46004, 2), (46005, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum186 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum187 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum188 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q071.datum186 (mem230 Elkies28.K28Q071.datum186 hm0) ⟨46003, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum187 (mem230 Elkies28.K28Q071.datum187 hm1) ⟨46004, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum188 (mem230 Elkies28.K28Q071.datum188 hm2) ⟨46005, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141325

namespace Row141326
local instance : Fact (Nat.Prime 560503) := ⟨Elkies28.K28Q071.datum189.prime⟩
noncomputable def split : SplitData 560503 where
  t0 := Elkies28.K28Q071.datum189.translatedRoot
  t1 := Elkies28.K28Q071.datum190.translatedRoot
  t2 := Elkies28.K28Q071.datum191.translatedRoot
  exponent := Elkies28.K28Q071.datum189.exponent
  root0 := Elkies28.K28Q071.datum189.root
  root1 := Elkies28.K28Q071.datum190.root
  root2 := Elkies28.K28Q071.datum191.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141326)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46006, by decide⟩ ⟨46007, by decide⟩ ⟨46008, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141326) = [(46006, 2), (46007, 2), (46008, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum189 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum190 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum191 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q071.datum189 (mem230 Elkies28.K28Q071.datum189 hm0) ⟨46006, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum190 (mem230 Elkies28.K28Q071.datum190 hm1) ⟨46007, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum191 (mem230 Elkies28.K28Q071.datum191 hm2) ⟨46008, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141326

namespace Row141327
local instance : Fact (Nat.Prime 560701) := ⟨Elkies28.K28Q071.datum202.prime⟩
noncomputable def split : SplitData 560701 where
  t0 := Elkies28.K28Q071.datum202.translatedRoot
  t1 := Elkies28.K28Q071.datum203.translatedRoot
  t2 := Elkies28.K28Q071.datum204.translatedRoot
  exponent := Elkies28.K28Q071.datum202.exponent
  root0 := Elkies28.K28Q071.datum202.root
  root1 := Elkies28.K28Q071.datum203.root
  root2 := Elkies28.K28Q071.datum204.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141327)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46019, by decide⟩ ⟨46020, by decide⟩ ⟨46021, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141327) = [(46019, 2), (46020, 2), (46021, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum202 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum203 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum204 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q071.datum202 (mem230 Elkies28.K28Q071.datum202 hm0) ⟨46019, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum203 (mem230 Elkies28.K28Q071.datum203 hm1) ⟨46020, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum204 (mem230 Elkies28.K28Q071.datum204 hm2) ⟨46021, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141327

namespace Row141328
local instance : Fact (Nat.Prime 560767) := ⟨Elkies28.K28Q071.datum207.prime⟩
noncomputable def split : SplitData 560767 where
  t0 := Elkies28.K28Q071.datum207.translatedRoot
  t1 := Elkies28.K28Q071.datum208.translatedRoot
  t2 := Elkies28.K28Q071.datum209.translatedRoot
  exponent := Elkies28.K28Q071.datum207.exponent
  root0 := Elkies28.K28Q071.datum207.root
  root1 := Elkies28.K28Q071.datum208.root
  root2 := Elkies28.K28Q071.datum209.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141328)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46024, by decide⟩ ⟨46025, by decide⟩ ⟨46026, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141328) = [(46024, 2), (46025, 2), (46026, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum207 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum208 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum209 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q071.datum207 (mem230 Elkies28.K28Q071.datum207 hm0) ⟨46024, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum208 (mem230 Elkies28.K28Q071.datum208 hm1) ⟨46025, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum209 (mem230 Elkies28.K28Q071.datum209 hm2) ⟨46026, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141328

namespace Row141329
local instance : Fact (Nat.Prime 560869) := ⟨Elkies28.K28Q071.datum214.prime⟩
noncomputable def split : SplitData 560869 where
  t0 := Elkies28.K28Q071.datum214.translatedRoot
  t1 := Elkies28.K28Q071.datum215.translatedRoot
  t2 := Elkies28.K28Q071.datum216.translatedRoot
  exponent := Elkies28.K28Q071.datum214.exponent
  root0 := Elkies28.K28Q071.datum214.root
  root1 := Elkies28.K28Q071.datum215.root
  root2 := Elkies28.K28Q071.datum216.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141329)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46031, by decide⟩ ⟨46032, by decide⟩ ⟨46033, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141329) = [(46031, 2), (46032, 2), (46033, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum214 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum215 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum216 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q071.datum214 (mem230 Elkies28.K28Q071.datum214 hm0) ⟨46031, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum215 (mem230 Elkies28.K28Q071.datum215 hm1) ⟨46032, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum216 (mem230 Elkies28.K28Q071.datum216 hm2) ⟨46033, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141329

namespace Row141330
local instance : Fact (Nat.Prime 560887) := ⟨Elkies28.K28Q071.datum217.prime⟩
noncomputable def split : SplitData 560887 where
  t0 := Elkies28.K28Q071.datum217.translatedRoot
  t1 := Elkies28.K28Q071.datum218.translatedRoot
  t2 := Elkies28.K28Q071.datum219.translatedRoot
  exponent := Elkies28.K28Q071.datum217.exponent
  root0 := Elkies28.K28Q071.datum217.root
  root1 := Elkies28.K28Q071.datum218.root
  root2 := Elkies28.K28Q071.datum219.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141330)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46034, by decide⟩ ⟨46035, by decide⟩ ⟨46036, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141330) = [(46034, 2), (46035, 2), (46036, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum217 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum218 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum219 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q071.datum217 (mem230 Elkies28.K28Q071.datum217 hm0) ⟨46034, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum218 (mem230 Elkies28.K28Q071.datum218 hm1) ⟨46035, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum219 (mem230 Elkies28.K28Q071.datum219 hm2) ⟨46036, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141330

namespace Row141331
local instance : Fact (Nat.Prime 560893) := ⟨Elkies28.K28Q071.datum221.prime⟩
noncomputable def split : SplitData 560893 where
  t0 := Elkies28.K28Q071.datum221.translatedRoot
  t1 := Elkies28.K28Q071.datum222.translatedRoot
  t2 := Elkies28.K28Q071.datum223.translatedRoot
  exponent := Elkies28.K28Q071.datum221.exponent
  root0 := Elkies28.K28Q071.datum221.root
  root1 := Elkies28.K28Q071.datum222.root
  root2 := Elkies28.K28Q071.datum223.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141331)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46038, by decide⟩ ⟨46039, by decide⟩ ⟨46040, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141331) = [(46038, 2), (46039, 2), (46040, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum221 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum222 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum223 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q071.datum221 (mem230 Elkies28.K28Q071.datum221 hm0) ⟨46038, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum222 (mem230 Elkies28.K28Q071.datum222 hm1) ⟨46039, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum223 (mem230 Elkies28.K28Q071.datum223 hm2) ⟨46040, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141331

namespace Row141332
local instance : Fact (Nat.Prime 560941) := ⟨Elkies28.K28Q071.datum226.prime⟩
noncomputable def split : SplitData 560941 where
  t0 := Elkies28.K28Q071.datum226.translatedRoot
  t1 := Elkies28.K28Q071.datum227.translatedRoot
  t2 := Elkies28.K28Q071.datum228.translatedRoot
  exponent := Elkies28.K28Q071.datum226.exponent
  root0 := Elkies28.K28Q071.datum226.root
  root1 := Elkies28.K28Q071.datum227.root
  root2 := Elkies28.K28Q071.datum228.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141332)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46043, by decide⟩ ⟨46044, by decide⟩ ⟨46045, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141332) = [(46043, 2), (46044, 2), (46045, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum226 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum227 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum228 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q071.datum226 (mem230 Elkies28.K28Q071.datum226 hm0) ⟨46043, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum227 (mem230 Elkies28.K28Q071.datum227 hm1) ⟨46044, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum228 (mem230 Elkies28.K28Q071.datum228 hm2) ⟨46045, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141332

namespace Row141333
local instance : Fact (Nat.Prime 561047) := ⟨Elkies28.K28Q071.datum231.prime⟩
noncomputable def split : SplitData 561047 where
  t0 := Elkies28.K28Q071.datum231.translatedRoot
  t1 := Elkies28.K28Q071.datum232.translatedRoot
  t2 := Elkies28.K28Q071.datum233.translatedRoot
  exponent := Elkies28.K28Q071.datum231.exponent
  root0 := Elkies28.K28Q071.datum231.root
  root1 := Elkies28.K28Q071.datum232.root
  root2 := Elkies28.K28Q071.datum233.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141333)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46048, by decide⟩ ⟨46049, by decide⟩ ⟨46050, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141333) = [(46048, 2), (46049, 2), (46050, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum231 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum232 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum233 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q071.datum231 (mem230 Elkies28.K28Q071.datum231 hm0) ⟨46048, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum232 (mem230 Elkies28.K28Q071.datum232 hm1) ⟨46049, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum233 (mem230 Elkies28.K28Q071.datum233 hm2) ⟨46050, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141333

namespace Row141334
local instance : Fact (Nat.Prime 561229) := ⟨Elkies28.K28Q071.datum245.prime⟩
noncomputable def split : SplitData 561229 where
  t0 := Elkies28.K28Q071.datum245.translatedRoot
  t1 := Elkies28.K28Q071.datum246.translatedRoot
  t2 := Elkies28.K28Q071.datum247.translatedRoot
  exponent := Elkies28.K28Q071.datum245.exponent
  root0 := Elkies28.K28Q071.datum245.root
  root1 := Elkies28.K28Q071.datum246.root
  root2 := Elkies28.K28Q071.datum247.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141334)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46062, by decide⟩ ⟨46063, by decide⟩ ⟨46064, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141334) = [(46062, 2), (46063, 2), (46064, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum245 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum246 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum247 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q071.datum245 (mem230 Elkies28.K28Q071.datum245 hm0) ⟨46062, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum246 (mem230 Elkies28.K28Q071.datum246 hm1) ⟨46063, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum247 (mem230 Elkies28.K28Q071.datum247 hm2) ⟨46064, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141334

namespace Row141335
local instance : Fact (Nat.Prime 561307) := ⟨Elkies28.K28Q071.datum250.prime⟩
noncomputable def split : SplitData 561307 where
  t0 := Elkies28.K28Q071.datum250.translatedRoot
  t1 := Elkies28.K28Q071.datum251.translatedRoot
  t2 := Elkies28.K28Q071.datum252.translatedRoot
  exponent := Elkies28.K28Q071.datum250.exponent
  root0 := Elkies28.K28Q071.datum250.root
  root1 := Elkies28.K28Q071.datum251.root
  root2 := Elkies28.K28Q071.datum252.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141335)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46067, by decide⟩ ⟨46068, by decide⟩ ⟨46069, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141335) = [(46067, 2), (46068, 2), (46069, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum250 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum251 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum252 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q071.datum250 (mem230 Elkies28.K28Q071.datum250 hm0) ⟨46067, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum251 (mem230 Elkies28.K28Q071.datum251 hm1) ⟨46068, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum252 (mem230 Elkies28.K28Q071.datum252 hm2) ⟨46069, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141335

namespace Row141336
local instance : Fact (Nat.Prime 561343) := ⟨Elkies28.K28Q071.datum254.prime⟩
noncomputable def split : SplitData 561343 where
  t0 := Elkies28.K28Q071.datum254.translatedRoot
  t1 := Elkies28.K28Q071.datum255.translatedRoot
  t2 := Elkies28.K28Q071.datum256.translatedRoot
  exponent := Elkies28.K28Q071.datum254.exponent
  root0 := Elkies28.K28Q071.datum254.root
  root1 := Elkies28.K28Q071.datum255.root
  root2 := Elkies28.K28Q071.datum256.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141336)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46071, by decide⟩ ⟨46072, by decide⟩ ⟨46073, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141336) = [(46071, 2), (46072, 2), (46073, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum254 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum255 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum256 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q071.datum254 (mem230 Elkies28.K28Q071.datum254 hm0) ⟨46071, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum255 (mem230 Elkies28.K28Q071.datum255 hm1) ⟨46072, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum256 (mem230 Elkies28.K28Q071.datum256 hm2) ⟨46073, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141336

namespace Row141337
local instance : Fact (Nat.Prime 561347) := ⟨Elkies28.K28Q071.datum257.prime⟩
noncomputable def split : SplitData 561347 where
  t0 := Elkies28.K28Q071.datum257.translatedRoot
  t1 := Elkies28.K28Q071.datum258.translatedRoot
  t2 := Elkies28.K28Q071.datum259.translatedRoot
  exponent := Elkies28.K28Q071.datum257.exponent
  root0 := Elkies28.K28Q071.datum257.root
  root1 := Elkies28.K28Q071.datum258.root
  root2 := Elkies28.K28Q071.datum259.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141337)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46074, by decide⟩ ⟨46075, by decide⟩ ⟨46076, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141337) = [(46074, 2), (46075, 2), (46076, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum257 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum258 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum259 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q071.datum257 (mem230 Elkies28.K28Q071.datum257 hm0) ⟨46074, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum258 (mem230 Elkies28.K28Q071.datum258 hm1) ⟨46075, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum259 (mem230 Elkies28.K28Q071.datum259 hm2) ⟨46076, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141337

namespace Row141338
local instance : Fact (Nat.Prime 561373) := ⟨Elkies28.K28Q071.datum260.prime⟩
noncomputable def split : SplitData 561373 where
  t0 := Elkies28.K28Q071.datum260.translatedRoot
  t1 := Elkies28.K28Q071.datum261.translatedRoot
  t2 := Elkies28.K28Q071.datum262.translatedRoot
  exponent := Elkies28.K28Q071.datum260.exponent
  root0 := Elkies28.K28Q071.datum260.root
  root1 := Elkies28.K28Q071.datum261.root
  root2 := Elkies28.K28Q071.datum262.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141338)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46077, by decide⟩ ⟨46078, by decide⟩ ⟨46079, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141338) = [(46077, 2), (46078, 2), (46079, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum260 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum261 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum262 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q071.datum260 (mem230 Elkies28.K28Q071.datum260 hm0) ⟨46077, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum261 (mem230 Elkies28.K28Q071.datum261 hm1) ⟨46078, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum262 (mem230 Elkies28.K28Q071.datum262 hm2) ⟨46079, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141338

namespace Row141339
local instance : Fact (Nat.Prime 561389) := ⟨Elkies28.K28Q071.datum264.prime⟩
noncomputable def split : SplitData 561389 where
  t0 := Elkies28.K28Q071.datum264.translatedRoot
  t1 := Elkies28.K28Q071.datum265.translatedRoot
  t2 := Elkies28.K28Q071.datum266.translatedRoot
  exponent := Elkies28.K28Q071.datum264.exponent
  root0 := Elkies28.K28Q071.datum264.root
  root1 := Elkies28.K28Q071.datum265.root
  root2 := Elkies28.K28Q071.datum266.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141339)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46081, by decide⟩ ⟨46082, by decide⟩ ⟨46083, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141339) = [(46081, 2), (46082, 2), (46083, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum264 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum265 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum266 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q071.datum264 (mem230 Elkies28.K28Q071.datum264 hm0) ⟨46081, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum265 (mem230 Elkies28.K28Q071.datum265 hm1) ⟨46082, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum266 (mem230 Elkies28.K28Q071.datum266 hm2) ⟨46083, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141339

namespace Row141340
local instance : Fact (Nat.Prime 561409) := ⟨Elkies28.K28Q071.datum267.prime⟩
noncomputable def split : SplitData 561409 where
  t0 := Elkies28.K28Q071.datum267.translatedRoot
  t1 := Elkies28.K28Q071.datum268.translatedRoot
  t2 := Elkies28.K28Q071.datum269.translatedRoot
  exponent := Elkies28.K28Q071.datum267.exponent
  root0 := Elkies28.K28Q071.datum267.root
  root1 := Elkies28.K28Q071.datum268.root
  root2 := Elkies28.K28Q071.datum269.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141340)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46084, by decide⟩ ⟨46085, by decide⟩ ⟨46086, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141340) = [(46084, 2), (46085, 2), (46086, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum267 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum268 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum269 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q071.datum267 (mem230 Elkies28.K28Q071.datum267 hm0) ⟨46084, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum268 (mem230 Elkies28.K28Q071.datum268 hm1) ⟨46085, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum269 (mem230 Elkies28.K28Q071.datum269 hm2) ⟨46086, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141340

namespace Row141341
local instance : Fact (Nat.Prime 561529) := ⟨Elkies28.K28Q071.datum272.prime⟩
noncomputable def split : SplitData 561529 where
  t0 := Elkies28.K28Q071.datum272.translatedRoot
  t1 := Elkies28.K28Q071.datum273.translatedRoot
  t2 := Elkies28.K28Q071.datum274.translatedRoot
  exponent := Elkies28.K28Q071.datum272.exponent
  root0 := Elkies28.K28Q071.datum272.root
  root1 := Elkies28.K28Q071.datum273.root
  root2 := Elkies28.K28Q071.datum274.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141341)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46089, by decide⟩ ⟨46090, by decide⟩ ⟨46091, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141341) = [(46089, 2), (46090, 2), (46091, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum272 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum273 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum274 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q071.datum272 (mem230 Elkies28.K28Q071.datum272 hm0) ⟨46089, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum273 (mem230 Elkies28.K28Q071.datum273 hm1) ⟨46090, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum274 (mem230 Elkies28.K28Q071.datum274 hm2) ⟨46091, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141341

namespace Row141342
local instance : Fact (Nat.Prime 561787) := ⟨Elkies28.K28Q071.datum281.prime⟩
noncomputable def split : SplitData 561787 where
  t0 := Elkies28.K28Q071.datum281.translatedRoot
  t1 := Elkies28.K28Q071.datum282.translatedRoot
  t2 := Elkies28.K28Q071.datum283.translatedRoot
  exponent := Elkies28.K28Q071.datum281.exponent
  root0 := Elkies28.K28Q071.datum281.root
  root1 := Elkies28.K28Q071.datum282.root
  root2 := Elkies28.K28Q071.datum283.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141342)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46098, by decide⟩ ⟨46099, by decide⟩ ⟨46100, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141342) = [(46098, 2), (46099, 2), (46100, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum281 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum282 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum283 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q071.datum281 (mem230 Elkies28.K28Q071.datum281 hm0) ⟨46098, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum282 (mem230 Elkies28.K28Q071.datum282 hm1) ⟨46099, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum283 (mem230 Elkies28.K28Q071.datum283 hm2) ⟨46100, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141342

namespace Row141343
local instance : Fact (Nat.Prime 561797) := ⟨Elkies28.K28Q071.datum284.prime⟩
noncomputable def split : SplitData 561797 where
  t0 := Elkies28.K28Q071.datum284.translatedRoot
  t1 := Elkies28.K28Q071.datum285.translatedRoot
  t2 := Elkies28.K28Q071.datum286.translatedRoot
  exponent := Elkies28.K28Q071.datum284.exponent
  root0 := Elkies28.K28Q071.datum284.root
  root1 := Elkies28.K28Q071.datum285.root
  root2 := Elkies28.K28Q071.datum286.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141343)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46101, by decide⟩ ⟨46102, by decide⟩ ⟨46103, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141343) = [(46101, 2), (46102, 2), (46103, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum284 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum285 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum286 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q071.datum284 (mem230 Elkies28.K28Q071.datum284 hm0) ⟨46101, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum285 (mem230 Elkies28.K28Q071.datum285 hm1) ⟨46102, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum286 (mem230 Elkies28.K28Q071.datum286 hm2) ⟨46103, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141343

namespace Row141344
local instance : Fact (Nat.Prime 561973) := ⟨Elkies28.K28Q071.datum293.prime⟩
noncomputable def split : SplitData 561973 where
  t0 := Elkies28.K28Q071.datum293.translatedRoot
  t1 := Elkies28.K28Q071.datum294.translatedRoot
  t2 := Elkies28.K28Q071.datum295.translatedRoot
  exponent := Elkies28.K28Q071.datum293.exponent
  root0 := Elkies28.K28Q071.datum293.root
  root1 := Elkies28.K28Q071.datum294.root
  root2 := Elkies28.K28Q071.datum295.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141344)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46110, by decide⟩ ⟨46111, by decide⟩ ⟨46112, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141344) = [(46110, 2), (46111, 2), (46112, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum293 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum294 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum295 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q071.datum293 (mem230 Elkies28.K28Q071.datum293 hm0) ⟨46110, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum294 (mem230 Elkies28.K28Q071.datum294 hm1) ⟨46111, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum295 (mem230 Elkies28.K28Q071.datum295 hm2) ⟨46112, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141344

namespace Row141345
local instance : Fact (Nat.Prime 561983) := ⟨Elkies28.K28Q071.datum296.prime⟩
noncomputable def split : SplitData 561983 where
  t0 := Elkies28.K28Q071.datum296.translatedRoot
  t1 := Elkies28.K28Q071.datum297.translatedRoot
  t2 := Elkies28.K28Q071.datum298.translatedRoot
  exponent := Elkies28.K28Q071.datum296.exponent
  root0 := Elkies28.K28Q071.datum296.root
  root1 := Elkies28.K28Q071.datum297.root
  root2 := Elkies28.K28Q071.datum298.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141345)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46113, by decide⟩ ⟨46114, by decide⟩ ⟨46115, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141345) = [(46113, 2), (46114, 2), (46115, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum296 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum297 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum298 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q071.datum296 (mem230 Elkies28.K28Q071.datum296 hm0) ⟨46113, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum297 (mem230 Elkies28.K28Q071.datum297 hm1) ⟨46114, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum298 (mem230 Elkies28.K28Q071.datum298 hm2) ⟨46115, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141345

namespace Row141346
local instance : Fact (Nat.Prime 562019) := ⟨Elkies28.K28Q071.datum300.prime⟩
noncomputable def split : SplitData 562019 where
  t0 := Elkies28.K28Q071.datum300.translatedRoot
  t1 := Elkies28.K28Q071.datum301.translatedRoot
  t2 := Elkies28.K28Q071.datum302.translatedRoot
  exponent := Elkies28.K28Q071.datum300.exponent
  root0 := Elkies28.K28Q071.datum300.root
  root1 := Elkies28.K28Q071.datum301.root
  root2 := Elkies28.K28Q071.datum302.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141346)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46117, by decide⟩ ⟨46118, by decide⟩ ⟨46119, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141346) = [(46117, 2), (46118, 2), (46119, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum300 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum301 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum302 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q071.datum300 (mem230 Elkies28.K28Q071.datum300 hm0) ⟨46117, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum301 (mem230 Elkies28.K28Q071.datum301 hm1) ⟨46118, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum302 (mem230 Elkies28.K28Q071.datum302 hm2) ⟨46119, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141346

namespace Row141347
local instance : Fact (Nat.Prime 562091) := ⟨Elkies28.K28Q071.datum304.prime⟩
noncomputable def split : SplitData 562091 where
  t0 := Elkies28.K28Q071.datum304.translatedRoot
  t1 := Elkies28.K28Q071.datum305.translatedRoot
  t2 := Elkies28.K28Q071.datum306.translatedRoot
  exponent := Elkies28.K28Q071.datum304.exponent
  root0 := Elkies28.K28Q071.datum304.root
  root1 := Elkies28.K28Q071.datum305.root
  root2 := Elkies28.K28Q071.datum306.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141347)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46121, by decide⟩ ⟨46122, by decide⟩ ⟨46123, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141347) = [(46121, 2), (46122, 2), (46123, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum304 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum305 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum306 ∈ Elkies28.K28C230.rawData := by simp [Elkies28.K28C230.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q071.datum304 (mem230 Elkies28.K28Q071.datum304 hm0) ⟨46121, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum305 (mem230 Elkies28.K28Q071.datum305 hm1) ⟨46122, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q071.datum306 (mem230 Elkies28.K28Q071.datum306 hm2) ⟨46123, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141347

def part000 : List (Fin 149155) := [rowFin 141248, rowFin 141249, rowFin 141250, rowFin 141251, rowFin 141252, rowFin 141253, rowFin 141254, rowFin 141255, rowFin 141256, rowFin 141257]

def part001 : List (Fin 149155) := [rowFin 141258, rowFin 141259, rowFin 141260, rowFin 141261, rowFin 141262, rowFin 141263, rowFin 141264, rowFin 141265, rowFin 141266, rowFin 141267]

def part002 : List (Fin 149155) := [rowFin 141268, rowFin 141269, rowFin 141270, rowFin 141271, rowFin 141272, rowFin 141273, rowFin 141274, rowFin 141275, rowFin 141276, rowFin 141277]

def part003 : List (Fin 149155) := [rowFin 141278, rowFin 141279, rowFin 141280, rowFin 141281, rowFin 141282, rowFin 141283, rowFin 141284, rowFin 141285, rowFin 141286, rowFin 141287]

def part004 : List (Fin 149155) := [rowFin 141288, rowFin 141289, rowFin 141290, rowFin 141291, rowFin 141292, rowFin 141293, rowFin 141294, rowFin 141295, rowFin 141296, rowFin 141297]

def part005 : List (Fin 149155) := [rowFin 141298, rowFin 141299, rowFin 141300, rowFin 141301, rowFin 141302, rowFin 141303, rowFin 141304, rowFin 141305, rowFin 141306, rowFin 141307]

def part006 : List (Fin 149155) := [rowFin 141308, rowFin 141309, rowFin 141310, rowFin 141311, rowFin 141312, rowFin 141313, rowFin 141314, rowFin 141315, rowFin 141316, rowFin 141317]

def part007 : List (Fin 149155) := [rowFin 141318, rowFin 141319, rowFin 141320, rowFin 141321, rowFin 141322, rowFin 141323, rowFin 141324, rowFin 141325, rowFin 141326, rowFin 141327]

def part008 : List (Fin 149155) := [rowFin 141328, rowFin 141329, rowFin 141330, rowFin 141331, rowFin 141332, rowFin 141333, rowFin 141334, rowFin 141335, rowFin 141336, rowFin 141337]

def part009 : List (Fin 149155) := [rowFin 141338, rowFin 141339, rowFin 141340, rowFin 141341, rowFin 141342, rowFin 141343, rowFin 141344, rowFin 141345, rowFin 141346, rowFin 141347]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141248.done (And.intro Row141249.done (And.intro Row141250.done (And.intro Row141251.done (And.intro Row141252.done (And.intro Row141253.done (And.intro Row141254.done (And.intro Row141255.done (And.intro Row141256.done (Row141257.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141258.done (And.intro Row141259.done (And.intro Row141260.done (And.intro Row141261.done (And.intro Row141262.done (And.intro Row141263.done (And.intro Row141264.done (And.intro Row141265.done (And.intro Row141266.done (Row141267.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141268.done (And.intro Row141269.done (And.intro Row141270.done (And.intro Row141271.done (And.intro Row141272.done (And.intro Row141273.done (And.intro Row141274.done (And.intro Row141275.done (And.intro Row141276.done (Row141277.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141278.done (And.intro Row141279.done (And.intro Row141280.done (And.intro Row141281.done (And.intro Row141282.done (And.intro Row141283.done (And.intro Row141284.done (And.intro Row141285.done (And.intro Row141286.done (Row141287.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141288.done (And.intro Row141289.done (And.intro Row141290.done (And.intro Row141291.done (And.intro Row141292.done (And.intro Row141293.done (And.intro Row141294.done (And.intro Row141295.done (And.intro Row141296.done (Row141297.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141298.done (And.intro Row141299.done (And.intro Row141300.done (And.intro Row141301.done (And.intro Row141302.done (And.intro Row141303.done (And.intro Row141304.done (And.intro Row141305.done (And.intro Row141306.done (Row141307.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141308.done (And.intro Row141309.done (And.intro Row141310.done (And.intro Row141311.done (And.intro Row141312.done (And.intro Row141313.done (And.intro Row141314.done (And.intro Row141315.done (And.intro Row141316.done (Row141317.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141318.done (And.intro Row141319.done (And.intro Row141320.done (And.intro Row141321.done (And.intro Row141322.done (And.intro Row141323.done (And.intro Row141324.done (And.intro Row141325.done (And.intro Row141326.done (Row141327.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141328.done (And.intro Row141329.done (And.intro Row141330.done (And.intro Row141331.done (And.intro Row141332.done (And.intro Row141333.done (And.intro Row141334.done (And.intro Row141335.done (And.intro Row141336.done (Row141337.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141338.done (And.intro Row141339.done (And.intro Row141340.done (And.intro Row141341.done (And.intro Row141342.done (And.intro Row141343.done (And.intro Row141344.done (And.intro Row141345.done (And.intro Row141346.done (Row141347.done)))))))))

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
end Elkies28.ScalarShards.G077
