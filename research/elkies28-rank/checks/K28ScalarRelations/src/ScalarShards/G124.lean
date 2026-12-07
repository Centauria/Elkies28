import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Z026

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G124
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem368 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C368.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N005.rawData,
    Elkies28.K28T00N046.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))))))))))))

private lemma mem369 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C369.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N005.rawData,
    Elkies28.K28T00N046.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))

private lemma mem370 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C370.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N005.rawData,
    Elkies28.K28T00N046.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))

private lemma mem371 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C371.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N005.rawData,
    Elkies28.K28T00N046.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))

namespace Row145948
local instance : Fact (Nat.Prime 934487) := ⟨Elkies28.K28Z026.datum286.prime⟩
noncomputable def split : SplitData 934487 where
  t0 := Elkies28.K28Z026.datum286.translatedRoot
  t1 := Elkies28.K28Z026.datum287.translatedRoot
  t2 := Elkies28.K28Z026.datum288.translatedRoot
  exponent := Elkies28.K28Z026.datum286.exponent
  root0 := Elkies28.K28Z026.datum286.root
  root1 := Elkies28.K28Z026.datum287.root
  root2 := Elkies28.K28Z026.datum288.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145948)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73703, by decide⟩ ⟨73704, by decide⟩ ⟨73705, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145948) = [(73703, 2), (73704, 2), (73705, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum286 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum287 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum288 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum286 (mem368 Elkies28.K28Z026.datum286 hm0) ⟨73703, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum287 (mem368 Elkies28.K28Z026.datum287 hm1) ⟨73704, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum288 (mem368 Elkies28.K28Z026.datum288 hm2) ⟨73705, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145948

namespace Row145949
local instance : Fact (Nat.Prime 934561) := ⟨Elkies28.K28Z026.datum295.prime⟩
noncomputable def split : SplitData 934561 where
  t0 := Elkies28.K28Z026.datum295.translatedRoot
  t1 := Elkies28.K28Z026.datum296.translatedRoot
  t2 := Elkies28.K28Z026.datum297.translatedRoot
  exponent := Elkies28.K28Z026.datum295.exponent
  root0 := Elkies28.K28Z026.datum295.root
  root1 := Elkies28.K28Z026.datum296.root
  root2 := Elkies28.K28Z026.datum297.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145949)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73712, by decide⟩ ⟨73713, by decide⟩ ⟨73714, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145949) = [(73712, 2), (73713, 2), (73714, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum295 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum296 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum297 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum295 (mem368 Elkies28.K28Z026.datum295 hm0) ⟨73712, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum296 (mem368 Elkies28.K28Z026.datum296 hm1) ⟨73713, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum297 (mem368 Elkies28.K28Z026.datum297 hm2) ⟨73714, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145949

namespace Row145950
local instance : Fact (Nat.Prime 934639) := ⟨Elkies28.K28Z026.datum301.prime⟩
noncomputable def split : SplitData 934639 where
  t0 := Elkies28.K28Z026.datum301.translatedRoot
  t1 := Elkies28.K28Z026.datum302.translatedRoot
  t2 := Elkies28.K28Z026.datum303.translatedRoot
  exponent := Elkies28.K28Z026.datum301.exponent
  root0 := Elkies28.K28Z026.datum301.root
  root1 := Elkies28.K28Z026.datum302.root
  root2 := Elkies28.K28Z026.datum303.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145950)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73718, by decide⟩ ⟨73719, by decide⟩ ⟨73720, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145950) = [(73718, 2), (73719, 2), (73720, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum301 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum302 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum303 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum301 (mem368 Elkies28.K28Z026.datum301 hm0) ⟨73718, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum302 (mem368 Elkies28.K28Z026.datum302 hm1) ⟨73719, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum303 (mem368 Elkies28.K28Z026.datum303 hm2) ⟨73720, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145950

namespace Row145951
local instance : Fact (Nat.Prime 934721) := ⟨Elkies28.K28Z026.datum305.prime⟩
noncomputable def split : SplitData 934721 where
  t0 := Elkies28.K28Z026.datum305.translatedRoot
  t1 := Elkies28.K28Z026.datum306.translatedRoot
  t2 := Elkies28.K28Z026.datum307.translatedRoot
  exponent := Elkies28.K28Z026.datum305.exponent
  root0 := Elkies28.K28Z026.datum305.root
  root1 := Elkies28.K28Z026.datum306.root
  root2 := Elkies28.K28Z026.datum307.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145951)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73722, by decide⟩ ⟨73723, by decide⟩ ⟨73724, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145951) = [(73722, 2), (73723, 2), (73724, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum305 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum306 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum307 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum305 (mem368 Elkies28.K28Z026.datum305 hm0) ⟨73722, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum306 (mem368 Elkies28.K28Z026.datum306 hm1) ⟨73723, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum307 (mem368 Elkies28.K28Z026.datum307 hm2) ⟨73724, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145951

namespace Row145952
local instance : Fact (Nat.Prime 934723) := ⟨Elkies28.K28Z026.datum308.prime⟩
noncomputable def split : SplitData 934723 where
  t0 := Elkies28.K28Z026.datum308.translatedRoot
  t1 := Elkies28.K28Z026.datum309.translatedRoot
  t2 := Elkies28.K28Z026.datum310.translatedRoot
  exponent := Elkies28.K28Z026.datum308.exponent
  root0 := Elkies28.K28Z026.datum308.root
  root1 := Elkies28.K28Z026.datum309.root
  root2 := Elkies28.K28Z026.datum310.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145952)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73725, by decide⟩ ⟨73726, by decide⟩ ⟨73727, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145952) = [(73725, 2), (73726, 2), (73727, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum308 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum309 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum310 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum308 (mem368 Elkies28.K28Z026.datum308 hm0) ⟨73725, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum309 (mem368 Elkies28.K28Z026.datum309 hm1) ⟨73726, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum310 (mem368 Elkies28.K28Z026.datum310 hm2) ⟨73727, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145952

namespace Row145953
local instance : Fact (Nat.Prime 934811) := ⟨Elkies28.K28Z026.datum315.prime⟩
noncomputable def split : SplitData 934811 where
  t0 := Elkies28.K28Z026.datum315.translatedRoot
  t1 := Elkies28.K28Z026.datum316.translatedRoot
  t2 := Elkies28.K28Z026.datum317.translatedRoot
  exponent := Elkies28.K28Z026.datum315.exponent
  root0 := Elkies28.K28Z026.datum315.root
  root1 := Elkies28.K28Z026.datum316.root
  root2 := Elkies28.K28Z026.datum317.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145953)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73732, by decide⟩ ⟨73733, by decide⟩ ⟨73734, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145953) = [(73732, 2), (73733, 2), (73734, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum315 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum316 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum317 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum315 (mem368 Elkies28.K28Z026.datum315 hm0) ⟨73732, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum316 (mem368 Elkies28.K28Z026.datum316 hm1) ⟨73733, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum317 (mem368 Elkies28.K28Z026.datum317 hm2) ⟨73734, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145953

namespace Row145954
local instance : Fact (Nat.Prime 934861) := ⟨Elkies28.K28Z026.datum319.prime⟩
noncomputable def split : SplitData 934861 where
  t0 := Elkies28.K28Z026.datum319.translatedRoot
  t1 := Elkies28.K28Z026.datum320.translatedRoot
  t2 := Elkies28.K28Z026.datum321.translatedRoot
  exponent := Elkies28.K28Z026.datum319.exponent
  root0 := Elkies28.K28Z026.datum319.root
  root1 := Elkies28.K28Z026.datum320.root
  root2 := Elkies28.K28Z026.datum321.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145954)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73736, by decide⟩ ⟨73737, by decide⟩ ⟨73738, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145954) = [(73736, 2), (73737, 2), (73738, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum319 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum320 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum321 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum319 (mem368 Elkies28.K28Z026.datum319 hm0) ⟨73736, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum320 (mem368 Elkies28.K28Z026.datum320 hm1) ⟨73737, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum321 (mem368 Elkies28.K28Z026.datum321 hm2) ⟨73738, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145954

namespace Row145955
local instance : Fact (Nat.Prime 934883) := ⟨Elkies28.K28Z026.datum322.prime⟩
noncomputable def split : SplitData 934883 where
  t0 := Elkies28.K28Z026.datum322.translatedRoot
  t1 := Elkies28.K28Z026.datum323.translatedRoot
  t2 := Elkies28.K28Z026.datum324.translatedRoot
  exponent := Elkies28.K28Z026.datum322.exponent
  root0 := Elkies28.K28Z026.datum322.root
  root1 := Elkies28.K28Z026.datum323.root
  root2 := Elkies28.K28Z026.datum324.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145955)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73739, by decide⟩ ⟨73740, by decide⟩ ⟨73741, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145955) = [(73739, 2), (73740, 2), (73741, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum322 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum323 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum324 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum322 (mem368 Elkies28.K28Z026.datum322 hm0) ⟨73739, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum323 (mem368 Elkies28.K28Z026.datum323 hm1) ⟨73740, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum324 (mem368 Elkies28.K28Z026.datum324 hm2) ⟨73741, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145955

namespace Row145956
local instance : Fact (Nat.Prime 934897) := ⟨Elkies28.K28Z026.datum327.prime⟩
noncomputable def split : SplitData 934897 where
  t0 := Elkies28.K28Z026.datum327.translatedRoot
  t1 := Elkies28.K28Z026.datum328.translatedRoot
  t2 := Elkies28.K28Z026.datum329.translatedRoot
  exponent := Elkies28.K28Z026.datum327.exponent
  root0 := Elkies28.K28Z026.datum327.root
  root1 := Elkies28.K28Z026.datum328.root
  root2 := Elkies28.K28Z026.datum329.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145956)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73744, by decide⟩ ⟨73745, by decide⟩ ⟨73746, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145956) = [(73744, 2), (73745, 2), (73746, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum327 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum328 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum329 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum327 (mem368 Elkies28.K28Z026.datum327 hm0) ⟨73744, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum328 (mem368 Elkies28.K28Z026.datum328 hm1) ⟨73745, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum329 (mem368 Elkies28.K28Z026.datum329 hm2) ⟨73746, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145956

namespace Row145957
local instance : Fact (Nat.Prime 934943) := ⟨Elkies28.K28Z026.datum333.prime⟩
noncomputable def split : SplitData 934943 where
  t0 := Elkies28.K28Z026.datum333.translatedRoot
  t1 := Elkies28.K28Z026.datum334.translatedRoot
  t2 := Elkies28.K28Z026.datum335.translatedRoot
  exponent := Elkies28.K28Z026.datum333.exponent
  root0 := Elkies28.K28Z026.datum333.root
  root1 := Elkies28.K28Z026.datum334.root
  root2 := Elkies28.K28Z026.datum335.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145957)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73750, by decide⟩ ⟨73751, by decide⟩ ⟨73752, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145957) = [(73750, 2), (73751, 2), (73752, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum333 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum334 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum335 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum333 (mem368 Elkies28.K28Z026.datum333 hm0) ⟨73750, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum334 (mem368 Elkies28.K28Z026.datum334 hm1) ⟨73751, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum335 (mem368 Elkies28.K28Z026.datum335 hm2) ⟨73752, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145957

namespace Row145958
local instance : Fact (Nat.Prime 935023) := ⟨Elkies28.K28Z026.datum340.prime⟩
noncomputable def split : SplitData 935023 where
  t0 := Elkies28.K28Z026.datum340.translatedRoot
  t1 := Elkies28.K28Z026.datum341.translatedRoot
  t2 := Elkies28.K28Z026.datum342.translatedRoot
  exponent := Elkies28.K28Z026.datum340.exponent
  root0 := Elkies28.K28Z026.datum340.root
  root1 := Elkies28.K28Z026.datum341.root
  root2 := Elkies28.K28Z026.datum342.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145958)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73757, by decide⟩ ⟨73758, by decide⟩ ⟨73759, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145958) = [(73757, 2), (73758, 2), (73759, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum340 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum341 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum342 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum340 (mem368 Elkies28.K28Z026.datum340 hm0) ⟨73757, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum341 (mem368 Elkies28.K28Z026.datum341 hm1) ⟨73758, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum342 (mem368 Elkies28.K28Z026.datum342 hm2) ⟨73759, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145958

namespace Row145959
local instance : Fact (Nat.Prime 935303) := ⟨Elkies28.K28Z026.datum355.prime⟩
noncomputable def split : SplitData 935303 where
  t0 := Elkies28.K28Z026.datum355.translatedRoot
  t1 := Elkies28.K28Z026.datum356.translatedRoot
  t2 := Elkies28.K28Z026.datum357.translatedRoot
  exponent := Elkies28.K28Z026.datum355.exponent
  root0 := Elkies28.K28Z026.datum355.root
  root1 := Elkies28.K28Z026.datum356.root
  root2 := Elkies28.K28Z026.datum357.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145959)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73772, by decide⟩ ⟨73773, by decide⟩ ⟨73774, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145959) = [(73772, 2), (73773, 2), (73774, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum355 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum356 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum357 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum355 (mem368 Elkies28.K28Z026.datum355 hm0) ⟨73772, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum356 (mem368 Elkies28.K28Z026.datum356 hm1) ⟨73773, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum357 (mem368 Elkies28.K28Z026.datum357 hm2) ⟨73774, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145959

namespace Row145960
local instance : Fact (Nat.Prime 935353) := ⟨Elkies28.K28Z026.datum359.prime⟩
noncomputable def split : SplitData 935353 where
  t0 := Elkies28.K28Z026.datum359.translatedRoot
  t1 := Elkies28.K28Z026.datum360.translatedRoot
  t2 := Elkies28.K28Z026.datum361.translatedRoot
  exponent := Elkies28.K28Z026.datum359.exponent
  root0 := Elkies28.K28Z026.datum359.root
  root1 := Elkies28.K28Z026.datum360.root
  root2 := Elkies28.K28Z026.datum361.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145960)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73776, by decide⟩ ⟨73777, by decide⟩ ⟨73778, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145960) = [(73776, 2), (73777, 2), (73778, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum359 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum360 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum361 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum359 (mem368 Elkies28.K28Z026.datum359 hm0) ⟨73776, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum360 (mem368 Elkies28.K28Z026.datum360 hm1) ⟨73777, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum361 (mem368 Elkies28.K28Z026.datum361 hm2) ⟨73778, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145960

namespace Row145961
local instance : Fact (Nat.Prime 935393) := ⟨Elkies28.K28Z026.datum365.prime⟩
noncomputable def split : SplitData 935393 where
  t0 := Elkies28.K28Z026.datum365.translatedRoot
  t1 := Elkies28.K28Z026.datum366.translatedRoot
  t2 := Elkies28.K28Z026.datum367.translatedRoot
  exponent := Elkies28.K28Z026.datum365.exponent
  root0 := Elkies28.K28Z026.datum365.root
  root1 := Elkies28.K28Z026.datum366.root
  root2 := Elkies28.K28Z026.datum367.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145961)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73782, by decide⟩ ⟨73783, by decide⟩ ⟨73784, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145961) = [(73782, 2), (73783, 2), (73784, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum365 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum366 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum367 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum365 (mem368 Elkies28.K28Z026.datum365 hm0) ⟨73782, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum366 (mem368 Elkies28.K28Z026.datum366 hm1) ⟨73783, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum367 (mem368 Elkies28.K28Z026.datum367 hm2) ⟨73784, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145961

namespace Row145962
local instance : Fact (Nat.Prime 935639) := ⟨Elkies28.K28Z026.datum377.prime⟩
noncomputable def split : SplitData 935639 where
  t0 := Elkies28.K28Z026.datum377.translatedRoot
  t1 := Elkies28.K28Z026.datum378.translatedRoot
  t2 := Elkies28.K28Z026.datum379.translatedRoot
  exponent := Elkies28.K28Z026.datum377.exponent
  root0 := Elkies28.K28Z026.datum377.root
  root1 := Elkies28.K28Z026.datum378.root
  root2 := Elkies28.K28Z026.datum379.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145962)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73794, by decide⟩ ⟨73795, by decide⟩ ⟨73796, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145962) = [(73794, 2), (73795, 2), (73796, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum377 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum378 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum379 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum377 (mem368 Elkies28.K28Z026.datum377 hm0) ⟨73794, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum378 (mem368 Elkies28.K28Z026.datum378 hm1) ⟨73795, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum379 (mem368 Elkies28.K28Z026.datum379 hm2) ⟨73796, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145962

namespace Row145963
local instance : Fact (Nat.Prime 935651) := ⟨Elkies28.K28Z026.datum380.prime⟩
noncomputable def split : SplitData 935651 where
  t0 := Elkies28.K28Z026.datum380.translatedRoot
  t1 := Elkies28.K28Z026.datum381.translatedRoot
  t2 := Elkies28.K28Z026.datum382.translatedRoot
  exponent := Elkies28.K28Z026.datum380.exponent
  root0 := Elkies28.K28Z026.datum380.root
  root1 := Elkies28.K28Z026.datum381.root
  root2 := Elkies28.K28Z026.datum382.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145963)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73797, by decide⟩ ⟨73798, by decide⟩ ⟨73799, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145963) = [(73797, 2), (73798, 2), (73799, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum380 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum381 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum382 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum380 (mem368 Elkies28.K28Z026.datum380 hm0) ⟨73797, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum381 (mem368 Elkies28.K28Z026.datum381 hm1) ⟨73798, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum382 (mem368 Elkies28.K28Z026.datum382 hm2) ⟨73799, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145963

namespace Row145964
local instance : Fact (Nat.Prime 935653) := ⟨Elkies28.K28Z026.datum383.prime⟩
noncomputable def split : SplitData 935653 where
  t0 := Elkies28.K28Z026.datum383.translatedRoot
  t1 := Elkies28.K28Z026.datum384.translatedRoot
  t2 := Elkies28.K28Z026.datum385.translatedRoot
  exponent := Elkies28.K28Z026.datum383.exponent
  root0 := Elkies28.K28Z026.datum383.root
  root1 := Elkies28.K28Z026.datum384.root
  root2 := Elkies28.K28Z026.datum385.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145964)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73800, by decide⟩ ⟨73801, by decide⟩ ⟨73802, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145964) = [(73800, 2), (73801, 2), (73802, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum383 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum384 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum385 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum383 (mem369 Elkies28.K28Z026.datum383 hm0) ⟨73800, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum384 (mem369 Elkies28.K28Z026.datum384 hm1) ⟨73801, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum385 (mem369 Elkies28.K28Z026.datum385 hm2) ⟨73802, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145964

namespace Row145965
local instance : Fact (Nat.Prime 935699) := ⟨Elkies28.K28Z026.datum386.prime⟩
noncomputable def split : SplitData 935699 where
  t0 := Elkies28.K28Z026.datum386.translatedRoot
  t1 := Elkies28.K28Z026.datum387.translatedRoot
  t2 := Elkies28.K28Z026.datum388.translatedRoot
  exponent := Elkies28.K28Z026.datum386.exponent
  root0 := Elkies28.K28Z026.datum386.root
  root1 := Elkies28.K28Z026.datum387.root
  root2 := Elkies28.K28Z026.datum388.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145965)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73803, by decide⟩ ⟨73804, by decide⟩ ⟨73805, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145965) = [(73803, 2), (73804, 2), (73805, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum386 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum387 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum388 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum386 (mem369 Elkies28.K28Z026.datum386 hm0) ⟨73803, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum387 (mem369 Elkies28.K28Z026.datum387 hm1) ⟨73804, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum388 (mem369 Elkies28.K28Z026.datum388 hm2) ⟨73805, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145965

namespace Row145966
local instance : Fact (Nat.Prime 935761) := ⟨Elkies28.K28Z026.datum391.prime⟩
noncomputable def split : SplitData 935761 where
  t0 := Elkies28.K28Z026.datum391.translatedRoot
  t1 := Elkies28.K28Z026.datum392.translatedRoot
  t2 := Elkies28.K28Z026.datum393.translatedRoot
  exponent := Elkies28.K28Z026.datum391.exponent
  root0 := Elkies28.K28Z026.datum391.root
  root1 := Elkies28.K28Z026.datum392.root
  root2 := Elkies28.K28Z026.datum393.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145966)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73808, by decide⟩ ⟨73809, by decide⟩ ⟨73810, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145966) = [(73808, 2), (73809, 2), (73810, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum391 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum392 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum393 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum391 (mem369 Elkies28.K28Z026.datum391 hm0) ⟨73808, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum392 (mem369 Elkies28.K28Z026.datum392 hm1) ⟨73809, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum393 (mem369 Elkies28.K28Z026.datum393 hm2) ⟨73810, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145966

namespace Row145967
local instance : Fact (Nat.Prime 935777) := ⟨Elkies28.K28Z026.datum395.prime⟩
noncomputable def split : SplitData 935777 where
  t0 := Elkies28.K28Z026.datum395.translatedRoot
  t1 := Elkies28.K28Z026.datum396.translatedRoot
  t2 := Elkies28.K28Z026.datum397.translatedRoot
  exponent := Elkies28.K28Z026.datum395.exponent
  root0 := Elkies28.K28Z026.datum395.root
  root1 := Elkies28.K28Z026.datum396.root
  root2 := Elkies28.K28Z026.datum397.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145967)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73812, by decide⟩ ⟨73813, by decide⟩ ⟨73814, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145967) = [(73812, 2), (73813, 2), (73814, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum395 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum396 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum397 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum395 (mem369 Elkies28.K28Z026.datum395 hm0) ⟨73812, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum396 (mem369 Elkies28.K28Z026.datum396 hm1) ⟨73813, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum397 (mem369 Elkies28.K28Z026.datum397 hm2) ⟨73814, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145967

namespace Row145968
local instance : Fact (Nat.Prime 935843) := ⟨Elkies28.K28Z026.datum400.prime⟩
noncomputable def split : SplitData 935843 where
  t0 := Elkies28.K28Z026.datum400.translatedRoot
  t1 := Elkies28.K28Z026.datum401.translatedRoot
  t2 := Elkies28.K28Z026.datum402.translatedRoot
  exponent := Elkies28.K28Z026.datum400.exponent
  root0 := Elkies28.K28Z026.datum400.root
  root1 := Elkies28.K28Z026.datum401.root
  root2 := Elkies28.K28Z026.datum402.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145968)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73817, by decide⟩ ⟨73818, by decide⟩ ⟨73819, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145968) = [(73817, 2), (73818, 2), (73819, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum400 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum401 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum402 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum400 (mem369 Elkies28.K28Z026.datum400 hm0) ⟨73817, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum401 (mem369 Elkies28.K28Z026.datum401 hm1) ⟨73818, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum402 (mem369 Elkies28.K28Z026.datum402 hm2) ⟨73819, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145968

namespace Row145969
local instance : Fact (Nat.Prime 936007) := ⟨Elkies28.K28Z026.datum405.prime⟩
noncomputable def split : SplitData 936007 where
  t0 := Elkies28.K28Z026.datum405.translatedRoot
  t1 := Elkies28.K28Z026.datum406.translatedRoot
  t2 := Elkies28.K28Z026.datum407.translatedRoot
  exponent := Elkies28.K28Z026.datum405.exponent
  root0 := Elkies28.K28Z026.datum405.root
  root1 := Elkies28.K28Z026.datum406.root
  root2 := Elkies28.K28Z026.datum407.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145969)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73822, by decide⟩ ⟨73823, by decide⟩ ⟨73824, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145969) = [(73822, 2), (73823, 2), (73824, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum405 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum406 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum407 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum405 (mem369 Elkies28.K28Z026.datum405 hm0) ⟨73822, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum406 (mem369 Elkies28.K28Z026.datum406 hm1) ⟨73823, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum407 (mem369 Elkies28.K28Z026.datum407 hm2) ⟨73824, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145969

namespace Row145970
local instance : Fact (Nat.Prime 936197) := ⟨Elkies28.K28Z026.datum415.prime⟩
noncomputable def split : SplitData 936197 where
  t0 := Elkies28.K28Z026.datum415.translatedRoot
  t1 := Elkies28.K28Z026.datum416.translatedRoot
  t2 := Elkies28.K28Z026.datum417.translatedRoot
  exponent := Elkies28.K28Z026.datum415.exponent
  root0 := Elkies28.K28Z026.datum415.root
  root1 := Elkies28.K28Z026.datum416.root
  root2 := Elkies28.K28Z026.datum417.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145970)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73832, by decide⟩ ⟨73833, by decide⟩ ⟨73834, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145970) = [(73832, 2), (73833, 2), (73834, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum415 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum416 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum417 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum415 (mem369 Elkies28.K28Z026.datum415 hm0) ⟨73832, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum416 (mem369 Elkies28.K28Z026.datum416 hm1) ⟨73833, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum417 (mem369 Elkies28.K28Z026.datum417 hm2) ⟨73834, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145970

namespace Row145971
local instance : Fact (Nat.Prime 936203) := ⟨Elkies28.K28Z026.datum418.prime⟩
noncomputable def split : SplitData 936203 where
  t0 := Elkies28.K28Z026.datum418.translatedRoot
  t1 := Elkies28.K28Z026.datum419.translatedRoot
  t2 := Elkies28.K28Z026.datum420.translatedRoot
  exponent := Elkies28.K28Z026.datum418.exponent
  root0 := Elkies28.K28Z026.datum418.root
  root1 := Elkies28.K28Z026.datum419.root
  root2 := Elkies28.K28Z026.datum420.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145971)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73835, by decide⟩ ⟨73836, by decide⟩ ⟨73837, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145971) = [(73835, 2), (73836, 2), (73837, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum418 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum419 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum420 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum418 (mem369 Elkies28.K28Z026.datum418 hm0) ⟨73835, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum419 (mem369 Elkies28.K28Z026.datum419 hm1) ⟨73836, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum420 (mem369 Elkies28.K28Z026.datum420 hm2) ⟨73837, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145971

namespace Row145972
local instance : Fact (Nat.Prime 936223) := ⟨Elkies28.K28Z026.datum421.prime⟩
noncomputable def split : SplitData 936223 where
  t0 := Elkies28.K28Z026.datum421.translatedRoot
  t1 := Elkies28.K28Z026.datum422.translatedRoot
  t2 := Elkies28.K28Z026.datum423.translatedRoot
  exponent := Elkies28.K28Z026.datum421.exponent
  root0 := Elkies28.K28Z026.datum421.root
  root1 := Elkies28.K28Z026.datum422.root
  root2 := Elkies28.K28Z026.datum423.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145972)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73838, by decide⟩ ⟨73839, by decide⟩ ⟨73840, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145972) = [(73838, 2), (73839, 2), (73840, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum421 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum422 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum423 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum421 (mem369 Elkies28.K28Z026.datum421 hm0) ⟨73838, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum422 (mem369 Elkies28.K28Z026.datum422 hm1) ⟨73839, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum423 (mem369 Elkies28.K28Z026.datum423 hm2) ⟨73840, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145972

namespace Row145973
local instance : Fact (Nat.Prime 936281) := ⟨Elkies28.K28Z026.datum426.prime⟩
noncomputable def split : SplitData 936281 where
  t0 := Elkies28.K28Z026.datum426.translatedRoot
  t1 := Elkies28.K28Z026.datum427.translatedRoot
  t2 := Elkies28.K28Z026.datum428.translatedRoot
  exponent := Elkies28.K28Z026.datum426.exponent
  root0 := Elkies28.K28Z026.datum426.root
  root1 := Elkies28.K28Z026.datum427.root
  root2 := Elkies28.K28Z026.datum428.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145973)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73843, by decide⟩ ⟨73844, by decide⟩ ⟨73845, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145973) = [(73843, 2), (73844, 2), (73845, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum426 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum427 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum428 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum426 (mem369 Elkies28.K28Z026.datum426 hm0) ⟨73843, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum427 (mem369 Elkies28.K28Z026.datum427 hm1) ⟨73844, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum428 (mem369 Elkies28.K28Z026.datum428 hm2) ⟨73845, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145973

namespace Row145974
local instance : Fact (Nat.Prime 936493) := ⟨Elkies28.K28Z026.datum436.prime⟩
noncomputable def split : SplitData 936493 where
  t0 := Elkies28.K28Z026.datum436.translatedRoot
  t1 := Elkies28.K28Z026.datum437.translatedRoot
  t2 := Elkies28.K28Z026.datum438.translatedRoot
  exponent := Elkies28.K28Z026.datum436.exponent
  root0 := Elkies28.K28Z026.datum436.root
  root1 := Elkies28.K28Z026.datum437.root
  root2 := Elkies28.K28Z026.datum438.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145974)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73853, by decide⟩ ⟨73854, by decide⟩ ⟨73855, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145974) = [(73853, 2), (73854, 2), (73855, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum436 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum437 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum438 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum436 (mem369 Elkies28.K28Z026.datum436 hm0) ⟨73853, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum437 (mem369 Elkies28.K28Z026.datum437 hm1) ⟨73854, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum438 (mem369 Elkies28.K28Z026.datum438 hm2) ⟨73855, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145974

namespace Row145975
local instance : Fact (Nat.Prime 936539) := ⟨Elkies28.K28Z026.datum442.prime⟩
noncomputable def split : SplitData 936539 where
  t0 := Elkies28.K28Z026.datum442.translatedRoot
  t1 := Elkies28.K28Z026.datum443.translatedRoot
  t2 := Elkies28.K28Z026.datum444.translatedRoot
  exponent := Elkies28.K28Z026.datum442.exponent
  root0 := Elkies28.K28Z026.datum442.root
  root1 := Elkies28.K28Z026.datum443.root
  root2 := Elkies28.K28Z026.datum444.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145975)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73859, by decide⟩ ⟨73860, by decide⟩ ⟨73861, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145975) = [(73859, 2), (73860, 2), (73861, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum442 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum443 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum444 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum442 (mem369 Elkies28.K28Z026.datum442 hm0) ⟨73859, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum443 (mem369 Elkies28.K28Z026.datum443 hm1) ⟨73860, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum444 (mem369 Elkies28.K28Z026.datum444 hm2) ⟨73861, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145975

namespace Row145976
local instance : Fact (Nat.Prime 936557) := ⟨Elkies28.K28Z026.datum445.prime⟩
noncomputable def split : SplitData 936557 where
  t0 := Elkies28.K28Z026.datum445.translatedRoot
  t1 := Elkies28.K28Z026.datum446.translatedRoot
  t2 := Elkies28.K28Z026.datum447.translatedRoot
  exponent := Elkies28.K28Z026.datum445.exponent
  root0 := Elkies28.K28Z026.datum445.root
  root1 := Elkies28.K28Z026.datum446.root
  root2 := Elkies28.K28Z026.datum447.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145976)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73862, by decide⟩ ⟨73863, by decide⟩ ⟨73864, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145976) = [(73862, 2), (73863, 2), (73864, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum445 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum446 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum447 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum445 (mem369 Elkies28.K28Z026.datum445 hm0) ⟨73862, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum446 (mem369 Elkies28.K28Z026.datum446 hm1) ⟨73863, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum447 (mem369 Elkies28.K28Z026.datum447 hm2) ⟨73864, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145976

namespace Row145977
local instance : Fact (Nat.Prime 936667) := ⟨Elkies28.K28Z026.datum452.prime⟩
noncomputable def split : SplitData 936667 where
  t0 := Elkies28.K28Z026.datum452.translatedRoot
  t1 := Elkies28.K28Z026.datum453.translatedRoot
  t2 := Elkies28.K28Z026.datum454.translatedRoot
  exponent := Elkies28.K28Z026.datum452.exponent
  root0 := Elkies28.K28Z026.datum452.root
  root1 := Elkies28.K28Z026.datum453.root
  root2 := Elkies28.K28Z026.datum454.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145977)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73869, by decide⟩ ⟨73870, by decide⟩ ⟨73871, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145977) = [(73869, 2), (73870, 2), (73871, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum452 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum453 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum454 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum452 (mem369 Elkies28.K28Z026.datum452 hm0) ⟨73869, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum453 (mem369 Elkies28.K28Z026.datum453 hm1) ⟨73870, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum454 (mem369 Elkies28.K28Z026.datum454 hm2) ⟨73871, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145977

namespace Row145978
local instance : Fact (Nat.Prime 936697) := ⟨Elkies28.K28Z026.datum457.prime⟩
noncomputable def split : SplitData 936697 where
  t0 := Elkies28.K28Z026.datum457.translatedRoot
  t1 := Elkies28.K28Z026.datum458.translatedRoot
  t2 := Elkies28.K28Z026.datum459.translatedRoot
  exponent := Elkies28.K28Z026.datum457.exponent
  root0 := Elkies28.K28Z026.datum457.root
  root1 := Elkies28.K28Z026.datum458.root
  root2 := Elkies28.K28Z026.datum459.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145978)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73874, by decide⟩ ⟨73875, by decide⟩ ⟨73876, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145978) = [(73874, 2), (73875, 2), (73876, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum457 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum458 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum459 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum457 (mem369 Elkies28.K28Z026.datum457 hm0) ⟨73874, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum458 (mem369 Elkies28.K28Z026.datum458 hm1) ⟨73875, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum459 (mem369 Elkies28.K28Z026.datum459 hm2) ⟨73876, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145978

namespace Row145979
local instance : Fact (Nat.Prime 936713) := ⟨Elkies28.K28Z026.datum461.prime⟩
noncomputable def split : SplitData 936713 where
  t0 := Elkies28.K28Z026.datum461.translatedRoot
  t1 := Elkies28.K28Z026.datum462.translatedRoot
  t2 := Elkies28.K28Z026.datum463.translatedRoot
  exponent := Elkies28.K28Z026.datum461.exponent
  root0 := Elkies28.K28Z026.datum461.root
  root1 := Elkies28.K28Z026.datum462.root
  root2 := Elkies28.K28Z026.datum463.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145979)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73878, by decide⟩ ⟨73879, by decide⟩ ⟨73880, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145979) = [(73878, 2), (73879, 2), (73880, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum461 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum462 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum463 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum461 (mem369 Elkies28.K28Z026.datum461 hm0) ⟨73878, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum462 (mem369 Elkies28.K28Z026.datum462 hm1) ⟨73879, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum463 (mem369 Elkies28.K28Z026.datum463 hm2) ⟨73880, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145979

namespace Row145980
local instance : Fact (Nat.Prime 936811) := ⟨Elkies28.K28Z026.datum467.prime⟩
noncomputable def split : SplitData 936811 where
  t0 := Elkies28.K28Z026.datum467.translatedRoot
  t1 := Elkies28.K28Z026.datum468.translatedRoot
  t2 := Elkies28.K28Z026.datum469.translatedRoot
  exponent := Elkies28.K28Z026.datum467.exponent
  root0 := Elkies28.K28Z026.datum467.root
  root1 := Elkies28.K28Z026.datum468.root
  root2 := Elkies28.K28Z026.datum469.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145980)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73884, by decide⟩ ⟨73885, by decide⟩ ⟨73886, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145980) = [(73884, 2), (73885, 2), (73886, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum467 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum468 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum469 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum467 (mem369 Elkies28.K28Z026.datum467 hm0) ⟨73884, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum468 (mem369 Elkies28.K28Z026.datum468 hm1) ⟨73885, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum469 (mem369 Elkies28.K28Z026.datum469 hm2) ⟨73886, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145980

namespace Row145981
local instance : Fact (Nat.Prime 936869) := ⟨Elkies28.K28Z026.datum471.prime⟩
noncomputable def split : SplitData 936869 where
  t0 := Elkies28.K28Z026.datum471.translatedRoot
  t1 := Elkies28.K28Z026.datum472.translatedRoot
  t2 := Elkies28.K28Z026.datum473.translatedRoot
  exponent := Elkies28.K28Z026.datum471.exponent
  root0 := Elkies28.K28Z026.datum471.root
  root1 := Elkies28.K28Z026.datum472.root
  root2 := Elkies28.K28Z026.datum473.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145981)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73888, by decide⟩ ⟨73889, by decide⟩ ⟨73890, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145981) = [(73888, 2), (73889, 2), (73890, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum471 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum472 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum473 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum471 (mem369 Elkies28.K28Z026.datum471 hm0) ⟨73888, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum472 (mem369 Elkies28.K28Z026.datum472 hm1) ⟨73889, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum473 (mem369 Elkies28.K28Z026.datum473 hm2) ⟨73890, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145981

namespace Row145982
local instance : Fact (Nat.Prime 936941) := ⟨Elkies28.K28Z026.datum478.prime⟩
noncomputable def split : SplitData 936941 where
  t0 := Elkies28.K28Z026.datum478.translatedRoot
  t1 := Elkies28.K28Z026.datum479.translatedRoot
  t2 := Elkies28.K28Z026.datum480.translatedRoot
  exponent := Elkies28.K28Z026.datum478.exponent
  root0 := Elkies28.K28Z026.datum478.root
  root1 := Elkies28.K28Z026.datum479.root
  root2 := Elkies28.K28Z026.datum480.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145982)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73895, by decide⟩ ⟨73896, by decide⟩ ⟨73897, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145982) = [(73895, 2), (73896, 2), (73897, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum478 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum479 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum480 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum478 (mem369 Elkies28.K28Z026.datum478 hm0) ⟨73895, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum479 (mem369 Elkies28.K28Z026.datum479 hm1) ⟨73896, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum480 (mem369 Elkies28.K28Z026.datum480 hm2) ⟨73897, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145982

namespace Row145983
local instance : Fact (Nat.Prime 937463) := ⟨Elkies28.K28Z026.datum496.prime⟩
noncomputable def split : SplitData 937463 where
  t0 := Elkies28.K28Z026.datum496.translatedRoot
  t1 := Elkies28.K28Z026.datum497.translatedRoot
  t2 := Elkies28.K28Z026.datum498.translatedRoot
  exponent := Elkies28.K28Z026.datum496.exponent
  root0 := Elkies28.K28Z026.datum496.root
  root1 := Elkies28.K28Z026.datum497.root
  root2 := Elkies28.K28Z026.datum498.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145983)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73913, by decide⟩ ⟨73914, by decide⟩ ⟨73915, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145983) = [(73913, 2), (73914, 2), (73915, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum496 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum497 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum498 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum496 (mem369 Elkies28.K28Z026.datum496 hm0) ⟨73913, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum497 (mem369 Elkies28.K28Z026.datum497 hm1) ⟨73914, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum498 (mem369 Elkies28.K28Z026.datum498 hm2) ⟨73915, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145983

namespace Row145984
local instance : Fact (Nat.Prime 937571) := ⟨Elkies28.K28Z026.datum504.prime⟩
noncomputable def split : SplitData 937571 where
  t0 := Elkies28.K28Z026.datum504.translatedRoot
  t1 := Elkies28.K28Z026.datum505.translatedRoot
  t2 := Elkies28.K28Z026.datum506.translatedRoot
  exponent := Elkies28.K28Z026.datum504.exponent
  root0 := Elkies28.K28Z026.datum504.root
  root1 := Elkies28.K28Z026.datum505.root
  root2 := Elkies28.K28Z026.datum506.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145984)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73921, by decide⟩ ⟨73922, by decide⟩ ⟨73923, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145984) = [(73921, 2), (73922, 2), (73923, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum504 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum505 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum506 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum504 (mem369 Elkies28.K28Z026.datum504 hm0) ⟨73921, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum505 (mem369 Elkies28.K28Z026.datum505 hm1) ⟨73922, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum506 (mem369 Elkies28.K28Z026.datum506 hm2) ⟨73923, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145984

namespace Row145985
local instance : Fact (Nat.Prime 937679) := ⟨Elkies28.K28Z026.datum512.prime⟩
noncomputable def split : SplitData 937679 where
  t0 := Elkies28.K28Z026.datum512.translatedRoot
  t1 := Elkies28.K28Z026.datum513.translatedRoot
  t2 := Elkies28.K28Z026.datum514.translatedRoot
  exponent := Elkies28.K28Z026.datum512.exponent
  root0 := Elkies28.K28Z026.datum512.root
  root1 := Elkies28.K28Z026.datum513.root
  root2 := Elkies28.K28Z026.datum514.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145985)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73929, by decide⟩ ⟨73930, by decide⟩ ⟨73931, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145985) = [(73929, 2), (73930, 2), (73931, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum512 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum513 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum514 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum512 (mem369 Elkies28.K28Z026.datum512 hm0) ⟨73929, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum513 (mem369 Elkies28.K28Z026.datum513 hm1) ⟨73930, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum514 (mem369 Elkies28.K28Z026.datum514 hm2) ⟨73931, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145985

namespace Row145986
local instance : Fact (Nat.Prime 937949) := ⟨Elkies28.K28Z026.datum524.prime⟩
noncomputable def split : SplitData 937949 where
  t0 := Elkies28.K28Z026.datum524.translatedRoot
  t1 := Elkies28.K28Z026.datum525.translatedRoot
  t2 := Elkies28.K28Z026.datum526.translatedRoot
  exponent := Elkies28.K28Z026.datum524.exponent
  root0 := Elkies28.K28Z026.datum524.root
  root1 := Elkies28.K28Z026.datum525.root
  root2 := Elkies28.K28Z026.datum526.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145986)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73941, by decide⟩ ⟨73942, by decide⟩ ⟨73943, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145986) = [(73941, 2), (73942, 2), (73943, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum524 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum525 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum526 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum524 (mem369 Elkies28.K28Z026.datum524 hm0) ⟨73941, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum525 (mem369 Elkies28.K28Z026.datum525 hm1) ⟨73942, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum526 (mem369 Elkies28.K28Z026.datum526 hm2) ⟨73943, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145986

namespace Row145987
local instance : Fact (Nat.Prime 937969) := ⟨Elkies28.K28Z026.datum527.prime⟩
noncomputable def split : SplitData 937969 where
  t0 := Elkies28.K28Z026.datum527.translatedRoot
  t1 := Elkies28.K28Z026.datum528.translatedRoot
  t2 := Elkies28.K28Z026.datum529.translatedRoot
  exponent := Elkies28.K28Z026.datum527.exponent
  root0 := Elkies28.K28Z026.datum527.root
  root1 := Elkies28.K28Z026.datum528.root
  root2 := Elkies28.K28Z026.datum529.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145987)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73944, by decide⟩ ⟨73945, by decide⟩ ⟨73946, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145987) = [(73944, 2), (73945, 2), (73946, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum527 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum528 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum529 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum527 (mem369 Elkies28.K28Z026.datum527 hm0) ⟨73944, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum528 (mem369 Elkies28.K28Z026.datum528 hm1) ⟨73945, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum529 (mem369 Elkies28.K28Z026.datum529 hm2) ⟨73946, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145987

namespace Row145988
local instance : Fact (Nat.Prime 938059) := ⟨Elkies28.K28Z026.datum536.prime⟩
noncomputable def split : SplitData 938059 where
  t0 := Elkies28.K28Z026.datum536.translatedRoot
  t1 := Elkies28.K28Z026.datum537.translatedRoot
  t2 := Elkies28.K28Z026.datum538.translatedRoot
  exponent := Elkies28.K28Z026.datum536.exponent
  root0 := Elkies28.K28Z026.datum536.root
  root1 := Elkies28.K28Z026.datum537.root
  root2 := Elkies28.K28Z026.datum538.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145988)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73953, by decide⟩ ⟨73954, by decide⟩ ⟨73955, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145988) = [(73953, 2), (73954, 2), (73955, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum536 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum537 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum538 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum536 (mem369 Elkies28.K28Z026.datum536 hm0) ⟨73953, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum537 (mem369 Elkies28.K28Z026.datum537 hm1) ⟨73954, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum538 (mem369 Elkies28.K28Z026.datum538 hm2) ⟨73955, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145988

namespace Row145989
local instance : Fact (Nat.Prime 938071) := ⟨Elkies28.K28Z026.datum539.prime⟩
noncomputable def split : SplitData 938071 where
  t0 := Elkies28.K28Z026.datum539.translatedRoot
  t1 := Elkies28.K28Z026.datum540.translatedRoot
  t2 := Elkies28.K28Z026.datum541.translatedRoot
  exponent := Elkies28.K28Z026.datum539.exponent
  root0 := Elkies28.K28Z026.datum539.root
  root1 := Elkies28.K28Z026.datum540.root
  root2 := Elkies28.K28Z026.datum541.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145989)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73956, by decide⟩ ⟨73957, by decide⟩ ⟨73958, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145989) = [(73956, 2), (73957, 2), (73958, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum539 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum540 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum541 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum539 (mem369 Elkies28.K28Z026.datum539 hm0) ⟨73956, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum540 (mem369 Elkies28.K28Z026.datum540 hm1) ⟨73957, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum541 (mem369 Elkies28.K28Z026.datum541 hm2) ⟨73958, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145989

namespace Row145990
local instance : Fact (Nat.Prime 938183) := ⟨Elkies28.K28Z026.datum544.prime⟩
noncomputable def split : SplitData 938183 where
  t0 := Elkies28.K28Z026.datum544.translatedRoot
  t1 := Elkies28.K28Z026.datum545.translatedRoot
  t2 := Elkies28.K28Z026.datum546.translatedRoot
  exponent := Elkies28.K28Z026.datum544.exponent
  root0 := Elkies28.K28Z026.datum544.root
  root1 := Elkies28.K28Z026.datum545.root
  root2 := Elkies28.K28Z026.datum546.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145990)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73961, by decide⟩ ⟨73962, by decide⟩ ⟨73963, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145990) = [(73961, 2), (73962, 2), (73963, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum544 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum545 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum546 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum544 (mem369 Elkies28.K28Z026.datum544 hm0) ⟨73961, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum545 (mem369 Elkies28.K28Z026.datum545 hm1) ⟨73962, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum546 (mem369 Elkies28.K28Z026.datum546 hm2) ⟨73963, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145990

namespace Row145991
local instance : Fact (Nat.Prime 938219) := ⟨Elkies28.K28Z026.datum547.prime⟩
noncomputable def split : SplitData 938219 where
  t0 := Elkies28.K28Z026.datum547.translatedRoot
  t1 := Elkies28.K28Z026.datum548.translatedRoot
  t2 := Elkies28.K28Z026.datum549.translatedRoot
  exponent := Elkies28.K28Z026.datum547.exponent
  root0 := Elkies28.K28Z026.datum547.root
  root1 := Elkies28.K28Z026.datum548.root
  root2 := Elkies28.K28Z026.datum549.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145991)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73964, by decide⟩ ⟨73965, by decide⟩ ⟨73966, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145991) = [(73964, 2), (73965, 2), (73966, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum547 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum548 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum549 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum547 (mem369 Elkies28.K28Z026.datum547 hm0) ⟨73964, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum548 (mem369 Elkies28.K28Z026.datum548 hm1) ⟨73965, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum549 (mem369 Elkies28.K28Z026.datum549 hm2) ⟨73966, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145991

namespace Row145992
local instance : Fact (Nat.Prime 938323) := ⟨Elkies28.K28Z026.datum555.prime⟩
noncomputable def split : SplitData 938323 where
  t0 := Elkies28.K28Z026.datum555.translatedRoot
  t1 := Elkies28.K28Z026.datum556.translatedRoot
  t2 := Elkies28.K28Z026.datum557.translatedRoot
  exponent := Elkies28.K28Z026.datum555.exponent
  root0 := Elkies28.K28Z026.datum555.root
  root1 := Elkies28.K28Z026.datum556.root
  root2 := Elkies28.K28Z026.datum557.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145992)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73972, by decide⟩ ⟨73973, by decide⟩ ⟨73974, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145992) = [(73972, 2), (73973, 2), (73974, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum555 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum556 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum557 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum555 (mem369 Elkies28.K28Z026.datum555 hm0) ⟨73972, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum556 (mem369 Elkies28.K28Z026.datum556 hm1) ⟨73973, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum557 (mem369 Elkies28.K28Z026.datum557 hm2) ⟨73974, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145992

namespace Row145993
local instance : Fact (Nat.Prime 938347) := ⟨Elkies28.K28Z026.datum559.prime⟩
noncomputable def split : SplitData 938347 where
  t0 := Elkies28.K28Z026.datum559.translatedRoot
  t1 := Elkies28.K28Z026.datum560.translatedRoot
  t2 := Elkies28.K28Z026.datum561.translatedRoot
  exponent := Elkies28.K28Z026.datum559.exponent
  root0 := Elkies28.K28Z026.datum559.root
  root1 := Elkies28.K28Z026.datum560.root
  root2 := Elkies28.K28Z026.datum561.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145993)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73976, by decide⟩ ⟨73977, by decide⟩ ⟨73978, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145993) = [(73976, 2), (73977, 2), (73978, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum559 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum560 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum561 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum559 (mem369 Elkies28.K28Z026.datum559 hm0) ⟨73976, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum560 (mem369 Elkies28.K28Z026.datum560 hm1) ⟨73977, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum561 (mem369 Elkies28.K28Z026.datum561 hm2) ⟨73978, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145993

namespace Row145994
local instance : Fact (Nat.Prime 938351) := ⟨Elkies28.K28Z026.datum562.prime⟩
noncomputable def split : SplitData 938351 where
  t0 := Elkies28.K28Z026.datum562.translatedRoot
  t1 := Elkies28.K28Z026.datum563.translatedRoot
  t2 := Elkies28.K28Z026.datum564.translatedRoot
  exponent := Elkies28.K28Z026.datum562.exponent
  root0 := Elkies28.K28Z026.datum562.root
  root1 := Elkies28.K28Z026.datum563.root
  root2 := Elkies28.K28Z026.datum564.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145994)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73979, by decide⟩ ⟨73980, by decide⟩ ⟨73981, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145994) = [(73979, 2), (73980, 2), (73981, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum562 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum563 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum564 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum562 (mem369 Elkies28.K28Z026.datum562 hm0) ⟨73979, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum563 (mem369 Elkies28.K28Z026.datum563 hm1) ⟨73980, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum564 (mem369 Elkies28.K28Z026.datum564 hm2) ⟨73981, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145994

namespace Row145995
local instance : Fact (Nat.Prime 938359) := ⟨Elkies28.K28Z026.datum565.prime⟩
noncomputable def split : SplitData 938359 where
  t0 := Elkies28.K28Z026.datum565.translatedRoot
  t1 := Elkies28.K28Z026.datum566.translatedRoot
  t2 := Elkies28.K28Z026.datum567.translatedRoot
  exponent := Elkies28.K28Z026.datum565.exponent
  root0 := Elkies28.K28Z026.datum565.root
  root1 := Elkies28.K28Z026.datum566.root
  root2 := Elkies28.K28Z026.datum567.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145995)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73982, by decide⟩ ⟨73983, by decide⟩ ⟨73984, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145995) = [(73982, 2), (73983, 2), (73984, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum565 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum566 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum567 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum565 (mem369 Elkies28.K28Z026.datum565 hm0) ⟨73982, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum566 (mem369 Elkies28.K28Z026.datum566 hm1) ⟨73983, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum567 (mem369 Elkies28.K28Z026.datum567 hm2) ⟨73984, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145995

namespace Row145996
local instance : Fact (Nat.Prime 938437) := ⟨Elkies28.K28Z026.datum571.prime⟩
noncomputable def split : SplitData 938437 where
  t0 := Elkies28.K28Z026.datum571.translatedRoot
  t1 := Elkies28.K28Z026.datum572.translatedRoot
  t2 := Elkies28.K28Z026.datum573.translatedRoot
  exponent := Elkies28.K28Z026.datum571.exponent
  root0 := Elkies28.K28Z026.datum571.root
  root1 := Elkies28.K28Z026.datum572.root
  root2 := Elkies28.K28Z026.datum573.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145996)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73988, by decide⟩ ⟨73989, by decide⟩ ⟨73990, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145996) = [(73988, 2), (73989, 2), (73990, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum571 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum572 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum573 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum571 (mem369 Elkies28.K28Z026.datum571 hm0) ⟨73988, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum572 (mem369 Elkies28.K28Z026.datum572 hm1) ⟨73989, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum573 (mem369 Elkies28.K28Z026.datum573 hm2) ⟨73990, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145996

namespace Row145997
local instance : Fact (Nat.Prime 938491) := ⟨Elkies28.K28Z026.datum576.prime⟩
noncomputable def split : SplitData 938491 where
  t0 := Elkies28.K28Z026.datum576.translatedRoot
  t1 := Elkies28.K28Z026.datum577.translatedRoot
  t2 := Elkies28.K28Z026.datum578.translatedRoot
  exponent := Elkies28.K28Z026.datum576.exponent
  root0 := Elkies28.K28Z026.datum576.root
  root1 := Elkies28.K28Z026.datum577.root
  root2 := Elkies28.K28Z026.datum578.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145997)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73993, by decide⟩ ⟨73994, by decide⟩ ⟨73995, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145997) = [(73993, 2), (73994, 2), (73995, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum576 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum577 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum578 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum576 (mem369 Elkies28.K28Z026.datum576 hm0) ⟨73993, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum577 (mem369 Elkies28.K28Z026.datum577 hm1) ⟨73994, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum578 (mem369 Elkies28.K28Z026.datum578 hm2) ⟨73995, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145997

namespace Row145998
local instance : Fact (Nat.Prime 938533) := ⟨Elkies28.K28Z026.datum579.prime⟩
noncomputable def split : SplitData 938533 where
  t0 := Elkies28.K28Z026.datum579.translatedRoot
  t1 := Elkies28.K28Z026.datum580.translatedRoot
  t2 := Elkies28.K28Z026.datum581.translatedRoot
  exponent := Elkies28.K28Z026.datum579.exponent
  root0 := Elkies28.K28Z026.datum579.root
  root1 := Elkies28.K28Z026.datum580.root
  root2 := Elkies28.K28Z026.datum581.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145998)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73996, by decide⟩ ⟨73997, by decide⟩ ⟨73998, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145998) = [(73996, 2), (73997, 2), (73998, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum579 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum580 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum581 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum579 (mem369 Elkies28.K28Z026.datum579 hm0) ⟨73996, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum580 (mem369 Elkies28.K28Z026.datum580 hm1) ⟨73997, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum581 (mem369 Elkies28.K28Z026.datum581 hm2) ⟨73998, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145998

namespace Row145999
local instance : Fact (Nat.Prime 938537) := ⟨Elkies28.K28Z026.datum582.prime⟩
noncomputable def split : SplitData 938537 where
  t0 := Elkies28.K28Z026.datum582.translatedRoot
  t1 := Elkies28.K28Z026.datum583.translatedRoot
  t2 := Elkies28.K28Z026.datum584.translatedRoot
  exponent := Elkies28.K28Z026.datum582.exponent
  root0 := Elkies28.K28Z026.datum582.root
  root1 := Elkies28.K28Z026.datum583.root
  root2 := Elkies28.K28Z026.datum584.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145999)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73999, by decide⟩ ⟨74000, by decide⟩ ⟨74001, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145999) = [(73999, 2), (74000, 2), (74001, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum582 ∈ Elkies28.K28C369.rawData := by simp [Elkies28.K28C369.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum583 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum584 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum582 (mem369 Elkies28.K28Z026.datum582 hm0) ⟨73999, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum583 (mem370 Elkies28.K28Z026.datum583 hm1) ⟨74000, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum584 (mem370 Elkies28.K28Z026.datum584 hm2) ⟨74001, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145999

namespace Row146000
local instance : Fact (Nat.Prime 938659) := ⟨Elkies28.K28Z026.datum591.prime⟩
noncomputable def split : SplitData 938659 where
  t0 := Elkies28.K28Z026.datum591.translatedRoot
  t1 := Elkies28.K28Z026.datum592.translatedRoot
  t2 := Elkies28.K28Z026.datum593.translatedRoot
  exponent := Elkies28.K28Z026.datum591.exponent
  root0 := Elkies28.K28Z026.datum591.root
  root1 := Elkies28.K28Z026.datum592.root
  root2 := Elkies28.K28Z026.datum593.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146000)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74008, by decide⟩ ⟨74009, by decide⟩ ⟨74010, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146000) = [(74008, 2), (74009, 2), (74010, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum591 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum592 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum593 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum591 (mem370 Elkies28.K28Z026.datum591 hm0) ⟨74008, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum592 (mem370 Elkies28.K28Z026.datum592 hm1) ⟨74009, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum593 (mem370 Elkies28.K28Z026.datum593 hm2) ⟨74010, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146000

namespace Row146001
local instance : Fact (Nat.Prime 938831) := ⟨Elkies28.K28Z026.datum599.prime⟩
noncomputable def split : SplitData 938831 where
  t0 := Elkies28.K28Z026.datum599.translatedRoot
  t1 := Elkies28.K28Z026.datum600.translatedRoot
  t2 := Elkies28.K28Z026.datum601.translatedRoot
  exponent := Elkies28.K28Z026.datum599.exponent
  root0 := Elkies28.K28Z026.datum599.root
  root1 := Elkies28.K28Z026.datum600.root
  root2 := Elkies28.K28Z026.datum601.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146001)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74016, by decide⟩ ⟨74017, by decide⟩ ⟨74018, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146001) = [(74016, 2), (74017, 2), (74018, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum599 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum600 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum601 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum599 (mem370 Elkies28.K28Z026.datum599 hm0) ⟨74016, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum600 (mem370 Elkies28.K28Z026.datum600 hm1) ⟨74017, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum601 (mem370 Elkies28.K28Z026.datum601 hm2) ⟨74018, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146001

namespace Row146002
local instance : Fact (Nat.Prime 938939) := ⟨Elkies28.K28Z026.datum605.prime⟩
noncomputable def split : SplitData 938939 where
  t0 := Elkies28.K28Z026.datum605.translatedRoot
  t1 := Elkies28.K28Z026.datum606.translatedRoot
  t2 := Elkies28.K28Z026.datum607.translatedRoot
  exponent := Elkies28.K28Z026.datum605.exponent
  root0 := Elkies28.K28Z026.datum605.root
  root1 := Elkies28.K28Z026.datum606.root
  root2 := Elkies28.K28Z026.datum607.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146002)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74022, by decide⟩ ⟨74023, by decide⟩ ⟨74024, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146002) = [(74022, 2), (74023, 2), (74024, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum605 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum606 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum607 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum605 (mem370 Elkies28.K28Z026.datum605 hm0) ⟨74022, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum606 (mem370 Elkies28.K28Z026.datum606 hm1) ⟨74023, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum607 (mem370 Elkies28.K28Z026.datum607 hm2) ⟨74024, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146002

namespace Row146003
local instance : Fact (Nat.Prime 938963) := ⟨Elkies28.K28Z026.datum610.prime⟩
noncomputable def split : SplitData 938963 where
  t0 := Elkies28.K28Z026.datum610.translatedRoot
  t1 := Elkies28.K28Z026.datum611.translatedRoot
  t2 := Elkies28.K28Z026.datum612.translatedRoot
  exponent := Elkies28.K28Z026.datum610.exponent
  root0 := Elkies28.K28Z026.datum610.root
  root1 := Elkies28.K28Z026.datum611.root
  root2 := Elkies28.K28Z026.datum612.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146003)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74027, by decide⟩ ⟨74028, by decide⟩ ⟨74029, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146003) = [(74027, 2), (74028, 2), (74029, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum610 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum611 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum612 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum610 (mem370 Elkies28.K28Z026.datum610 hm0) ⟨74027, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum611 (mem370 Elkies28.K28Z026.datum611 hm1) ⟨74028, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum612 (mem370 Elkies28.K28Z026.datum612 hm2) ⟨74029, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146003

namespace Row146004
local instance : Fact (Nat.Prime 938981) := ⟨Elkies28.K28Z026.datum614.prime⟩
noncomputable def split : SplitData 938981 where
  t0 := Elkies28.K28Z026.datum614.translatedRoot
  t1 := Elkies28.K28Z026.datum615.translatedRoot
  t2 := Elkies28.K28Z026.datum616.translatedRoot
  exponent := Elkies28.K28Z026.datum614.exponent
  root0 := Elkies28.K28Z026.datum614.root
  root1 := Elkies28.K28Z026.datum615.root
  root2 := Elkies28.K28Z026.datum616.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146004)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74031, by decide⟩ ⟨74032, by decide⟩ ⟨74033, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146004) = [(74031, 2), (74032, 2), (74033, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum614 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum615 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum616 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum614 (mem370 Elkies28.K28Z026.datum614 hm0) ⟨74031, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum615 (mem370 Elkies28.K28Z026.datum615 hm1) ⟨74032, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum616 (mem370 Elkies28.K28Z026.datum616 hm2) ⟨74033, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146004

namespace Row146005
local instance : Fact (Nat.Prime 939007) := ⟨Elkies28.K28Z026.datum619.prime⟩
noncomputable def split : SplitData 939007 where
  t0 := Elkies28.K28Z026.datum619.translatedRoot
  t1 := Elkies28.K28Z026.datum620.translatedRoot
  t2 := Elkies28.K28Z026.datum621.translatedRoot
  exponent := Elkies28.K28Z026.datum619.exponent
  root0 := Elkies28.K28Z026.datum619.root
  root1 := Elkies28.K28Z026.datum620.root
  root2 := Elkies28.K28Z026.datum621.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146005)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74036, by decide⟩ ⟨74037, by decide⟩ ⟨74038, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146005) = [(74036, 2), (74037, 2), (74038, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum619 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum620 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum621 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum619 (mem370 Elkies28.K28Z026.datum619 hm0) ⟨74036, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum620 (mem370 Elkies28.K28Z026.datum620 hm1) ⟨74037, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum621 (mem370 Elkies28.K28Z026.datum621 hm2) ⟨74038, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146005

namespace Row146006
local instance : Fact (Nat.Prime 939109) := ⟨Elkies28.K28Z026.datum626.prime⟩
noncomputable def split : SplitData 939109 where
  t0 := Elkies28.K28Z026.datum626.translatedRoot
  t1 := Elkies28.K28Z026.datum627.translatedRoot
  t2 := Elkies28.K28Z026.datum628.translatedRoot
  exponent := Elkies28.K28Z026.datum626.exponent
  root0 := Elkies28.K28Z026.datum626.root
  root1 := Elkies28.K28Z026.datum627.root
  root2 := Elkies28.K28Z026.datum628.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146006)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74043, by decide⟩ ⟨74044, by decide⟩ ⟨74045, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146006) = [(74043, 2), (74044, 2), (74045, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum626 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum627 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum628 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum626 (mem370 Elkies28.K28Z026.datum626 hm0) ⟨74043, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum627 (mem370 Elkies28.K28Z026.datum627 hm1) ⟨74044, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum628 (mem370 Elkies28.K28Z026.datum628 hm2) ⟨74045, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146006

namespace Row146007
local instance : Fact (Nat.Prime 939167) := ⟨Elkies28.K28Z026.datum632.prime⟩
noncomputable def split : SplitData 939167 where
  t0 := Elkies28.K28Z026.datum632.translatedRoot
  t1 := Elkies28.K28Z026.datum633.translatedRoot
  t2 := Elkies28.K28Z026.datum634.translatedRoot
  exponent := Elkies28.K28Z026.datum632.exponent
  root0 := Elkies28.K28Z026.datum632.root
  root1 := Elkies28.K28Z026.datum633.root
  root2 := Elkies28.K28Z026.datum634.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146007)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74049, by decide⟩ ⟨74050, by decide⟩ ⟨74051, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146007) = [(74049, 2), (74050, 2), (74051, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum632 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum633 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum634 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum632 (mem370 Elkies28.K28Z026.datum632 hm0) ⟨74049, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum633 (mem370 Elkies28.K28Z026.datum633 hm1) ⟨74050, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum634 (mem370 Elkies28.K28Z026.datum634 hm2) ⟨74051, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146007

namespace Row146008
local instance : Fact (Nat.Prime 939181) := ⟨Elkies28.K28Z026.datum635.prime⟩
noncomputable def split : SplitData 939181 where
  t0 := Elkies28.K28Z026.datum635.translatedRoot
  t1 := Elkies28.K28Z026.datum636.translatedRoot
  t2 := Elkies28.K28Z026.datum637.translatedRoot
  exponent := Elkies28.K28Z026.datum635.exponent
  root0 := Elkies28.K28Z026.datum635.root
  root1 := Elkies28.K28Z026.datum636.root
  root2 := Elkies28.K28Z026.datum637.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146008)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74052, by decide⟩ ⟨74053, by decide⟩ ⟨74054, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146008) = [(74052, 2), (74053, 2), (74054, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum635 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum636 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum637 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum635 (mem370 Elkies28.K28Z026.datum635 hm0) ⟨74052, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum636 (mem370 Elkies28.K28Z026.datum636 hm1) ⟨74053, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum637 (mem370 Elkies28.K28Z026.datum637 hm2) ⟨74054, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146008

namespace Row146009
local instance : Fact (Nat.Prime 939203) := ⟨Elkies28.K28Z026.datum638.prime⟩
noncomputable def split : SplitData 939203 where
  t0 := Elkies28.K28Z026.datum638.translatedRoot
  t1 := Elkies28.K28Z026.datum639.translatedRoot
  t2 := Elkies28.K28Z026.datum640.translatedRoot
  exponent := Elkies28.K28Z026.datum638.exponent
  root0 := Elkies28.K28Z026.datum638.root
  root1 := Elkies28.K28Z026.datum639.root
  root2 := Elkies28.K28Z026.datum640.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146009)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74055, by decide⟩ ⟨74056, by decide⟩ ⟨74057, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146009) = [(74055, 2), (74056, 2), (74057, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum638 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum639 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum640 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum638 (mem370 Elkies28.K28Z026.datum638 hm0) ⟨74055, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum639 (mem370 Elkies28.K28Z026.datum639 hm1) ⟨74056, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum640 (mem370 Elkies28.K28Z026.datum640 hm2) ⟨74057, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146009

namespace Row146010
local instance : Fact (Nat.Prime 939247) := ⟨Elkies28.K28Z026.datum641.prime⟩
noncomputable def split : SplitData 939247 where
  t0 := Elkies28.K28Z026.datum641.translatedRoot
  t1 := Elkies28.K28Z026.datum642.translatedRoot
  t2 := Elkies28.K28Z026.datum643.translatedRoot
  exponent := Elkies28.K28Z026.datum641.exponent
  root0 := Elkies28.K28Z026.datum641.root
  root1 := Elkies28.K28Z026.datum642.root
  root2 := Elkies28.K28Z026.datum643.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146010)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74058, by decide⟩ ⟨74059, by decide⟩ ⟨74060, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146010) = [(74058, 2), (74059, 2), (74060, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum641 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum642 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum643 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum641 (mem370 Elkies28.K28Z026.datum641 hm0) ⟨74058, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum642 (mem370 Elkies28.K28Z026.datum642 hm1) ⟨74059, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum643 (mem370 Elkies28.K28Z026.datum643 hm2) ⟨74060, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146010

namespace Row146011
local instance : Fact (Nat.Prime 939287) := ⟨Elkies28.K28Z026.datum644.prime⟩
noncomputable def split : SplitData 939287 where
  t0 := Elkies28.K28Z026.datum644.translatedRoot
  t1 := Elkies28.K28Z026.datum645.translatedRoot
  t2 := Elkies28.K28Z026.datum646.translatedRoot
  exponent := Elkies28.K28Z026.datum644.exponent
  root0 := Elkies28.K28Z026.datum644.root
  root1 := Elkies28.K28Z026.datum645.root
  root2 := Elkies28.K28Z026.datum646.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146011)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74061, by decide⟩ ⟨74062, by decide⟩ ⟨74063, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146011) = [(74061, 2), (74062, 2), (74063, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum644 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum645 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum646 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum644 (mem370 Elkies28.K28Z026.datum644 hm0) ⟨74061, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum645 (mem370 Elkies28.K28Z026.datum645 hm1) ⟨74062, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum646 (mem370 Elkies28.K28Z026.datum646 hm2) ⟨74063, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146011

namespace Row146012
local instance : Fact (Nat.Prime 939551) := ⟨Elkies28.K28Z026.datum659.prime⟩
noncomputable def split : SplitData 939551 where
  t0 := Elkies28.K28Z026.datum659.translatedRoot
  t1 := Elkies28.K28Z026.datum660.translatedRoot
  t2 := Elkies28.K28Z026.datum661.translatedRoot
  exponent := Elkies28.K28Z026.datum659.exponent
  root0 := Elkies28.K28Z026.datum659.root
  root1 := Elkies28.K28Z026.datum660.root
  root2 := Elkies28.K28Z026.datum661.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146012)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74076, by decide⟩ ⟨74077, by decide⟩ ⟨74078, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146012) = [(74076, 2), (74077, 2), (74078, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum659 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum660 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum661 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum659 (mem370 Elkies28.K28Z026.datum659 hm0) ⟨74076, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum660 (mem370 Elkies28.K28Z026.datum660 hm1) ⟨74077, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum661 (mem370 Elkies28.K28Z026.datum661 hm2) ⟨74078, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146012

namespace Row146013
local instance : Fact (Nat.Prime 939661) := ⟨Elkies28.K28Z026.datum668.prime⟩
noncomputable def split : SplitData 939661 where
  t0 := Elkies28.K28Z026.datum668.translatedRoot
  t1 := Elkies28.K28Z026.datum669.translatedRoot
  t2 := Elkies28.K28Z026.datum670.translatedRoot
  exponent := Elkies28.K28Z026.datum668.exponent
  root0 := Elkies28.K28Z026.datum668.root
  root1 := Elkies28.K28Z026.datum669.root
  root2 := Elkies28.K28Z026.datum670.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146013)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74085, by decide⟩ ⟨74086, by decide⟩ ⟨74087, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146013) = [(74085, 2), (74086, 2), (74087, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum668 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum669 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum670 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum668 (mem370 Elkies28.K28Z026.datum668 hm0) ⟨74085, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum669 (mem370 Elkies28.K28Z026.datum669 hm1) ⟨74086, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum670 (mem370 Elkies28.K28Z026.datum670 hm2) ⟨74087, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146013

namespace Row146014
local instance : Fact (Nat.Prime 939707) := ⟨Elkies28.K28Z026.datum671.prime⟩
noncomputable def split : SplitData 939707 where
  t0 := Elkies28.K28Z026.datum671.translatedRoot
  t1 := Elkies28.K28Z026.datum672.translatedRoot
  t2 := Elkies28.K28Z026.datum673.translatedRoot
  exponent := Elkies28.K28Z026.datum671.exponent
  root0 := Elkies28.K28Z026.datum671.root
  root1 := Elkies28.K28Z026.datum672.root
  root2 := Elkies28.K28Z026.datum673.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146014)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74088, by decide⟩ ⟨74089, by decide⟩ ⟨74090, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146014) = [(74088, 2), (74089, 2), (74090, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum671 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum672 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum673 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum671 (mem370 Elkies28.K28Z026.datum671 hm0) ⟨74088, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum672 (mem370 Elkies28.K28Z026.datum672 hm1) ⟨74089, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum673 (mem370 Elkies28.K28Z026.datum673 hm2) ⟨74090, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146014

namespace Row146015
local instance : Fact (Nat.Prime 939713) := ⟨Elkies28.K28Z026.datum674.prime⟩
noncomputable def split : SplitData 939713 where
  t0 := Elkies28.K28Z026.datum674.translatedRoot
  t1 := Elkies28.K28Z026.datum675.translatedRoot
  t2 := Elkies28.K28Z026.datum676.translatedRoot
  exponent := Elkies28.K28Z026.datum674.exponent
  root0 := Elkies28.K28Z026.datum674.root
  root1 := Elkies28.K28Z026.datum675.root
  root2 := Elkies28.K28Z026.datum676.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146015)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74091, by decide⟩ ⟨74092, by decide⟩ ⟨74093, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146015) = [(74091, 2), (74092, 2), (74093, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum674 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum675 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum676 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum674 (mem370 Elkies28.K28Z026.datum674 hm0) ⟨74091, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum675 (mem370 Elkies28.K28Z026.datum675 hm1) ⟨74092, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum676 (mem370 Elkies28.K28Z026.datum676 hm2) ⟨74093, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146015

namespace Row146016
local instance : Fact (Nat.Prime 939769) := ⟨Elkies28.K28Z026.datum680.prime⟩
noncomputable def split : SplitData 939769 where
  t0 := Elkies28.K28Z026.datum680.translatedRoot
  t1 := Elkies28.K28Z026.datum681.translatedRoot
  t2 := Elkies28.K28Z026.datum682.translatedRoot
  exponent := Elkies28.K28Z026.datum680.exponent
  root0 := Elkies28.K28Z026.datum680.root
  root1 := Elkies28.K28Z026.datum681.root
  root2 := Elkies28.K28Z026.datum682.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146016)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74097, by decide⟩ ⟨74098, by decide⟩ ⟨74099, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146016) = [(74097, 2), (74098, 2), (74099, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum680 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum681 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum682 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum680 (mem370 Elkies28.K28Z026.datum680 hm0) ⟨74097, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum681 (mem370 Elkies28.K28Z026.datum681 hm1) ⟨74098, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum682 (mem370 Elkies28.K28Z026.datum682 hm2) ⟨74099, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146016

namespace Row146017
local instance : Fact (Nat.Prime 939773) := ⟨Elkies28.K28Z026.datum683.prime⟩
noncomputable def split : SplitData 939773 where
  t0 := Elkies28.K28Z026.datum683.translatedRoot
  t1 := Elkies28.K28Z026.datum684.translatedRoot
  t2 := Elkies28.K28Z026.datum685.translatedRoot
  exponent := Elkies28.K28Z026.datum683.exponent
  root0 := Elkies28.K28Z026.datum683.root
  root1 := Elkies28.K28Z026.datum684.root
  root2 := Elkies28.K28Z026.datum685.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146017)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74100, by decide⟩ ⟨74101, by decide⟩ ⟨74102, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146017) = [(74100, 2), (74101, 2), (74102, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum683 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum684 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum685 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum683 (mem370 Elkies28.K28Z026.datum683 hm0) ⟨74100, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum684 (mem370 Elkies28.K28Z026.datum684 hm1) ⟨74101, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum685 (mem370 Elkies28.K28Z026.datum685 hm2) ⟨74102, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146017

namespace Row146018
local instance : Fact (Nat.Prime 939791) := ⟨Elkies28.K28Z026.datum686.prime⟩
noncomputable def split : SplitData 939791 where
  t0 := Elkies28.K28Z026.datum686.translatedRoot
  t1 := Elkies28.K28Z026.datum687.translatedRoot
  t2 := Elkies28.K28Z026.datum688.translatedRoot
  exponent := Elkies28.K28Z026.datum686.exponent
  root0 := Elkies28.K28Z026.datum686.root
  root1 := Elkies28.K28Z026.datum687.root
  root2 := Elkies28.K28Z026.datum688.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146018)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74103, by decide⟩ ⟨74104, by decide⟩ ⟨74105, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146018) = [(74103, 2), (74104, 2), (74105, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum686 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum687 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum688 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum686 (mem370 Elkies28.K28Z026.datum686 hm0) ⟨74103, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum687 (mem370 Elkies28.K28Z026.datum687 hm1) ⟨74104, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum688 (mem370 Elkies28.K28Z026.datum688 hm2) ⟨74105, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146018

namespace Row146019
local instance : Fact (Nat.Prime 939823) := ⟨Elkies28.K28Z026.datum690.prime⟩
noncomputable def split : SplitData 939823 where
  t0 := Elkies28.K28Z026.datum690.translatedRoot
  t1 := Elkies28.K28Z026.datum691.translatedRoot
  t2 := Elkies28.K28Z026.datum692.translatedRoot
  exponent := Elkies28.K28Z026.datum690.exponent
  root0 := Elkies28.K28Z026.datum690.root
  root1 := Elkies28.K28Z026.datum691.root
  root2 := Elkies28.K28Z026.datum692.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146019)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74107, by decide⟩ ⟨74108, by decide⟩ ⟨74109, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146019) = [(74107, 2), (74108, 2), (74109, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum690 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum691 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum692 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum690 (mem370 Elkies28.K28Z026.datum690 hm0) ⟨74107, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum691 (mem370 Elkies28.K28Z026.datum691 hm1) ⟨74108, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum692 (mem370 Elkies28.K28Z026.datum692 hm2) ⟨74109, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146019

namespace Row146020
local instance : Fact (Nat.Prime 939847) := ⟨Elkies28.K28Z026.datum693.prime⟩
noncomputable def split : SplitData 939847 where
  t0 := Elkies28.K28Z026.datum693.translatedRoot
  t1 := Elkies28.K28Z026.datum694.translatedRoot
  t2 := Elkies28.K28Z026.datum695.translatedRoot
  exponent := Elkies28.K28Z026.datum693.exponent
  root0 := Elkies28.K28Z026.datum693.root
  root1 := Elkies28.K28Z026.datum694.root
  root2 := Elkies28.K28Z026.datum695.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146020)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74110, by decide⟩ ⟨74111, by decide⟩ ⟨74112, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146020) = [(74110, 2), (74111, 2), (74112, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum693 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum694 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum695 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum693 (mem370 Elkies28.K28Z026.datum693 hm0) ⟨74110, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum694 (mem370 Elkies28.K28Z026.datum694 hm1) ⟨74111, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum695 (mem370 Elkies28.K28Z026.datum695 hm2) ⟨74112, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146020

namespace Row146021
local instance : Fact (Nat.Prime 939871) := ⟨Elkies28.K28Z026.datum697.prime⟩
noncomputable def split : SplitData 939871 where
  t0 := Elkies28.K28Z026.datum697.translatedRoot
  t1 := Elkies28.K28Z026.datum698.translatedRoot
  t2 := Elkies28.K28Z026.datum699.translatedRoot
  exponent := Elkies28.K28Z026.datum697.exponent
  root0 := Elkies28.K28Z026.datum697.root
  root1 := Elkies28.K28Z026.datum698.root
  root2 := Elkies28.K28Z026.datum699.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146021)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74114, by decide⟩ ⟨74115, by decide⟩ ⟨74116, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146021) = [(74114, 2), (74115, 2), (74116, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum697 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum698 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum699 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum697 (mem370 Elkies28.K28Z026.datum697 hm0) ⟨74114, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum698 (mem370 Elkies28.K28Z026.datum698 hm1) ⟨74115, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum699 (mem370 Elkies28.K28Z026.datum699 hm2) ⟨74116, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146021

namespace Row146022
local instance : Fact (Nat.Prime 939881) := ⟨Elkies28.K28Z026.datum700.prime⟩
noncomputable def split : SplitData 939881 where
  t0 := Elkies28.K28Z026.datum700.translatedRoot
  t1 := Elkies28.K28Z026.datum701.translatedRoot
  t2 := Elkies28.K28Z026.datum702.translatedRoot
  exponent := Elkies28.K28Z026.datum700.exponent
  root0 := Elkies28.K28Z026.datum700.root
  root1 := Elkies28.K28Z026.datum701.root
  root2 := Elkies28.K28Z026.datum702.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146022)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74117, by decide⟩ ⟨74118, by decide⟩ ⟨74119, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146022) = [(74117, 2), (74118, 2), (74119, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum700 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum701 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum702 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum700 (mem370 Elkies28.K28Z026.datum700 hm0) ⟨74117, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum701 (mem370 Elkies28.K28Z026.datum701 hm1) ⟨74118, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum702 (mem370 Elkies28.K28Z026.datum702 hm2) ⟨74119, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146022

namespace Row146023
local instance : Fact (Nat.Prime 939971) := ⟨Elkies28.K28Z026.datum706.prime⟩
noncomputable def split : SplitData 939971 where
  t0 := Elkies28.K28Z026.datum706.translatedRoot
  t1 := Elkies28.K28Z026.datum707.translatedRoot
  t2 := Elkies28.K28Z026.datum708.translatedRoot
  exponent := Elkies28.K28Z026.datum706.exponent
  root0 := Elkies28.K28Z026.datum706.root
  root1 := Elkies28.K28Z026.datum707.root
  root2 := Elkies28.K28Z026.datum708.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146023)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74123, by decide⟩ ⟨74124, by decide⟩ ⟨74125, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146023) = [(74123, 2), (74124, 2), (74125, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum706 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum707 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum708 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum706 (mem370 Elkies28.K28Z026.datum706 hm0) ⟨74123, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum707 (mem370 Elkies28.K28Z026.datum707 hm1) ⟨74124, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum708 (mem370 Elkies28.K28Z026.datum708 hm2) ⟨74125, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146023

namespace Row146024
local instance : Fact (Nat.Prime 939973) := ⟨Elkies28.K28Z026.datum709.prime⟩
noncomputable def split : SplitData 939973 where
  t0 := Elkies28.K28Z026.datum709.translatedRoot
  t1 := Elkies28.K28Z026.datum710.translatedRoot
  t2 := Elkies28.K28Z026.datum711.translatedRoot
  exponent := Elkies28.K28Z026.datum709.exponent
  root0 := Elkies28.K28Z026.datum709.root
  root1 := Elkies28.K28Z026.datum710.root
  root2 := Elkies28.K28Z026.datum711.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146024)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74126, by decide⟩ ⟨74127, by decide⟩ ⟨74128, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146024) = [(74126, 2), (74127, 2), (74128, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum709 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum710 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum711 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum709 (mem370 Elkies28.K28Z026.datum709 hm0) ⟨74126, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum710 (mem370 Elkies28.K28Z026.datum710 hm1) ⟨74127, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum711 (mem370 Elkies28.K28Z026.datum711 hm2) ⟨74128, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146024

namespace Row146025
local instance : Fact (Nat.Prime 939997) := ⟨Elkies28.K28Z026.datum712.prime⟩
noncomputable def split : SplitData 939997 where
  t0 := Elkies28.K28Z026.datum712.translatedRoot
  t1 := Elkies28.K28Z026.datum713.translatedRoot
  t2 := Elkies28.K28Z026.datum714.translatedRoot
  exponent := Elkies28.K28Z026.datum712.exponent
  root0 := Elkies28.K28Z026.datum712.root
  root1 := Elkies28.K28Z026.datum713.root
  root2 := Elkies28.K28Z026.datum714.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146025)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74129, by decide⟩ ⟨74130, by decide⟩ ⟨74131, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146025) = [(74129, 2), (74130, 2), (74131, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum712 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum713 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum714 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum712 (mem370 Elkies28.K28Z026.datum712 hm0) ⟨74129, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum713 (mem370 Elkies28.K28Z026.datum713 hm1) ⟨74130, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum714 (mem370 Elkies28.K28Z026.datum714 hm2) ⟨74131, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146025

namespace Row146026
local instance : Fact (Nat.Prime 940073) := ⟨Elkies28.K28Z026.datum718.prime⟩
noncomputable def split : SplitData 940073 where
  t0 := Elkies28.K28Z026.datum718.translatedRoot
  t1 := Elkies28.K28Z026.datum719.translatedRoot
  t2 := Elkies28.K28Z026.datum720.translatedRoot
  exponent := Elkies28.K28Z026.datum718.exponent
  root0 := Elkies28.K28Z026.datum718.root
  root1 := Elkies28.K28Z026.datum719.root
  root2 := Elkies28.K28Z026.datum720.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146026)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74135, by decide⟩ ⟨74136, by decide⟩ ⟨74137, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146026) = [(74135, 2), (74136, 2), (74137, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum718 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum719 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum720 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum718 (mem370 Elkies28.K28Z026.datum718 hm0) ⟨74135, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum719 (mem370 Elkies28.K28Z026.datum719 hm1) ⟨74136, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum720 (mem370 Elkies28.K28Z026.datum720 hm2) ⟨74137, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146026

namespace Row146027
local instance : Fact (Nat.Prime 940157) := ⟨Elkies28.K28Z026.datum723.prime⟩
noncomputable def split : SplitData 940157 where
  t0 := Elkies28.K28Z026.datum723.translatedRoot
  t1 := Elkies28.K28Z026.datum724.translatedRoot
  t2 := Elkies28.K28Z026.datum725.translatedRoot
  exponent := Elkies28.K28Z026.datum723.exponent
  root0 := Elkies28.K28Z026.datum723.root
  root1 := Elkies28.K28Z026.datum724.root
  root2 := Elkies28.K28Z026.datum725.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146027)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74140, by decide⟩ ⟨74141, by decide⟩ ⟨74142, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146027) = [(74140, 2), (74141, 2), (74142, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum723 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum724 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum725 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum723 (mem370 Elkies28.K28Z026.datum723 hm0) ⟨74140, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum724 (mem370 Elkies28.K28Z026.datum724 hm1) ⟨74141, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum725 (mem370 Elkies28.K28Z026.datum725 hm2) ⟨74142, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146027

namespace Row146028
local instance : Fact (Nat.Prime 940319) := ⟨Elkies28.K28Z026.datum732.prime⟩
noncomputable def split : SplitData 940319 where
  t0 := Elkies28.K28Z026.datum732.translatedRoot
  t1 := Elkies28.K28Z026.datum733.translatedRoot
  t2 := Elkies28.K28Z026.datum734.translatedRoot
  exponent := Elkies28.K28Z026.datum732.exponent
  root0 := Elkies28.K28Z026.datum732.root
  root1 := Elkies28.K28Z026.datum733.root
  root2 := Elkies28.K28Z026.datum734.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146028)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74149, by decide⟩ ⟨74150, by decide⟩ ⟨74151, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146028) = [(74149, 2), (74150, 2), (74151, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum732 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum733 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum734 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum732 (mem370 Elkies28.K28Z026.datum732 hm0) ⟨74149, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum733 (mem370 Elkies28.K28Z026.datum733 hm1) ⟨74150, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum734 (mem370 Elkies28.K28Z026.datum734 hm2) ⟨74151, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146028

namespace Row146029
local instance : Fact (Nat.Prime 940361) := ⟨Elkies28.K28Z026.datum736.prime⟩
noncomputable def split : SplitData 940361 where
  t0 := Elkies28.K28Z026.datum736.translatedRoot
  t1 := Elkies28.K28Z026.datum737.translatedRoot
  t2 := Elkies28.K28Z026.datum738.translatedRoot
  exponent := Elkies28.K28Z026.datum736.exponent
  root0 := Elkies28.K28Z026.datum736.root
  root1 := Elkies28.K28Z026.datum737.root
  root2 := Elkies28.K28Z026.datum738.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146029)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74153, by decide⟩ ⟨74154, by decide⟩ ⟨74155, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146029) = [(74153, 2), (74154, 2), (74155, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum736 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum737 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum738 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum736 (mem370 Elkies28.K28Z026.datum736 hm0) ⟨74153, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum737 (mem370 Elkies28.K28Z026.datum737 hm1) ⟨74154, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum738 (mem370 Elkies28.K28Z026.datum738 hm2) ⟨74155, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146029

namespace Row146030
local instance : Fact (Nat.Prime 940543) := ⟨Elkies28.K28Z026.datum747.prime⟩
noncomputable def split : SplitData 940543 where
  t0 := Elkies28.K28Z026.datum747.translatedRoot
  t1 := Elkies28.K28Z026.datum748.translatedRoot
  t2 := Elkies28.K28Z026.datum749.translatedRoot
  exponent := Elkies28.K28Z026.datum747.exponent
  root0 := Elkies28.K28Z026.datum747.root
  root1 := Elkies28.K28Z026.datum748.root
  root2 := Elkies28.K28Z026.datum749.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146030)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74164, by decide⟩ ⟨74165, by decide⟩ ⟨74166, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146030) = [(74164, 2), (74165, 2), (74166, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum747 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum748 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum749 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum747 (mem370 Elkies28.K28Z026.datum747 hm0) ⟨74164, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum748 (mem370 Elkies28.K28Z026.datum748 hm1) ⟨74165, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum749 (mem370 Elkies28.K28Z026.datum749 hm2) ⟨74166, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146030

namespace Row146031
local instance : Fact (Nat.Prime 940547) := ⟨Elkies28.K28Z026.datum750.prime⟩
noncomputable def split : SplitData 940547 where
  t0 := Elkies28.K28Z026.datum750.translatedRoot
  t1 := Elkies28.K28Z026.datum751.translatedRoot
  t2 := Elkies28.K28Z026.datum752.translatedRoot
  exponent := Elkies28.K28Z026.datum750.exponent
  root0 := Elkies28.K28Z026.datum750.root
  root1 := Elkies28.K28Z026.datum751.root
  root2 := Elkies28.K28Z026.datum752.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146031)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74167, by decide⟩ ⟨74168, by decide⟩ ⟨74169, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146031) = [(74167, 2), (74168, 2), (74169, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum750 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum751 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum752 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum750 (mem370 Elkies28.K28Z026.datum750 hm0) ⟨74167, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum751 (mem370 Elkies28.K28Z026.datum751 hm1) ⟨74168, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum752 (mem370 Elkies28.K28Z026.datum752 hm2) ⟨74169, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146031

namespace Row146032
local instance : Fact (Nat.Prime 940607) := ⟨Elkies28.K28Z026.datum754.prime⟩
noncomputable def split : SplitData 940607 where
  t0 := Elkies28.K28Z026.datum754.translatedRoot
  t1 := Elkies28.K28Z026.datum755.translatedRoot
  t2 := Elkies28.K28Z026.datum756.translatedRoot
  exponent := Elkies28.K28Z026.datum754.exponent
  root0 := Elkies28.K28Z026.datum754.root
  root1 := Elkies28.K28Z026.datum755.root
  root2 := Elkies28.K28Z026.datum756.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146032)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74171, by decide⟩ ⟨74172, by decide⟩ ⟨74173, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146032) = [(74171, 2), (74172, 2), (74173, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum754 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum755 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum756 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum754 (mem370 Elkies28.K28Z026.datum754 hm0) ⟨74171, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum755 (mem370 Elkies28.K28Z026.datum755 hm1) ⟨74172, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum756 (mem370 Elkies28.K28Z026.datum756 hm2) ⟨74173, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146032

namespace Row146033
local instance : Fact (Nat.Prime 940649) := ⟨Elkies28.K28Z026.datum758.prime⟩
noncomputable def split : SplitData 940649 where
  t0 := Elkies28.K28Z026.datum758.translatedRoot
  t1 := Elkies28.K28Z026.datum759.translatedRoot
  t2 := Elkies28.K28Z026.datum760.translatedRoot
  exponent := Elkies28.K28Z026.datum758.exponent
  root0 := Elkies28.K28Z026.datum758.root
  root1 := Elkies28.K28Z026.datum759.root
  root2 := Elkies28.K28Z026.datum760.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146033)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74175, by decide⟩ ⟨74176, by decide⟩ ⟨74177, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146033) = [(74175, 2), (74176, 2), (74177, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum758 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum759 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum760 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum758 (mem370 Elkies28.K28Z026.datum758 hm0) ⟨74175, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum759 (mem370 Elkies28.K28Z026.datum759 hm1) ⟨74176, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum760 (mem370 Elkies28.K28Z026.datum760 hm2) ⟨74177, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146033

namespace Row146034
local instance : Fact (Nat.Prime 940817) := ⟨Elkies28.K28Z026.datum769.prime⟩
noncomputable def split : SplitData 940817 where
  t0 := Elkies28.K28Z026.datum769.translatedRoot
  t1 := Elkies28.K28Z026.datum770.translatedRoot
  t2 := Elkies28.K28Z026.datum771.translatedRoot
  exponent := Elkies28.K28Z026.datum769.exponent
  root0 := Elkies28.K28Z026.datum769.root
  root1 := Elkies28.K28Z026.datum770.root
  root2 := Elkies28.K28Z026.datum771.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146034)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74186, by decide⟩ ⟨74187, by decide⟩ ⟨74188, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146034) = [(74186, 2), (74187, 2), (74188, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum769 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum770 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum771 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum769 (mem370 Elkies28.K28Z026.datum769 hm0) ⟨74186, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum770 (mem370 Elkies28.K28Z026.datum770 hm1) ⟨74187, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum771 (mem370 Elkies28.K28Z026.datum771 hm2) ⟨74188, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146034

namespace Row146035
local instance : Fact (Nat.Prime 940921) := ⟨Elkies28.K28Z026.datum774.prime⟩
noncomputable def split : SplitData 940921 where
  t0 := Elkies28.K28Z026.datum774.translatedRoot
  t1 := Elkies28.K28Z026.datum775.translatedRoot
  t2 := Elkies28.K28Z026.datum776.translatedRoot
  exponent := Elkies28.K28Z026.datum774.exponent
  root0 := Elkies28.K28Z026.datum774.root
  root1 := Elkies28.K28Z026.datum775.root
  root2 := Elkies28.K28Z026.datum776.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146035)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74191, by decide⟩ ⟨74192, by decide⟩ ⟨74193, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146035) = [(74191, 2), (74192, 2), (74193, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum774 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum775 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum776 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum774 (mem370 Elkies28.K28Z026.datum774 hm0) ⟨74191, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum775 (mem370 Elkies28.K28Z026.datum775 hm1) ⟨74192, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum776 (mem370 Elkies28.K28Z026.datum776 hm2) ⟨74193, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146035

namespace Row146036
local instance : Fact (Nat.Prime 940931) := ⟨Elkies28.K28Z026.datum777.prime⟩
noncomputable def split : SplitData 940931 where
  t0 := Elkies28.K28Z026.datum777.translatedRoot
  t1 := Elkies28.K28Z026.datum778.translatedRoot
  t2 := Elkies28.K28Z026.datum779.translatedRoot
  exponent := Elkies28.K28Z026.datum777.exponent
  root0 := Elkies28.K28Z026.datum777.root
  root1 := Elkies28.K28Z026.datum778.root
  root2 := Elkies28.K28Z026.datum779.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146036)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74194, by decide⟩ ⟨74195, by decide⟩ ⟨74196, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146036) = [(74194, 2), (74195, 2), (74196, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum777 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum778 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum779 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum777 (mem370 Elkies28.K28Z026.datum777 hm0) ⟨74194, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum778 (mem370 Elkies28.K28Z026.datum778 hm1) ⟨74195, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum779 (mem370 Elkies28.K28Z026.datum779 hm2) ⟨74196, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146036

namespace Row146037
local instance : Fact (Nat.Prime 941011) := ⟨Elkies28.K28Z026.datum782.prime⟩
noncomputable def split : SplitData 941011 where
  t0 := Elkies28.K28Z026.datum782.translatedRoot
  t1 := Elkies28.K28Z026.datum783.translatedRoot
  t2 := Elkies28.K28Z026.datum784.translatedRoot
  exponent := Elkies28.K28Z026.datum782.exponent
  root0 := Elkies28.K28Z026.datum782.root
  root1 := Elkies28.K28Z026.datum783.root
  root2 := Elkies28.K28Z026.datum784.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146037)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74199, by decide⟩ ⟨74200, by decide⟩ ⟨74201, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146037) = [(74199, 2), (74200, 2), (74201, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum782 ∈ Elkies28.K28C370.rawData := by simp [Elkies28.K28C370.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum783 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum784 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum782 (mem370 Elkies28.K28Z026.datum782 hm0) ⟨74199, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum783 (mem371 Elkies28.K28Z026.datum783 hm1) ⟨74200, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum784 (mem371 Elkies28.K28Z026.datum784 hm2) ⟨74201, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146037

namespace Row146038
local instance : Fact (Nat.Prime 941123) := ⟨Elkies28.K28Z026.datum789.prime⟩
noncomputable def split : SplitData 941123 where
  t0 := Elkies28.K28Z026.datum789.translatedRoot
  t1 := Elkies28.K28Z026.datum790.translatedRoot
  t2 := Elkies28.K28Z026.datum791.translatedRoot
  exponent := Elkies28.K28Z026.datum789.exponent
  root0 := Elkies28.K28Z026.datum789.root
  root1 := Elkies28.K28Z026.datum790.root
  root2 := Elkies28.K28Z026.datum791.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146038)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74206, by decide⟩ ⟨74207, by decide⟩ ⟨74208, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146038) = [(74206, 2), (74207, 2), (74208, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum789 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum790 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum791 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum789 (mem371 Elkies28.K28Z026.datum789 hm0) ⟨74206, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum790 (mem371 Elkies28.K28Z026.datum790 hm1) ⟨74207, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum791 (mem371 Elkies28.K28Z026.datum791 hm2) ⟨74208, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146038

namespace Row146039
local instance : Fact (Nat.Prime 941209) := ⟨Elkies28.K28Z026.datum795.prime⟩
noncomputable def split : SplitData 941209 where
  t0 := Elkies28.K28Z026.datum795.translatedRoot
  t1 := Elkies28.K28Z026.datum796.translatedRoot
  t2 := Elkies28.K28Z026.datum797.translatedRoot
  exponent := Elkies28.K28Z026.datum795.exponent
  root0 := Elkies28.K28Z026.datum795.root
  root1 := Elkies28.K28Z026.datum796.root
  root2 := Elkies28.K28Z026.datum797.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146039)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74212, by decide⟩ ⟨74213, by decide⟩ ⟨74214, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146039) = [(74212, 2), (74213, 2), (74214, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum795 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum796 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum797 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum795 (mem371 Elkies28.K28Z026.datum795 hm0) ⟨74212, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum796 (mem371 Elkies28.K28Z026.datum796 hm1) ⟨74213, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum797 (mem371 Elkies28.K28Z026.datum797 hm2) ⟨74214, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146039

namespace Row146040
local instance : Fact (Nat.Prime 941263) := ⟨Elkies28.K28Z026.datum799.prime⟩
noncomputable def split : SplitData 941263 where
  t0 := Elkies28.K28Z026.datum799.translatedRoot
  t1 := Elkies28.K28Z026.datum800.translatedRoot
  t2 := Elkies28.K28Z026.datum801.translatedRoot
  exponent := Elkies28.K28Z026.datum799.exponent
  root0 := Elkies28.K28Z026.datum799.root
  root1 := Elkies28.K28Z026.datum800.root
  root2 := Elkies28.K28Z026.datum801.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146040)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74216, by decide⟩ ⟨74217, by decide⟩ ⟨74218, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146040) = [(74216, 2), (74217, 2), (74218, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum799 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum800 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum801 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum799 (mem371 Elkies28.K28Z026.datum799 hm0) ⟨74216, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum800 (mem371 Elkies28.K28Z026.datum800 hm1) ⟨74217, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum801 (mem371 Elkies28.K28Z026.datum801 hm2) ⟨74218, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146040

namespace Row146041
local instance : Fact (Nat.Prime 941267) := ⟨Elkies28.K28Z026.datum802.prime⟩
noncomputable def split : SplitData 941267 where
  t0 := Elkies28.K28Z026.datum802.translatedRoot
  t1 := Elkies28.K28Z026.datum803.translatedRoot
  t2 := Elkies28.K28Z026.datum804.translatedRoot
  exponent := Elkies28.K28Z026.datum802.exponent
  root0 := Elkies28.K28Z026.datum802.root
  root1 := Elkies28.K28Z026.datum803.root
  root2 := Elkies28.K28Z026.datum804.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146041)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74219, by decide⟩ ⟨74220, by decide⟩ ⟨74221, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146041) = [(74219, 2), (74220, 2), (74221, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum802 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum803 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum804 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum802 (mem371 Elkies28.K28Z026.datum802 hm0) ⟨74219, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum803 (mem371 Elkies28.K28Z026.datum803 hm1) ⟨74220, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum804 (mem371 Elkies28.K28Z026.datum804 hm2) ⟨74221, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146041

namespace Row146042
local instance : Fact (Nat.Prime 941453) := ⟨Elkies28.K28Z026.datum809.prime⟩
noncomputable def split : SplitData 941453 where
  t0 := Elkies28.K28Z026.datum809.translatedRoot
  t1 := Elkies28.K28Z026.datum810.translatedRoot
  t2 := Elkies28.K28Z026.datum811.translatedRoot
  exponent := Elkies28.K28Z026.datum809.exponent
  root0 := Elkies28.K28Z026.datum809.root
  root1 := Elkies28.K28Z026.datum810.root
  root2 := Elkies28.K28Z026.datum811.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146042)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74226, by decide⟩ ⟨74227, by decide⟩ ⟨74228, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146042) = [(74226, 2), (74227, 2), (74228, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum809 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum810 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum811 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum809 (mem371 Elkies28.K28Z026.datum809 hm0) ⟨74226, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum810 (mem371 Elkies28.K28Z026.datum810 hm1) ⟨74227, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum811 (mem371 Elkies28.K28Z026.datum811 hm2) ⟨74228, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146042

namespace Row146043
local instance : Fact (Nat.Prime 941489) := ⟨Elkies28.K28Z026.datum815.prime⟩
noncomputable def split : SplitData 941489 where
  t0 := Elkies28.K28Z026.datum815.translatedRoot
  t1 := Elkies28.K28Z026.datum816.translatedRoot
  t2 := Elkies28.K28Z026.datum817.translatedRoot
  exponent := Elkies28.K28Z026.datum815.exponent
  root0 := Elkies28.K28Z026.datum815.root
  root1 := Elkies28.K28Z026.datum816.root
  root2 := Elkies28.K28Z026.datum817.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146043)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74232, by decide⟩ ⟨74233, by decide⟩ ⟨74234, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146043) = [(74232, 2), (74233, 2), (74234, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum815 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum816 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum817 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum815 (mem371 Elkies28.K28Z026.datum815 hm0) ⟨74232, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum816 (mem371 Elkies28.K28Z026.datum816 hm1) ⟨74233, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum817 (mem371 Elkies28.K28Z026.datum817 hm2) ⟨74234, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146043

namespace Row146044
local instance : Fact (Nat.Prime 941593) := ⟨Elkies28.K28Z026.datum826.prime⟩
noncomputable def split : SplitData 941593 where
  t0 := Elkies28.K28Z026.datum826.translatedRoot
  t1 := Elkies28.K28Z026.datum827.translatedRoot
  t2 := Elkies28.K28Z026.datum828.translatedRoot
  exponent := Elkies28.K28Z026.datum826.exponent
  root0 := Elkies28.K28Z026.datum826.root
  root1 := Elkies28.K28Z026.datum827.root
  root2 := Elkies28.K28Z026.datum828.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146044)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74243, by decide⟩ ⟨74244, by decide⟩ ⟨74245, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146044) = [(74243, 2), (74244, 2), (74245, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum826 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum827 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum828 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum826 (mem371 Elkies28.K28Z026.datum826 hm0) ⟨74243, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum827 (mem371 Elkies28.K28Z026.datum827 hm1) ⟨74244, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum828 (mem371 Elkies28.K28Z026.datum828 hm2) ⟨74245, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146044

namespace Row146045
local instance : Fact (Nat.Prime 941671) := ⟨Elkies28.K28Z026.datum831.prime⟩
noncomputable def split : SplitData 941671 where
  t0 := Elkies28.K28Z026.datum831.translatedRoot
  t1 := Elkies28.K28Z026.datum832.translatedRoot
  t2 := Elkies28.K28Z026.datum833.translatedRoot
  exponent := Elkies28.K28Z026.datum831.exponent
  root0 := Elkies28.K28Z026.datum831.root
  root1 := Elkies28.K28Z026.datum832.root
  root2 := Elkies28.K28Z026.datum833.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146045)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74248, by decide⟩ ⟨74249, by decide⟩ ⟨74250, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146045) = [(74248, 2), (74249, 2), (74250, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum831 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum832 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum833 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum831 (mem371 Elkies28.K28Z026.datum831 hm0) ⟨74248, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum832 (mem371 Elkies28.K28Z026.datum832 hm1) ⟨74249, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum833 (mem371 Elkies28.K28Z026.datum833 hm2) ⟨74250, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146045

namespace Row146046
local instance : Fact (Nat.Prime 941771) := ⟨Elkies28.K28Z026.datum838.prime⟩
noncomputable def split : SplitData 941771 where
  t0 := Elkies28.K28Z026.datum838.translatedRoot
  t1 := Elkies28.K28Z026.datum839.translatedRoot
  t2 := Elkies28.K28Z026.datum840.translatedRoot
  exponent := Elkies28.K28Z026.datum838.exponent
  root0 := Elkies28.K28Z026.datum838.root
  root1 := Elkies28.K28Z026.datum839.root
  root2 := Elkies28.K28Z026.datum840.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146046)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74255, by decide⟩ ⟨74256, by decide⟩ ⟨74257, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146046) = [(74255, 2), (74256, 2), (74257, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum838 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum839 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum840 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum838 (mem371 Elkies28.K28Z026.datum838 hm0) ⟨74255, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum839 (mem371 Elkies28.K28Z026.datum839 hm1) ⟨74256, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum840 (mem371 Elkies28.K28Z026.datum840 hm2) ⟨74257, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146046

namespace Row146047
local instance : Fact (Nat.Prime 941813) := ⟨Elkies28.K28Z026.datum842.prime⟩
noncomputable def split : SplitData 941813 where
  t0 := Elkies28.K28Z026.datum842.translatedRoot
  t1 := Elkies28.K28Z026.datum843.translatedRoot
  t2 := Elkies28.K28Z026.datum844.translatedRoot
  exponent := Elkies28.K28Z026.datum842.exponent
  root0 := Elkies28.K28Z026.datum842.root
  root1 := Elkies28.K28Z026.datum843.root
  root2 := Elkies28.K28Z026.datum844.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146047)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74259, by decide⟩ ⟨74260, by decide⟩ ⟨74261, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146047) = [(74259, 2), (74260, 2), (74261, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum842 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum843 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum844 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum842 (mem371 Elkies28.K28Z026.datum842 hm0) ⟨74259, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum843 (mem371 Elkies28.K28Z026.datum843 hm1) ⟨74260, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum844 (mem371 Elkies28.K28Z026.datum844 hm2) ⟨74261, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146047

def part000 : List (Fin 149155) := [rowFin 145948, rowFin 145949, rowFin 145950, rowFin 145951, rowFin 145952, rowFin 145953, rowFin 145954, rowFin 145955, rowFin 145956, rowFin 145957]

def part001 : List (Fin 149155) := [rowFin 145958, rowFin 145959, rowFin 145960, rowFin 145961, rowFin 145962, rowFin 145963, rowFin 145964, rowFin 145965, rowFin 145966, rowFin 145967]

def part002 : List (Fin 149155) := [rowFin 145968, rowFin 145969, rowFin 145970, rowFin 145971, rowFin 145972, rowFin 145973, rowFin 145974, rowFin 145975, rowFin 145976, rowFin 145977]

def part003 : List (Fin 149155) := [rowFin 145978, rowFin 145979, rowFin 145980, rowFin 145981, rowFin 145982, rowFin 145983, rowFin 145984, rowFin 145985, rowFin 145986, rowFin 145987]

def part004 : List (Fin 149155) := [rowFin 145988, rowFin 145989, rowFin 145990, rowFin 145991, rowFin 145992, rowFin 145993, rowFin 145994, rowFin 145995, rowFin 145996, rowFin 145997]

def part005 : List (Fin 149155) := [rowFin 145998, rowFin 145999, rowFin 146000, rowFin 146001, rowFin 146002, rowFin 146003, rowFin 146004, rowFin 146005, rowFin 146006, rowFin 146007]

def part006 : List (Fin 149155) := [rowFin 146008, rowFin 146009, rowFin 146010, rowFin 146011, rowFin 146012, rowFin 146013, rowFin 146014, rowFin 146015, rowFin 146016, rowFin 146017]

def part007 : List (Fin 149155) := [rowFin 146018, rowFin 146019, rowFin 146020, rowFin 146021, rowFin 146022, rowFin 146023, rowFin 146024, rowFin 146025, rowFin 146026, rowFin 146027]

def part008 : List (Fin 149155) := [rowFin 146028, rowFin 146029, rowFin 146030, rowFin 146031, rowFin 146032, rowFin 146033, rowFin 146034, rowFin 146035, rowFin 146036, rowFin 146037]

def part009 : List (Fin 149155) := [rowFin 146038, rowFin 146039, rowFin 146040, rowFin 146041, rowFin 146042, rowFin 146043, rowFin 146044, rowFin 146045, rowFin 146046, rowFin 146047]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145948.done (And.intro Row145949.done (And.intro Row145950.done (And.intro Row145951.done (And.intro Row145952.done (And.intro Row145953.done (And.intro Row145954.done (And.intro Row145955.done (And.intro Row145956.done (Row145957.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145958.done (And.intro Row145959.done (And.intro Row145960.done (And.intro Row145961.done (And.intro Row145962.done (And.intro Row145963.done (And.intro Row145964.done (And.intro Row145965.done (And.intro Row145966.done (Row145967.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145968.done (And.intro Row145969.done (And.intro Row145970.done (And.intro Row145971.done (And.intro Row145972.done (And.intro Row145973.done (And.intro Row145974.done (And.intro Row145975.done (And.intro Row145976.done (Row145977.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145978.done (And.intro Row145979.done (And.intro Row145980.done (And.intro Row145981.done (And.intro Row145982.done (And.intro Row145983.done (And.intro Row145984.done (And.intro Row145985.done (And.intro Row145986.done (Row145987.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145988.done (And.intro Row145989.done (And.intro Row145990.done (And.intro Row145991.done (And.intro Row145992.done (And.intro Row145993.done (And.intro Row145994.done (And.intro Row145995.done (And.intro Row145996.done (Row145997.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145998.done (And.intro Row145999.done (And.intro Row146000.done (And.intro Row146001.done (And.intro Row146002.done (And.intro Row146003.done (And.intro Row146004.done (And.intro Row146005.done (And.intro Row146006.done (Row146007.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146008.done (And.intro Row146009.done (And.intro Row146010.done (And.intro Row146011.done (And.intro Row146012.done (And.intro Row146013.done (And.intro Row146014.done (And.intro Row146015.done (And.intro Row146016.done (Row146017.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146018.done (And.intro Row146019.done (And.intro Row146020.done (And.intro Row146021.done (And.intro Row146022.done (And.intro Row146023.done (And.intro Row146024.done (And.intro Row146025.done (And.intro Row146026.done (Row146027.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146028.done (And.intro Row146029.done (And.intro Row146030.done (And.intro Row146031.done (And.intro Row146032.done (And.intro Row146033.done (And.intro Row146034.done (And.intro Row146035.done (And.intro Row146036.done (Row146037.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146038.done (And.intro Row146039.done (And.intro Row146040.done (And.intro Row146041.done (And.intro Row146042.done (And.intro Row146043.done (And.intro Row146044.done (And.intro Row146045.done (And.intro Row146046.done (Row146047.done)))))))))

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
end Elkies28.ScalarShards.G124
