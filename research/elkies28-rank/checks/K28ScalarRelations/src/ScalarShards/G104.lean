import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Z014
import roots.K28Z015

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G104
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem309 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C309.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N004.rawData,
    Elkies28.K28T00N038.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))

private lemma mem310 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C310.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N004.rawData,
    Elkies28.K28T00N038.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr h)))))))))))

private lemma mem311 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C311.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N004.rawData,
    Elkies28.K28T00N038.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr h))))))))))

private lemma mem312 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C312.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N004.rawData,
    Elkies28.K28T00N039.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))))))))))))

namespace Row143948
local instance : Fact (Nat.Prime 775363) := ⟨Elkies28.K28Z014.datum477.prime⟩
noncomputable def split : SplitData 775363 where
  t0 := Elkies28.K28Z014.datum477.translatedRoot
  t1 := Elkies28.K28Z014.datum478.translatedRoot
  t2 := Elkies28.K28Z014.datum479.translatedRoot
  exponent := Elkies28.K28Z014.datum477.exponent
  root0 := Elkies28.K28Z014.datum477.root
  root1 := Elkies28.K28Z014.datum478.root
  root2 := Elkies28.K28Z014.datum479.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143948)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61894, by decide⟩ ⟨61895, by decide⟩ ⟨61896, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143948) = [(61894, 2), (61895, 2), (61896, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum477 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum478 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum479 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum477 (mem309 Elkies28.K28Z014.datum477 hm0) ⟨61894, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum478 (mem309 Elkies28.K28Z014.datum478 hm1) ⟨61895, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum479 (mem309 Elkies28.K28Z014.datum479 hm2) ⟨61896, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143948

namespace Row143949
local instance : Fact (Nat.Prime 775451) := ⟨Elkies28.K28Z014.datum484.prime⟩
noncomputable def split : SplitData 775451 where
  t0 := Elkies28.K28Z014.datum484.translatedRoot
  t1 := Elkies28.K28Z014.datum485.translatedRoot
  t2 := Elkies28.K28Z014.datum486.translatedRoot
  exponent := Elkies28.K28Z014.datum484.exponent
  root0 := Elkies28.K28Z014.datum484.root
  root1 := Elkies28.K28Z014.datum485.root
  root2 := Elkies28.K28Z014.datum486.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143949)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61901, by decide⟩ ⟨61902, by decide⟩ ⟨61903, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143949) = [(61901, 2), (61902, 2), (61903, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum484 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum485 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum486 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum484 (mem309 Elkies28.K28Z014.datum484 hm0) ⟨61901, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum485 (mem309 Elkies28.K28Z014.datum485 hm1) ⟨61902, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum486 (mem309 Elkies28.K28Z014.datum486 hm2) ⟨61903, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143949

namespace Row143950
local instance : Fact (Nat.Prime 775573) := ⟨Elkies28.K28Z014.datum491.prime⟩
noncomputable def split : SplitData 775573 where
  t0 := Elkies28.K28Z014.datum491.translatedRoot
  t1 := Elkies28.K28Z014.datum492.translatedRoot
  t2 := Elkies28.K28Z014.datum493.translatedRoot
  exponent := Elkies28.K28Z014.datum491.exponent
  root0 := Elkies28.K28Z014.datum491.root
  root1 := Elkies28.K28Z014.datum492.root
  root2 := Elkies28.K28Z014.datum493.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143950)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61908, by decide⟩ ⟨61909, by decide⟩ ⟨61910, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143950) = [(61908, 2), (61909, 2), (61910, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum491 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum492 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum493 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum491 (mem309 Elkies28.K28Z014.datum491 hm0) ⟨61908, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum492 (mem309 Elkies28.K28Z014.datum492 hm1) ⟨61909, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum493 (mem309 Elkies28.K28Z014.datum493 hm2) ⟨61910, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143950

namespace Row143951
local instance : Fact (Nat.Prime 775669) := ⟨Elkies28.K28Z014.datum495.prime⟩
noncomputable def split : SplitData 775669 where
  t0 := Elkies28.K28Z014.datum495.translatedRoot
  t1 := Elkies28.K28Z014.datum496.translatedRoot
  t2 := Elkies28.K28Z014.datum497.translatedRoot
  exponent := Elkies28.K28Z014.datum495.exponent
  root0 := Elkies28.K28Z014.datum495.root
  root1 := Elkies28.K28Z014.datum496.root
  root2 := Elkies28.K28Z014.datum497.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143951)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61912, by decide⟩ ⟨61913, by decide⟩ ⟨61914, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143951) = [(61912, 2), (61913, 2), (61914, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum495 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum496 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum497 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum495 (mem309 Elkies28.K28Z014.datum495 hm0) ⟨61912, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum496 (mem309 Elkies28.K28Z014.datum496 hm1) ⟨61913, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum497 (mem309 Elkies28.K28Z014.datum497 hm2) ⟨61914, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143951

namespace Row143952
local instance : Fact (Nat.Prime 775681) := ⟨Elkies28.K28Z014.datum498.prime⟩
noncomputable def split : SplitData 775681 where
  t0 := Elkies28.K28Z014.datum498.translatedRoot
  t1 := Elkies28.K28Z014.datum499.translatedRoot
  t2 := Elkies28.K28Z014.datum500.translatedRoot
  exponent := Elkies28.K28Z014.datum498.exponent
  root0 := Elkies28.K28Z014.datum498.root
  root1 := Elkies28.K28Z014.datum499.root
  root2 := Elkies28.K28Z014.datum500.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143952)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61915, by decide⟩ ⟨61916, by decide⟩ ⟨61917, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143952) = [(61915, 2), (61916, 2), (61917, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum498 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum499 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum500 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum498 (mem309 Elkies28.K28Z014.datum498 hm0) ⟨61915, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum499 (mem309 Elkies28.K28Z014.datum499 hm1) ⟨61916, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum500 (mem309 Elkies28.K28Z014.datum500 hm2) ⟨61917, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143952

namespace Row143953
local instance : Fact (Nat.Prime 775711) := ⟨Elkies28.K28Z014.datum501.prime⟩
noncomputable def split : SplitData 775711 where
  t0 := Elkies28.K28Z014.datum501.translatedRoot
  t1 := Elkies28.K28Z014.datum502.translatedRoot
  t2 := Elkies28.K28Z014.datum503.translatedRoot
  exponent := Elkies28.K28Z014.datum501.exponent
  root0 := Elkies28.K28Z014.datum501.root
  root1 := Elkies28.K28Z014.datum502.root
  root2 := Elkies28.K28Z014.datum503.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143953)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61918, by decide⟩ ⟨61919, by decide⟩ ⟨61920, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143953) = [(61918, 2), (61919, 2), (61920, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum501 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum502 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum503 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum501 (mem309 Elkies28.K28Z014.datum501 hm0) ⟨61918, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum502 (mem309 Elkies28.K28Z014.datum502 hm1) ⟨61919, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum503 (mem309 Elkies28.K28Z014.datum503 hm2) ⟨61920, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143953

namespace Row143954
local instance : Fact (Nat.Prime 775777) := ⟨Elkies28.K28Z014.datum508.prime⟩
noncomputable def split : SplitData 775777 where
  t0 := Elkies28.K28Z014.datum508.translatedRoot
  t1 := Elkies28.K28Z014.datum509.translatedRoot
  t2 := Elkies28.K28Z014.datum510.translatedRoot
  exponent := Elkies28.K28Z014.datum508.exponent
  root0 := Elkies28.K28Z014.datum508.root
  root1 := Elkies28.K28Z014.datum509.root
  root2 := Elkies28.K28Z014.datum510.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143954)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61925, by decide⟩ ⟨61926, by decide⟩ ⟨61927, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143954) = [(61925, 2), (61926, 2), (61927, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum508 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum509 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum510 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum508 (mem309 Elkies28.K28Z014.datum508 hm0) ⟨61925, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum509 (mem309 Elkies28.K28Z014.datum509 hm1) ⟨61926, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum510 (mem309 Elkies28.K28Z014.datum510 hm2) ⟨61927, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143954

namespace Row143955
local instance : Fact (Nat.Prime 775861) := ⟨Elkies28.K28Z014.datum515.prime⟩
noncomputable def split : SplitData 775861 where
  t0 := Elkies28.K28Z014.datum515.translatedRoot
  t1 := Elkies28.K28Z014.datum516.translatedRoot
  t2 := Elkies28.K28Z014.datum517.translatedRoot
  exponent := Elkies28.K28Z014.datum515.exponent
  root0 := Elkies28.K28Z014.datum515.root
  root1 := Elkies28.K28Z014.datum516.root
  root2 := Elkies28.K28Z014.datum517.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143955)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61932, by decide⟩ ⟨61933, by decide⟩ ⟨61934, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143955) = [(61932, 2), (61933, 2), (61934, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum515 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum516 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum517 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum515 (mem309 Elkies28.K28Z014.datum515 hm0) ⟨61932, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum516 (mem309 Elkies28.K28Z014.datum516 hm1) ⟨61933, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum517 (mem309 Elkies28.K28Z014.datum517 hm2) ⟨61934, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143955

namespace Row143956
local instance : Fact (Nat.Prime 775889) := ⟨Elkies28.K28Z014.datum519.prime⟩
noncomputable def split : SplitData 775889 where
  t0 := Elkies28.K28Z014.datum519.translatedRoot
  t1 := Elkies28.K28Z014.datum520.translatedRoot
  t2 := Elkies28.K28Z014.datum521.translatedRoot
  exponent := Elkies28.K28Z014.datum519.exponent
  root0 := Elkies28.K28Z014.datum519.root
  root1 := Elkies28.K28Z014.datum520.root
  root2 := Elkies28.K28Z014.datum521.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143956)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61936, by decide⟩ ⟨61937, by decide⟩ ⟨61938, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143956) = [(61936, 2), (61937, 2), (61938, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum519 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum520 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum521 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum519 (mem309 Elkies28.K28Z014.datum519 hm0) ⟨61936, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum520 (mem309 Elkies28.K28Z014.datum520 hm1) ⟨61937, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum521 (mem309 Elkies28.K28Z014.datum521 hm2) ⟨61938, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143956

namespace Row143957
local instance : Fact (Nat.Prime 775919) := ⟨Elkies28.K28Z014.datum522.prime⟩
noncomputable def split : SplitData 775919 where
  t0 := Elkies28.K28Z014.datum522.translatedRoot
  t1 := Elkies28.K28Z014.datum523.translatedRoot
  t2 := Elkies28.K28Z014.datum524.translatedRoot
  exponent := Elkies28.K28Z014.datum522.exponent
  root0 := Elkies28.K28Z014.datum522.root
  root1 := Elkies28.K28Z014.datum523.root
  root2 := Elkies28.K28Z014.datum524.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143957)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61939, by decide⟩ ⟨61940, by decide⟩ ⟨61941, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143957) = [(61939, 2), (61940, 2), (61941, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum522 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum523 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum524 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum522 (mem309 Elkies28.K28Z014.datum522 hm0) ⟨61939, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum523 (mem309 Elkies28.K28Z014.datum523 hm1) ⟨61940, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum524 (mem309 Elkies28.K28Z014.datum524 hm2) ⟨61941, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143957

namespace Row143958
local instance : Fact (Nat.Prime 775939) := ⟨Elkies28.K28Z014.datum526.prime⟩
noncomputable def split : SplitData 775939 where
  t0 := Elkies28.K28Z014.datum526.translatedRoot
  t1 := Elkies28.K28Z014.datum527.translatedRoot
  t2 := Elkies28.K28Z014.datum528.translatedRoot
  exponent := Elkies28.K28Z014.datum526.exponent
  root0 := Elkies28.K28Z014.datum526.root
  root1 := Elkies28.K28Z014.datum527.root
  root2 := Elkies28.K28Z014.datum528.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143958)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61943, by decide⟩ ⟨61944, by decide⟩ ⟨61945, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143958) = [(61943, 2), (61944, 2), (61945, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum526 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum527 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum528 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum526 (mem309 Elkies28.K28Z014.datum526 hm0) ⟨61943, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum527 (mem309 Elkies28.K28Z014.datum527 hm1) ⟨61944, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum528 (mem309 Elkies28.K28Z014.datum528 hm2) ⟨61945, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143958

namespace Row143959
local instance : Fact (Nat.Prime 775949) := ⟨Elkies28.K28Z014.datum529.prime⟩
noncomputable def split : SplitData 775949 where
  t0 := Elkies28.K28Z014.datum529.translatedRoot
  t1 := Elkies28.K28Z014.datum530.translatedRoot
  t2 := Elkies28.K28Z014.datum531.translatedRoot
  exponent := Elkies28.K28Z014.datum529.exponent
  root0 := Elkies28.K28Z014.datum529.root
  root1 := Elkies28.K28Z014.datum530.root
  root2 := Elkies28.K28Z014.datum531.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143959)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61946, by decide⟩ ⟨61947, by decide⟩ ⟨61948, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143959) = [(61946, 2), (61947, 2), (61948, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum529 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum530 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum531 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum529 (mem309 Elkies28.K28Z014.datum529 hm0) ⟨61946, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum530 (mem309 Elkies28.K28Z014.datum530 hm1) ⟨61947, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum531 (mem309 Elkies28.K28Z014.datum531 hm2) ⟨61948, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143959

namespace Row143960
local instance : Fact (Nat.Prime 776059) := ⟨Elkies28.K28Z014.datum536.prime⟩
noncomputable def split : SplitData 776059 where
  t0 := Elkies28.K28Z014.datum536.translatedRoot
  t1 := Elkies28.K28Z014.datum537.translatedRoot
  t2 := Elkies28.K28Z014.datum538.translatedRoot
  exponent := Elkies28.K28Z014.datum536.exponent
  root0 := Elkies28.K28Z014.datum536.root
  root1 := Elkies28.K28Z014.datum537.root
  root2 := Elkies28.K28Z014.datum538.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143960)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61953, by decide⟩ ⟨61954, by decide⟩ ⟨61955, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143960) = [(61953, 2), (61954, 2), (61955, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum536 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum537 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum538 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum536 (mem309 Elkies28.K28Z014.datum536 hm0) ⟨61953, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum537 (mem309 Elkies28.K28Z014.datum537 hm1) ⟨61954, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum538 (mem309 Elkies28.K28Z014.datum538 hm2) ⟨61955, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143960

namespace Row143961
local instance : Fact (Nat.Prime 776143) := ⟨Elkies28.K28Z014.datum543.prime⟩
noncomputable def split : SplitData 776143 where
  t0 := Elkies28.K28Z014.datum543.translatedRoot
  t1 := Elkies28.K28Z014.datum544.translatedRoot
  t2 := Elkies28.K28Z014.datum545.translatedRoot
  exponent := Elkies28.K28Z014.datum543.exponent
  root0 := Elkies28.K28Z014.datum543.root
  root1 := Elkies28.K28Z014.datum544.root
  root2 := Elkies28.K28Z014.datum545.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143961)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61960, by decide⟩ ⟨61961, by decide⟩ ⟨61962, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143961) = [(61960, 2), (61961, 2), (61962, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum543 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum544 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum545 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum543 (mem309 Elkies28.K28Z014.datum543 hm0) ⟨61960, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum544 (mem309 Elkies28.K28Z014.datum544 hm1) ⟨61961, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum545 (mem309 Elkies28.K28Z014.datum545 hm2) ⟨61962, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143961

namespace Row143962
local instance : Fact (Nat.Prime 776233) := ⟨Elkies28.K28Z014.datum552.prime⟩
noncomputable def split : SplitData 776233 where
  t0 := Elkies28.K28Z014.datum552.translatedRoot
  t1 := Elkies28.K28Z014.datum553.translatedRoot
  t2 := Elkies28.K28Z014.datum554.translatedRoot
  exponent := Elkies28.K28Z014.datum552.exponent
  root0 := Elkies28.K28Z014.datum552.root
  root1 := Elkies28.K28Z014.datum553.root
  root2 := Elkies28.K28Z014.datum554.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143962)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61969, by decide⟩ ⟨61970, by decide⟩ ⟨61971, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143962) = [(61969, 2), (61970, 2), (61971, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum552 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum553 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum554 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum552 (mem309 Elkies28.K28Z014.datum552 hm0) ⟨61969, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum553 (mem309 Elkies28.K28Z014.datum553 hm1) ⟨61970, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum554 (mem309 Elkies28.K28Z014.datum554 hm2) ⟨61971, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143962

namespace Row143963
local instance : Fact (Nat.Prime 776449) := ⟨Elkies28.K28Z014.datum562.prime⟩
noncomputable def split : SplitData 776449 where
  t0 := Elkies28.K28Z014.datum562.translatedRoot
  t1 := Elkies28.K28Z014.datum563.translatedRoot
  t2 := Elkies28.K28Z014.datum564.translatedRoot
  exponent := Elkies28.K28Z014.datum562.exponent
  root0 := Elkies28.K28Z014.datum562.root
  root1 := Elkies28.K28Z014.datum563.root
  root2 := Elkies28.K28Z014.datum564.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143963)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61979, by decide⟩ ⟨61980, by decide⟩ ⟨61981, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143963) = [(61979, 2), (61980, 2), (61981, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum562 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum563 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum564 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum562 (mem309 Elkies28.K28Z014.datum562 hm0) ⟨61979, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum563 (mem309 Elkies28.K28Z014.datum563 hm1) ⟨61980, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum564 (mem309 Elkies28.K28Z014.datum564 hm2) ⟨61981, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143963

namespace Row143964
local instance : Fact (Nat.Prime 776467) := ⟨Elkies28.K28Z014.datum565.prime⟩
noncomputable def split : SplitData 776467 where
  t0 := Elkies28.K28Z014.datum565.translatedRoot
  t1 := Elkies28.K28Z014.datum566.translatedRoot
  t2 := Elkies28.K28Z014.datum567.translatedRoot
  exponent := Elkies28.K28Z014.datum565.exponent
  root0 := Elkies28.K28Z014.datum565.root
  root1 := Elkies28.K28Z014.datum566.root
  root2 := Elkies28.K28Z014.datum567.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143964)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61982, by decide⟩ ⟨61983, by decide⟩ ⟨61984, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143964) = [(61982, 2), (61983, 2), (61984, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum565 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum566 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum567 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum565 (mem309 Elkies28.K28Z014.datum565 hm0) ⟨61982, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum566 (mem309 Elkies28.K28Z014.datum566 hm1) ⟨61983, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum567 (mem309 Elkies28.K28Z014.datum567 hm2) ⟨61984, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143964

namespace Row143965
local instance : Fact (Nat.Prime 776513) := ⟨Elkies28.K28Z014.datum571.prime⟩
noncomputable def split : SplitData 776513 where
  t0 := Elkies28.K28Z014.datum571.translatedRoot
  t1 := Elkies28.K28Z014.datum572.translatedRoot
  t2 := Elkies28.K28Z014.datum573.translatedRoot
  exponent := Elkies28.K28Z014.datum571.exponent
  root0 := Elkies28.K28Z014.datum571.root
  root1 := Elkies28.K28Z014.datum572.root
  root2 := Elkies28.K28Z014.datum573.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143965)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61988, by decide⟩ ⟨61989, by decide⟩ ⟨61990, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143965) = [(61988, 2), (61989, 2), (61990, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum571 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum572 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum573 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum571 (mem309 Elkies28.K28Z014.datum571 hm0) ⟨61988, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum572 (mem309 Elkies28.K28Z014.datum572 hm1) ⟨61989, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum573 (mem309 Elkies28.K28Z014.datum573 hm2) ⟨61990, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143965

namespace Row143966
local instance : Fact (Nat.Prime 776521) := ⟨Elkies28.K28Z014.datum574.prime⟩
noncomputable def split : SplitData 776521 where
  t0 := Elkies28.K28Z014.datum574.translatedRoot
  t1 := Elkies28.K28Z014.datum575.translatedRoot
  t2 := Elkies28.K28Z014.datum576.translatedRoot
  exponent := Elkies28.K28Z014.datum574.exponent
  root0 := Elkies28.K28Z014.datum574.root
  root1 := Elkies28.K28Z014.datum575.root
  root2 := Elkies28.K28Z014.datum576.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143966)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61991, by decide⟩ ⟨61992, by decide⟩ ⟨61993, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143966) = [(61991, 2), (61992, 2), (61993, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum574 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum575 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum576 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum574 (mem309 Elkies28.K28Z014.datum574 hm0) ⟨61991, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum575 (mem309 Elkies28.K28Z014.datum575 hm1) ⟨61992, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum576 (mem309 Elkies28.K28Z014.datum576 hm2) ⟨61993, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143966

namespace Row143967
local instance : Fact (Nat.Prime 776693) := ⟨Elkies28.K28Z014.datum582.prime⟩
noncomputable def split : SplitData 776693 where
  t0 := Elkies28.K28Z014.datum582.translatedRoot
  t1 := Elkies28.K28Z014.datum583.translatedRoot
  t2 := Elkies28.K28Z014.datum584.translatedRoot
  exponent := Elkies28.K28Z014.datum582.exponent
  root0 := Elkies28.K28Z014.datum582.root
  root1 := Elkies28.K28Z014.datum583.root
  root2 := Elkies28.K28Z014.datum584.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143967)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61999, by decide⟩ ⟨62000, by decide⟩ ⟨62001, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143967) = [(61999, 2), (62000, 2), (62001, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum582 ∈ Elkies28.K28C309.rawData := by simp [Elkies28.K28C309.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum583 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum584 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum582 (mem309 Elkies28.K28Z014.datum582 hm0) ⟨61999, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum583 (mem310 Elkies28.K28Z014.datum583 hm1) ⟨62000, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum584 (mem310 Elkies28.K28Z014.datum584 hm2) ⟨62001, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143967

namespace Row143968
local instance : Fact (Nat.Prime 776759) := ⟨Elkies28.K28Z014.datum587.prime⟩
noncomputable def split : SplitData 776759 where
  t0 := Elkies28.K28Z014.datum587.translatedRoot
  t1 := Elkies28.K28Z014.datum588.translatedRoot
  t2 := Elkies28.K28Z014.datum589.translatedRoot
  exponent := Elkies28.K28Z014.datum587.exponent
  root0 := Elkies28.K28Z014.datum587.root
  root1 := Elkies28.K28Z014.datum588.root
  root2 := Elkies28.K28Z014.datum589.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143968)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62004, by decide⟩ ⟨62005, by decide⟩ ⟨62006, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143968) = [(62004, 2), (62005, 2), (62006, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum587 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum588 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum589 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum587 (mem310 Elkies28.K28Z014.datum587 hm0) ⟨62004, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum588 (mem310 Elkies28.K28Z014.datum588 hm1) ⟨62005, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum589 (mem310 Elkies28.K28Z014.datum589 hm2) ⟨62006, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143968

namespace Row143969
local instance : Fact (Nat.Prime 776851) := ⟨Elkies28.K28Z014.datum592.prime⟩
noncomputable def split : SplitData 776851 where
  t0 := Elkies28.K28Z014.datum592.translatedRoot
  t1 := Elkies28.K28Z014.datum593.translatedRoot
  t2 := Elkies28.K28Z014.datum594.translatedRoot
  exponent := Elkies28.K28Z014.datum592.exponent
  root0 := Elkies28.K28Z014.datum592.root
  root1 := Elkies28.K28Z014.datum593.root
  root2 := Elkies28.K28Z014.datum594.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143969)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62009, by decide⟩ ⟨62010, by decide⟩ ⟨62011, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143969) = [(62009, 2), (62010, 2), (62011, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum592 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum593 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum594 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum592 (mem310 Elkies28.K28Z014.datum592 hm0) ⟨62009, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum593 (mem310 Elkies28.K28Z014.datum593 hm1) ⟨62010, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum594 (mem310 Elkies28.K28Z014.datum594 hm2) ⟨62011, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143969

namespace Row143970
local instance : Fact (Nat.Prime 776869) := ⟨Elkies28.K28Z014.datum596.prime⟩
noncomputable def split : SplitData 776869 where
  t0 := Elkies28.K28Z014.datum596.translatedRoot
  t1 := Elkies28.K28Z014.datum597.translatedRoot
  t2 := Elkies28.K28Z014.datum598.translatedRoot
  exponent := Elkies28.K28Z014.datum596.exponent
  root0 := Elkies28.K28Z014.datum596.root
  root1 := Elkies28.K28Z014.datum597.root
  root2 := Elkies28.K28Z014.datum598.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143970)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62013, by decide⟩ ⟨62014, by decide⟩ ⟨62015, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143970) = [(62013, 2), (62014, 2), (62015, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum596 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum597 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum598 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum596 (mem310 Elkies28.K28Z014.datum596 hm0) ⟨62013, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum597 (mem310 Elkies28.K28Z014.datum597 hm1) ⟨62014, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum598 (mem310 Elkies28.K28Z014.datum598 hm2) ⟨62015, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143970

namespace Row143971
local instance : Fact (Nat.Prime 776969) := ⟨Elkies28.K28Z014.datum604.prime⟩
noncomputable def split : SplitData 776969 where
  t0 := Elkies28.K28Z014.datum604.translatedRoot
  t1 := Elkies28.K28Z014.datum605.translatedRoot
  t2 := Elkies28.K28Z014.datum606.translatedRoot
  exponent := Elkies28.K28Z014.datum604.exponent
  root0 := Elkies28.K28Z014.datum604.root
  root1 := Elkies28.K28Z014.datum605.root
  root2 := Elkies28.K28Z014.datum606.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143971)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62021, by decide⟩ ⟨62022, by decide⟩ ⟨62023, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143971) = [(62021, 2), (62022, 2), (62023, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum604 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum605 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum606 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum604 (mem310 Elkies28.K28Z014.datum604 hm0) ⟨62021, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum605 (mem310 Elkies28.K28Z014.datum605 hm1) ⟨62022, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum606 (mem310 Elkies28.K28Z014.datum606 hm2) ⟨62023, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143971

namespace Row143972
local instance : Fact (Nat.Prime 776977) := ⟨Elkies28.K28Z014.datum607.prime⟩
noncomputable def split : SplitData 776977 where
  t0 := Elkies28.K28Z014.datum607.translatedRoot
  t1 := Elkies28.K28Z014.datum608.translatedRoot
  t2 := Elkies28.K28Z014.datum609.translatedRoot
  exponent := Elkies28.K28Z014.datum607.exponent
  root0 := Elkies28.K28Z014.datum607.root
  root1 := Elkies28.K28Z014.datum608.root
  root2 := Elkies28.K28Z014.datum609.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143972)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62024, by decide⟩ ⟨62025, by decide⟩ ⟨62026, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143972) = [(62024, 2), (62025, 2), (62026, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum607 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum608 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum609 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum607 (mem310 Elkies28.K28Z014.datum607 hm0) ⟨62024, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum608 (mem310 Elkies28.K28Z014.datum608 hm1) ⟨62025, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum609 (mem310 Elkies28.K28Z014.datum609 hm2) ⟨62026, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143972

namespace Row143973
local instance : Fact (Nat.Prime 777137) := ⟨Elkies28.K28Z014.datum616.prime⟩
noncomputable def split : SplitData 777137 where
  t0 := Elkies28.K28Z014.datum616.translatedRoot
  t1 := Elkies28.K28Z014.datum617.translatedRoot
  t2 := Elkies28.K28Z014.datum618.translatedRoot
  exponent := Elkies28.K28Z014.datum616.exponent
  root0 := Elkies28.K28Z014.datum616.root
  root1 := Elkies28.K28Z014.datum617.root
  root2 := Elkies28.K28Z014.datum618.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143973)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62033, by decide⟩ ⟨62034, by decide⟩ ⟨62035, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143973) = [(62033, 2), (62034, 2), (62035, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum616 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum617 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum618 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum616 (mem310 Elkies28.K28Z014.datum616 hm0) ⟨62033, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum617 (mem310 Elkies28.K28Z014.datum617 hm1) ⟨62034, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum618 (mem310 Elkies28.K28Z014.datum618 hm2) ⟨62035, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143973

namespace Row143974
local instance : Fact (Nat.Prime 777143) := ⟨Elkies28.K28Z014.datum619.prime⟩
noncomputable def split : SplitData 777143 where
  t0 := Elkies28.K28Z014.datum619.translatedRoot
  t1 := Elkies28.K28Z014.datum620.translatedRoot
  t2 := Elkies28.K28Z014.datum621.translatedRoot
  exponent := Elkies28.K28Z014.datum619.exponent
  root0 := Elkies28.K28Z014.datum619.root
  root1 := Elkies28.K28Z014.datum620.root
  root2 := Elkies28.K28Z014.datum621.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143974)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62036, by decide⟩ ⟨62037, by decide⟩ ⟨62038, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143974) = [(62036, 2), (62037, 2), (62038, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum619 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum620 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum621 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum619 (mem310 Elkies28.K28Z014.datum619 hm0) ⟨62036, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum620 (mem310 Elkies28.K28Z014.datum620 hm1) ⟨62037, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum621 (mem310 Elkies28.K28Z014.datum621 hm2) ⟨62038, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143974

namespace Row143975
local instance : Fact (Nat.Prime 777187) := ⟨Elkies28.K28Z014.datum625.prime⟩
noncomputable def split : SplitData 777187 where
  t0 := Elkies28.K28Z014.datum625.translatedRoot
  t1 := Elkies28.K28Z014.datum626.translatedRoot
  t2 := Elkies28.K28Z014.datum627.translatedRoot
  exponent := Elkies28.K28Z014.datum625.exponent
  root0 := Elkies28.K28Z014.datum625.root
  root1 := Elkies28.K28Z014.datum626.root
  root2 := Elkies28.K28Z014.datum627.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143975)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62042, by decide⟩ ⟨62043, by decide⟩ ⟨62044, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143975) = [(62042, 2), (62043, 2), (62044, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum625 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum626 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum627 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum625 (mem310 Elkies28.K28Z014.datum625 hm0) ⟨62042, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum626 (mem310 Elkies28.K28Z014.datum626 hm1) ⟨62043, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum627 (mem310 Elkies28.K28Z014.datum627 hm2) ⟨62044, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143975

namespace Row143976
local instance : Fact (Nat.Prime 777191) := ⟨Elkies28.K28Z014.datum628.prime⟩
noncomputable def split : SplitData 777191 where
  t0 := Elkies28.K28Z014.datum628.translatedRoot
  t1 := Elkies28.K28Z014.datum629.translatedRoot
  t2 := Elkies28.K28Z014.datum630.translatedRoot
  exponent := Elkies28.K28Z014.datum628.exponent
  root0 := Elkies28.K28Z014.datum628.root
  root1 := Elkies28.K28Z014.datum629.root
  root2 := Elkies28.K28Z014.datum630.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143976)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62045, by decide⟩ ⟨62046, by decide⟩ ⟨62047, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143976) = [(62045, 2), (62046, 2), (62047, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum628 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum629 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum630 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum628 (mem310 Elkies28.K28Z014.datum628 hm0) ⟨62045, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum629 (mem310 Elkies28.K28Z014.datum629 hm1) ⟨62046, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum630 (mem310 Elkies28.K28Z014.datum630 hm2) ⟨62047, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143976

namespace Row143977
local instance : Fact (Nat.Prime 777269) := ⟨Elkies28.K28Z014.datum634.prime⟩
noncomputable def split : SplitData 777269 where
  t0 := Elkies28.K28Z014.datum634.translatedRoot
  t1 := Elkies28.K28Z014.datum635.translatedRoot
  t2 := Elkies28.K28Z014.datum636.translatedRoot
  exponent := Elkies28.K28Z014.datum634.exponent
  root0 := Elkies28.K28Z014.datum634.root
  root1 := Elkies28.K28Z014.datum635.root
  root2 := Elkies28.K28Z014.datum636.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143977)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62051, by decide⟩ ⟨62052, by decide⟩ ⟨62053, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143977) = [(62051, 2), (62052, 2), (62053, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum634 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum635 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum636 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum634 (mem310 Elkies28.K28Z014.datum634 hm0) ⟨62051, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum635 (mem310 Elkies28.K28Z014.datum635 hm1) ⟨62052, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum636 (mem310 Elkies28.K28Z014.datum636 hm2) ⟨62053, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143977

namespace Row143978
local instance : Fact (Nat.Prime 777389) := ⟨Elkies28.K28Z014.datum642.prime⟩
noncomputable def split : SplitData 777389 where
  t0 := Elkies28.K28Z014.datum642.translatedRoot
  t1 := Elkies28.K28Z014.datum643.translatedRoot
  t2 := Elkies28.K28Z014.datum644.translatedRoot
  exponent := Elkies28.K28Z014.datum642.exponent
  root0 := Elkies28.K28Z014.datum642.root
  root1 := Elkies28.K28Z014.datum643.root
  root2 := Elkies28.K28Z014.datum644.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143978)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62059, by decide⟩ ⟨62060, by decide⟩ ⟨62061, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143978) = [(62059, 2), (62060, 2), (62061, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum642 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum643 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum644 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum642 (mem310 Elkies28.K28Z014.datum642 hm0) ⟨62059, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum643 (mem310 Elkies28.K28Z014.datum643 hm1) ⟨62060, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum644 (mem310 Elkies28.K28Z014.datum644 hm2) ⟨62061, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143978

namespace Row143979
local instance : Fact (Nat.Prime 777391) := ⟨Elkies28.K28Z014.datum645.prime⟩
noncomputable def split : SplitData 777391 where
  t0 := Elkies28.K28Z014.datum645.translatedRoot
  t1 := Elkies28.K28Z014.datum646.translatedRoot
  t2 := Elkies28.K28Z014.datum647.translatedRoot
  exponent := Elkies28.K28Z014.datum645.exponent
  root0 := Elkies28.K28Z014.datum645.root
  root1 := Elkies28.K28Z014.datum646.root
  root2 := Elkies28.K28Z014.datum647.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143979)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62062, by decide⟩ ⟨62063, by decide⟩ ⟨62064, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143979) = [(62062, 2), (62063, 2), (62064, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum645 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum646 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum647 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum645 (mem310 Elkies28.K28Z014.datum645 hm0) ⟨62062, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum646 (mem310 Elkies28.K28Z014.datum646 hm1) ⟨62063, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum647 (mem310 Elkies28.K28Z014.datum647 hm2) ⟨62064, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143979

namespace Row143980
local instance : Fact (Nat.Prime 777421) := ⟨Elkies28.K28Z014.datum649.prime⟩
noncomputable def split : SplitData 777421 where
  t0 := Elkies28.K28Z014.datum649.translatedRoot
  t1 := Elkies28.K28Z014.datum650.translatedRoot
  t2 := Elkies28.K28Z014.datum651.translatedRoot
  exponent := Elkies28.K28Z014.datum649.exponent
  root0 := Elkies28.K28Z014.datum649.root
  root1 := Elkies28.K28Z014.datum650.root
  root2 := Elkies28.K28Z014.datum651.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143980)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62066, by decide⟩ ⟨62067, by decide⟩ ⟨62068, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143980) = [(62066, 2), (62067, 2), (62068, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum649 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum650 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum651 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum649 (mem310 Elkies28.K28Z014.datum649 hm0) ⟨62066, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum650 (mem310 Elkies28.K28Z014.datum650 hm1) ⟨62067, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum651 (mem310 Elkies28.K28Z014.datum651 hm2) ⟨62068, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143980

namespace Row143981
local instance : Fact (Nat.Prime 777431) := ⟨Elkies28.K28Z014.datum652.prime⟩
noncomputable def split : SplitData 777431 where
  t0 := Elkies28.K28Z014.datum652.translatedRoot
  t1 := Elkies28.K28Z014.datum653.translatedRoot
  t2 := Elkies28.K28Z014.datum654.translatedRoot
  exponent := Elkies28.K28Z014.datum652.exponent
  root0 := Elkies28.K28Z014.datum652.root
  root1 := Elkies28.K28Z014.datum653.root
  root2 := Elkies28.K28Z014.datum654.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143981)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62069, by decide⟩ ⟨62070, by decide⟩ ⟨62071, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143981) = [(62069, 2), (62070, 2), (62071, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum652 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum653 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum654 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum652 (mem310 Elkies28.K28Z014.datum652 hm0) ⟨62069, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum653 (mem310 Elkies28.K28Z014.datum653 hm1) ⟨62070, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum654 (mem310 Elkies28.K28Z014.datum654 hm2) ⟨62071, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143981

namespace Row143982
local instance : Fact (Nat.Prime 777641) := ⟨Elkies28.K28Z014.datum663.prime⟩
noncomputable def split : SplitData 777641 where
  t0 := Elkies28.K28Z014.datum663.translatedRoot
  t1 := Elkies28.K28Z014.datum664.translatedRoot
  t2 := Elkies28.K28Z014.datum665.translatedRoot
  exponent := Elkies28.K28Z014.datum663.exponent
  root0 := Elkies28.K28Z014.datum663.root
  root1 := Elkies28.K28Z014.datum664.root
  root2 := Elkies28.K28Z014.datum665.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143982)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62080, by decide⟩ ⟨62081, by decide⟩ ⟨62082, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143982) = [(62080, 2), (62081, 2), (62082, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum663 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum664 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum665 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum663 (mem310 Elkies28.K28Z014.datum663 hm0) ⟨62080, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum664 (mem310 Elkies28.K28Z014.datum664 hm1) ⟨62081, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum665 (mem310 Elkies28.K28Z014.datum665 hm2) ⟨62082, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143982

namespace Row143983
local instance : Fact (Nat.Prime 777683) := ⟨Elkies28.K28Z014.datum668.prime⟩
noncomputable def split : SplitData 777683 where
  t0 := Elkies28.K28Z014.datum668.translatedRoot
  t1 := Elkies28.K28Z014.datum669.translatedRoot
  t2 := Elkies28.K28Z014.datum670.translatedRoot
  exponent := Elkies28.K28Z014.datum668.exponent
  root0 := Elkies28.K28Z014.datum668.root
  root1 := Elkies28.K28Z014.datum669.root
  root2 := Elkies28.K28Z014.datum670.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143983)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62085, by decide⟩ ⟨62086, by decide⟩ ⟨62087, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143983) = [(62085, 2), (62086, 2), (62087, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum668 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum669 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum670 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum668 (mem310 Elkies28.K28Z014.datum668 hm0) ⟨62085, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum669 (mem310 Elkies28.K28Z014.datum669 hm1) ⟨62086, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum670 (mem310 Elkies28.K28Z014.datum670 hm2) ⟨62087, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143983

namespace Row143984
local instance : Fact (Nat.Prime 777737) := ⟨Elkies28.K28Z014.datum671.prime⟩
noncomputable def split : SplitData 777737 where
  t0 := Elkies28.K28Z014.datum671.translatedRoot
  t1 := Elkies28.K28Z014.datum672.translatedRoot
  t2 := Elkies28.K28Z014.datum673.translatedRoot
  exponent := Elkies28.K28Z014.datum671.exponent
  root0 := Elkies28.K28Z014.datum671.root
  root1 := Elkies28.K28Z014.datum672.root
  root2 := Elkies28.K28Z014.datum673.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143984)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62088, by decide⟩ ⟨62089, by decide⟩ ⟨62090, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143984) = [(62088, 2), (62089, 2), (62090, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum671 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum672 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum673 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum671 (mem310 Elkies28.K28Z014.datum671 hm0) ⟨62088, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum672 (mem310 Elkies28.K28Z014.datum672 hm1) ⟨62089, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum673 (mem310 Elkies28.K28Z014.datum673 hm2) ⟨62090, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143984

namespace Row143985
local instance : Fact (Nat.Prime 777743) := ⟨Elkies28.K28Z014.datum674.prime⟩
noncomputable def split : SplitData 777743 where
  t0 := Elkies28.K28Z014.datum674.translatedRoot
  t1 := Elkies28.K28Z014.datum675.translatedRoot
  t2 := Elkies28.K28Z014.datum676.translatedRoot
  exponent := Elkies28.K28Z014.datum674.exponent
  root0 := Elkies28.K28Z014.datum674.root
  root1 := Elkies28.K28Z014.datum675.root
  root2 := Elkies28.K28Z014.datum676.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143985)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62091, by decide⟩ ⟨62092, by decide⟩ ⟨62093, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143985) = [(62091, 2), (62092, 2), (62093, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum674 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum675 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum676 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum674 (mem310 Elkies28.K28Z014.datum674 hm0) ⟨62091, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum675 (mem310 Elkies28.K28Z014.datum675 hm1) ⟨62092, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum676 (mem310 Elkies28.K28Z014.datum676 hm2) ⟨62093, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143985

namespace Row143986
local instance : Fact (Nat.Prime 777817) := ⟨Elkies28.K28Z014.datum680.prime⟩
noncomputable def split : SplitData 777817 where
  t0 := Elkies28.K28Z014.datum680.translatedRoot
  t1 := Elkies28.K28Z014.datum681.translatedRoot
  t2 := Elkies28.K28Z014.datum682.translatedRoot
  exponent := Elkies28.K28Z014.datum680.exponent
  root0 := Elkies28.K28Z014.datum680.root
  root1 := Elkies28.K28Z014.datum681.root
  root2 := Elkies28.K28Z014.datum682.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143986)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62097, by decide⟩ ⟨62098, by decide⟩ ⟨62099, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143986) = [(62097, 2), (62098, 2), (62099, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum680 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum681 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum682 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum680 (mem310 Elkies28.K28Z014.datum680 hm0) ⟨62097, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum681 (mem310 Elkies28.K28Z014.datum681 hm1) ⟨62098, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum682 (mem310 Elkies28.K28Z014.datum682 hm2) ⟨62099, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143986

namespace Row143987
local instance : Fact (Nat.Prime 777857) := ⟨Elkies28.K28Z014.datum684.prime⟩
noncomputable def split : SplitData 777857 where
  t0 := Elkies28.K28Z014.datum684.translatedRoot
  t1 := Elkies28.K28Z014.datum685.translatedRoot
  t2 := Elkies28.K28Z014.datum686.translatedRoot
  exponent := Elkies28.K28Z014.datum684.exponent
  root0 := Elkies28.K28Z014.datum684.root
  root1 := Elkies28.K28Z014.datum685.root
  root2 := Elkies28.K28Z014.datum686.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143987)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62101, by decide⟩ ⟨62102, by decide⟩ ⟨62103, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143987) = [(62101, 2), (62102, 2), (62103, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum684 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum685 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum686 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum684 (mem310 Elkies28.K28Z014.datum684 hm0) ⟨62101, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum685 (mem310 Elkies28.K28Z014.datum685 hm1) ⟨62102, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum686 (mem310 Elkies28.K28Z014.datum686 hm2) ⟨62103, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143987

namespace Row143988
local instance : Fact (Nat.Prime 777911) := ⟨Elkies28.K28Z014.datum689.prime⟩
noncomputable def split : SplitData 777911 where
  t0 := Elkies28.K28Z014.datum689.translatedRoot
  t1 := Elkies28.K28Z014.datum690.translatedRoot
  t2 := Elkies28.K28Z014.datum691.translatedRoot
  exponent := Elkies28.K28Z014.datum689.exponent
  root0 := Elkies28.K28Z014.datum689.root
  root1 := Elkies28.K28Z014.datum690.root
  root2 := Elkies28.K28Z014.datum691.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143988)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62106, by decide⟩ ⟨62107, by decide⟩ ⟨62108, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143988) = [(62106, 2), (62107, 2), (62108, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum689 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum690 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum691 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum689 (mem310 Elkies28.K28Z014.datum689 hm0) ⟨62106, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum690 (mem310 Elkies28.K28Z014.datum690 hm1) ⟨62107, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum691 (mem310 Elkies28.K28Z014.datum691 hm2) ⟨62108, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143988

namespace Row143989
local instance : Fact (Nat.Prime 777979) := ⟨Elkies28.K28Z014.datum693.prime⟩
noncomputable def split : SplitData 777979 where
  t0 := Elkies28.K28Z014.datum693.translatedRoot
  t1 := Elkies28.K28Z014.datum694.translatedRoot
  t2 := Elkies28.K28Z014.datum695.translatedRoot
  exponent := Elkies28.K28Z014.datum693.exponent
  root0 := Elkies28.K28Z014.datum693.root
  root1 := Elkies28.K28Z014.datum694.root
  root2 := Elkies28.K28Z014.datum695.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143989)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62110, by decide⟩ ⟨62111, by decide⟩ ⟨62112, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143989) = [(62110, 2), (62111, 2), (62112, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum693 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum694 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum695 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum693 (mem310 Elkies28.K28Z014.datum693 hm0) ⟨62110, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum694 (mem310 Elkies28.K28Z014.datum694 hm1) ⟨62111, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum695 (mem310 Elkies28.K28Z014.datum695 hm2) ⟨62112, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143989

namespace Row143990
local instance : Fact (Nat.Prime 777989) := ⟨Elkies28.K28Z014.datum696.prime⟩
noncomputable def split : SplitData 777989 where
  t0 := Elkies28.K28Z014.datum696.translatedRoot
  t1 := Elkies28.K28Z014.datum697.translatedRoot
  t2 := Elkies28.K28Z014.datum698.translatedRoot
  exponent := Elkies28.K28Z014.datum696.exponent
  root0 := Elkies28.K28Z014.datum696.root
  root1 := Elkies28.K28Z014.datum697.root
  root2 := Elkies28.K28Z014.datum698.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143990)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62113, by decide⟩ ⟨62114, by decide⟩ ⟨62115, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143990) = [(62113, 2), (62114, 2), (62115, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum696 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum697 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum698 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum696 (mem310 Elkies28.K28Z014.datum696 hm0) ⟨62113, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum697 (mem310 Elkies28.K28Z014.datum697 hm1) ⟨62114, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum698 (mem310 Elkies28.K28Z014.datum698 hm2) ⟨62115, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143990

namespace Row143991
local instance : Fact (Nat.Prime 778049) := ⟨Elkies28.K28Z014.datum701.prime⟩
noncomputable def split : SplitData 778049 where
  t0 := Elkies28.K28Z014.datum701.translatedRoot
  t1 := Elkies28.K28Z014.datum702.translatedRoot
  t2 := Elkies28.K28Z014.datum703.translatedRoot
  exponent := Elkies28.K28Z014.datum701.exponent
  root0 := Elkies28.K28Z014.datum701.root
  root1 := Elkies28.K28Z014.datum702.root
  root2 := Elkies28.K28Z014.datum703.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143991)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62118, by decide⟩ ⟨62119, by decide⟩ ⟨62120, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143991) = [(62118, 2), (62119, 2), (62120, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum701 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum702 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum703 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum701 (mem310 Elkies28.K28Z014.datum701 hm0) ⟨62118, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum702 (mem310 Elkies28.K28Z014.datum702 hm1) ⟨62119, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum703 (mem310 Elkies28.K28Z014.datum703 hm2) ⟨62120, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143991

namespace Row143992
local instance : Fact (Nat.Prime 778201) := ⟨Elkies28.K28Z014.datum712.prime⟩
noncomputable def split : SplitData 778201 where
  t0 := Elkies28.K28Z014.datum712.translatedRoot
  t1 := Elkies28.K28Z014.datum713.translatedRoot
  t2 := Elkies28.K28Z014.datum714.translatedRoot
  exponent := Elkies28.K28Z014.datum712.exponent
  root0 := Elkies28.K28Z014.datum712.root
  root1 := Elkies28.K28Z014.datum713.root
  root2 := Elkies28.K28Z014.datum714.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143992)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62129, by decide⟩ ⟨62130, by decide⟩ ⟨62131, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143992) = [(62129, 2), (62130, 2), (62131, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum712 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum713 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum714 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum712 (mem310 Elkies28.K28Z014.datum712 hm0) ⟨62129, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum713 (mem310 Elkies28.K28Z014.datum713 hm1) ⟨62130, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum714 (mem310 Elkies28.K28Z014.datum714 hm2) ⟨62131, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143992

namespace Row143993
local instance : Fact (Nat.Prime 778417) := ⟨Elkies28.K28Z014.datum724.prime⟩
noncomputable def split : SplitData 778417 where
  t0 := Elkies28.K28Z014.datum724.translatedRoot
  t1 := Elkies28.K28Z014.datum725.translatedRoot
  t2 := Elkies28.K28Z014.datum726.translatedRoot
  exponent := Elkies28.K28Z014.datum724.exponent
  root0 := Elkies28.K28Z014.datum724.root
  root1 := Elkies28.K28Z014.datum725.root
  root2 := Elkies28.K28Z014.datum726.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143993)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62141, by decide⟩ ⟨62142, by decide⟩ ⟨62143, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143993) = [(62141, 2), (62142, 2), (62143, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum724 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum725 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum726 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum724 (mem310 Elkies28.K28Z014.datum724 hm0) ⟨62141, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum725 (mem310 Elkies28.K28Z014.datum725 hm1) ⟨62142, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum726 (mem310 Elkies28.K28Z014.datum726 hm2) ⟨62143, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143993

namespace Row143994
local instance : Fact (Nat.Prime 778469) := ⟨Elkies28.K28Z014.datum728.prime⟩
noncomputable def split : SplitData 778469 where
  t0 := Elkies28.K28Z014.datum728.translatedRoot
  t1 := Elkies28.K28Z014.datum729.translatedRoot
  t2 := Elkies28.K28Z014.datum730.translatedRoot
  exponent := Elkies28.K28Z014.datum728.exponent
  root0 := Elkies28.K28Z014.datum728.root
  root1 := Elkies28.K28Z014.datum729.root
  root2 := Elkies28.K28Z014.datum730.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143994)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62145, by decide⟩ ⟨62146, by decide⟩ ⟨62147, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143994) = [(62145, 2), (62146, 2), (62147, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum728 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum729 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum730 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum728 (mem310 Elkies28.K28Z014.datum728 hm0) ⟨62145, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum729 (mem310 Elkies28.K28Z014.datum729 hm1) ⟨62146, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum730 (mem310 Elkies28.K28Z014.datum730 hm2) ⟨62147, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143994

namespace Row143995
local instance : Fact (Nat.Prime 778511) := ⟨Elkies28.K28Z014.datum732.prime⟩
noncomputable def split : SplitData 778511 where
  t0 := Elkies28.K28Z014.datum732.translatedRoot
  t1 := Elkies28.K28Z014.datum733.translatedRoot
  t2 := Elkies28.K28Z014.datum734.translatedRoot
  exponent := Elkies28.K28Z014.datum732.exponent
  root0 := Elkies28.K28Z014.datum732.root
  root1 := Elkies28.K28Z014.datum733.root
  root2 := Elkies28.K28Z014.datum734.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143995)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62149, by decide⟩ ⟨62150, by decide⟩ ⟨62151, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143995) = [(62149, 2), (62150, 2), (62151, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum732 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum733 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum734 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum732 (mem310 Elkies28.K28Z014.datum732 hm0) ⟨62149, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum733 (mem310 Elkies28.K28Z014.datum733 hm1) ⟨62150, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum734 (mem310 Elkies28.K28Z014.datum734 hm2) ⟨62151, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143995

namespace Row143996
local instance : Fact (Nat.Prime 778513) := ⟨Elkies28.K28Z014.datum735.prime⟩
noncomputable def split : SplitData 778513 where
  t0 := Elkies28.K28Z014.datum735.translatedRoot
  t1 := Elkies28.K28Z014.datum736.translatedRoot
  t2 := Elkies28.K28Z014.datum737.translatedRoot
  exponent := Elkies28.K28Z014.datum735.exponent
  root0 := Elkies28.K28Z014.datum735.root
  root1 := Elkies28.K28Z014.datum736.root
  root2 := Elkies28.K28Z014.datum737.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143996)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62152, by decide⟩ ⟨62153, by decide⟩ ⟨62154, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143996) = [(62152, 2), (62153, 2), (62154, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum735 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum736 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum737 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum735 (mem310 Elkies28.K28Z014.datum735 hm0) ⟨62152, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum736 (mem310 Elkies28.K28Z014.datum736 hm1) ⟨62153, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum737 (mem310 Elkies28.K28Z014.datum737 hm2) ⟨62154, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143996

namespace Row143997
local instance : Fact (Nat.Prime 778579) := ⟨Elkies28.K28Z014.datum742.prime⟩
noncomputable def split : SplitData 778579 where
  t0 := Elkies28.K28Z014.datum742.translatedRoot
  t1 := Elkies28.K28Z014.datum743.translatedRoot
  t2 := Elkies28.K28Z014.datum744.translatedRoot
  exponent := Elkies28.K28Z014.datum742.exponent
  root0 := Elkies28.K28Z014.datum742.root
  root1 := Elkies28.K28Z014.datum743.root
  root2 := Elkies28.K28Z014.datum744.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143997)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62159, by decide⟩ ⟨62160, by decide⟩ ⟨62161, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143997) = [(62159, 2), (62160, 2), (62161, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum742 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum743 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum744 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum742 (mem310 Elkies28.K28Z014.datum742 hm0) ⟨62159, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum743 (mem310 Elkies28.K28Z014.datum743 hm1) ⟨62160, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum744 (mem310 Elkies28.K28Z014.datum744 hm2) ⟨62161, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143997

namespace Row143998
local instance : Fact (Nat.Prime 778717) := ⟨Elkies28.K28Z014.datum751.prime⟩
noncomputable def split : SplitData 778717 where
  t0 := Elkies28.K28Z014.datum751.translatedRoot
  t1 := Elkies28.K28Z014.datum752.translatedRoot
  t2 := Elkies28.K28Z014.datum753.translatedRoot
  exponent := Elkies28.K28Z014.datum751.exponent
  root0 := Elkies28.K28Z014.datum751.root
  root1 := Elkies28.K28Z014.datum752.root
  root2 := Elkies28.K28Z014.datum753.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143998)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62168, by decide⟩ ⟨62169, by decide⟩ ⟨62170, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143998) = [(62168, 2), (62169, 2), (62170, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum751 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum752 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum753 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum751 (mem310 Elkies28.K28Z014.datum751 hm0) ⟨62168, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum752 (mem310 Elkies28.K28Z014.datum752 hm1) ⟨62169, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum753 (mem310 Elkies28.K28Z014.datum753 hm2) ⟨62170, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143998

namespace Row143999
local instance : Fact (Nat.Prime 778763) := ⟨Elkies28.K28Z014.datum755.prime⟩
noncomputable def split : SplitData 778763 where
  t0 := Elkies28.K28Z014.datum755.translatedRoot
  t1 := Elkies28.K28Z014.datum756.translatedRoot
  t2 := Elkies28.K28Z014.datum757.translatedRoot
  exponent := Elkies28.K28Z014.datum755.exponent
  root0 := Elkies28.K28Z014.datum755.root
  root1 := Elkies28.K28Z014.datum756.root
  root2 := Elkies28.K28Z014.datum757.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143999)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62172, by decide⟩ ⟨62173, by decide⟩ ⟨62174, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143999) = [(62172, 2), (62173, 2), (62174, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum755 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum756 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum757 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum755 (mem310 Elkies28.K28Z014.datum755 hm0) ⟨62172, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum756 (mem310 Elkies28.K28Z014.datum756 hm1) ⟨62173, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum757 (mem310 Elkies28.K28Z014.datum757 hm2) ⟨62174, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143999

namespace Row144000
local instance : Fact (Nat.Prime 778793) := ⟨Elkies28.K28Z014.datum760.prime⟩
noncomputable def split : SplitData 778793 where
  t0 := Elkies28.K28Z014.datum760.translatedRoot
  t1 := Elkies28.K28Z014.datum761.translatedRoot
  t2 := Elkies28.K28Z014.datum762.translatedRoot
  exponent := Elkies28.K28Z014.datum760.exponent
  root0 := Elkies28.K28Z014.datum760.root
  root1 := Elkies28.K28Z014.datum761.root
  root2 := Elkies28.K28Z014.datum762.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144000)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62177, by decide⟩ ⟨62178, by decide⟩ ⟨62179, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144000) = [(62177, 2), (62178, 2), (62179, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum760 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum761 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum762 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum760 (mem310 Elkies28.K28Z014.datum760 hm0) ⟨62177, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum761 (mem310 Elkies28.K28Z014.datum761 hm1) ⟨62178, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum762 (mem310 Elkies28.K28Z014.datum762 hm2) ⟨62179, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144000

namespace Row144001
local instance : Fact (Nat.Prime 778847) := ⟨Elkies28.K28Z014.datum763.prime⟩
noncomputable def split : SplitData 778847 where
  t0 := Elkies28.K28Z014.datum763.translatedRoot
  t1 := Elkies28.K28Z014.datum764.translatedRoot
  t2 := Elkies28.K28Z014.datum765.translatedRoot
  exponent := Elkies28.K28Z014.datum763.exponent
  root0 := Elkies28.K28Z014.datum763.root
  root1 := Elkies28.K28Z014.datum764.root
  root2 := Elkies28.K28Z014.datum765.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144001)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62180, by decide⟩ ⟨62181, by decide⟩ ⟨62182, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144001) = [(62180, 2), (62181, 2), (62182, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum763 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum764 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum765 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum763 (mem310 Elkies28.K28Z014.datum763 hm0) ⟨62180, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum764 (mem310 Elkies28.K28Z014.datum764 hm1) ⟨62181, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum765 (mem310 Elkies28.K28Z014.datum765 hm2) ⟨62182, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144001

namespace Row144002
local instance : Fact (Nat.Prime 778963) := ⟨Elkies28.K28Z014.datum770.prime⟩
noncomputable def split : SplitData 778963 where
  t0 := Elkies28.K28Z014.datum770.translatedRoot
  t1 := Elkies28.K28Z014.datum771.translatedRoot
  t2 := Elkies28.K28Z014.datum772.translatedRoot
  exponent := Elkies28.K28Z014.datum770.exponent
  root0 := Elkies28.K28Z014.datum770.root
  root1 := Elkies28.K28Z014.datum771.root
  root2 := Elkies28.K28Z014.datum772.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144002)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62187, by decide⟩ ⟨62188, by decide⟩ ⟨62189, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144002) = [(62187, 2), (62188, 2), (62189, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum770 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum771 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum772 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum770 (mem310 Elkies28.K28Z014.datum770 hm0) ⟨62187, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum771 (mem310 Elkies28.K28Z014.datum771 hm1) ⟨62188, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum772 (mem310 Elkies28.K28Z014.datum772 hm2) ⟨62189, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144002

namespace Row144003
local instance : Fact (Nat.Prime 779101) := ⟨Elkies28.K28Z014.datum779.prime⟩
noncomputable def split : SplitData 779101 where
  t0 := Elkies28.K28Z014.datum779.translatedRoot
  t1 := Elkies28.K28Z014.datum780.translatedRoot
  t2 := Elkies28.K28Z014.datum781.translatedRoot
  exponent := Elkies28.K28Z014.datum779.exponent
  root0 := Elkies28.K28Z014.datum779.root
  root1 := Elkies28.K28Z014.datum780.root
  root2 := Elkies28.K28Z014.datum781.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144003)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62196, by decide⟩ ⟨62197, by decide⟩ ⟨62198, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144003) = [(62196, 2), (62197, 2), (62198, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum779 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum780 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum781 ∈ Elkies28.K28C310.rawData := by simp [Elkies28.K28C310.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum779 (mem310 Elkies28.K28Z014.datum779 hm0) ⟨62196, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum780 (mem310 Elkies28.K28Z014.datum780 hm1) ⟨62197, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum781 (mem310 Elkies28.K28Z014.datum781 hm2) ⟨62198, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144003

namespace Row144004
local instance : Fact (Nat.Prime 779329) := ⟨Elkies28.K28Z014.datum787.prime⟩
noncomputable def split : SplitData 779329 where
  t0 := Elkies28.K28Z014.datum787.translatedRoot
  t1 := Elkies28.K28Z014.datum788.translatedRoot
  t2 := Elkies28.K28Z014.datum789.translatedRoot
  exponent := Elkies28.K28Z014.datum787.exponent
  root0 := Elkies28.K28Z014.datum787.root
  root1 := Elkies28.K28Z014.datum788.root
  root2 := Elkies28.K28Z014.datum789.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144004)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62204, by decide⟩ ⟨62205, by decide⟩ ⟨62206, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144004) = [(62204, 2), (62205, 2), (62206, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum787 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum788 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum789 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum787 (mem311 Elkies28.K28Z014.datum787 hm0) ⟨62204, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum788 (mem311 Elkies28.K28Z014.datum788 hm1) ⟨62205, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum789 (mem311 Elkies28.K28Z014.datum789 hm2) ⟨62206, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144004

namespace Row144005
local instance : Fact (Nat.Prime 779351) := ⟨Elkies28.K28Z014.datum792.prime⟩
noncomputable def split : SplitData 779351 where
  t0 := Elkies28.K28Z014.datum792.translatedRoot
  t1 := Elkies28.K28Z014.datum793.translatedRoot
  t2 := Elkies28.K28Z014.datum794.translatedRoot
  exponent := Elkies28.K28Z014.datum792.exponent
  root0 := Elkies28.K28Z014.datum792.root
  root1 := Elkies28.K28Z014.datum793.root
  root2 := Elkies28.K28Z014.datum794.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144005)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62209, by decide⟩ ⟨62210, by decide⟩ ⟨62211, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144005) = [(62209, 2), (62210, 2), (62211, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum792 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum793 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum794 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum792 (mem311 Elkies28.K28Z014.datum792 hm0) ⟨62209, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum793 (mem311 Elkies28.K28Z014.datum793 hm1) ⟨62210, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum794 (mem311 Elkies28.K28Z014.datum794 hm2) ⟨62211, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144005

namespace Row144006
local instance : Fact (Nat.Prime 779561) := ⟨Elkies28.K28Z014.datum800.prime⟩
noncomputable def split : SplitData 779561 where
  t0 := Elkies28.K28Z014.datum800.translatedRoot
  t1 := Elkies28.K28Z014.datum801.translatedRoot
  t2 := Elkies28.K28Z014.datum802.translatedRoot
  exponent := Elkies28.K28Z014.datum800.exponent
  root0 := Elkies28.K28Z014.datum800.root
  root1 := Elkies28.K28Z014.datum801.root
  root2 := Elkies28.K28Z014.datum802.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144006)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62217, by decide⟩ ⟨62218, by decide⟩ ⟨62219, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144006) = [(62217, 2), (62218, 2), (62219, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum800 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum801 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum802 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum800 (mem311 Elkies28.K28Z014.datum800 hm0) ⟨62217, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum801 (mem311 Elkies28.K28Z014.datum801 hm1) ⟨62218, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum802 (mem311 Elkies28.K28Z014.datum802 hm2) ⟨62219, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144006

namespace Row144007
local instance : Fact (Nat.Prime 779579) := ⟨Elkies28.K28Z014.datum805.prime⟩
noncomputable def split : SplitData 779579 where
  t0 := Elkies28.K28Z014.datum805.translatedRoot
  t1 := Elkies28.K28Z014.datum806.translatedRoot
  t2 := Elkies28.K28Z014.datum807.translatedRoot
  exponent := Elkies28.K28Z014.datum805.exponent
  root0 := Elkies28.K28Z014.datum805.root
  root1 := Elkies28.K28Z014.datum806.root
  root2 := Elkies28.K28Z014.datum807.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144007)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62222, by decide⟩ ⟨62223, by decide⟩ ⟨62224, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144007) = [(62222, 2), (62223, 2), (62224, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum805 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum806 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum807 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum805 (mem311 Elkies28.K28Z014.datum805 hm0) ⟨62222, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum806 (mem311 Elkies28.K28Z014.datum806 hm1) ⟨62223, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum807 (mem311 Elkies28.K28Z014.datum807 hm2) ⟨62224, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144007

namespace Row144008
local instance : Fact (Nat.Prime 779591) := ⟨Elkies28.K28Z014.datum808.prime⟩
noncomputable def split : SplitData 779591 where
  t0 := Elkies28.K28Z014.datum808.translatedRoot
  t1 := Elkies28.K28Z014.datum809.translatedRoot
  t2 := Elkies28.K28Z014.datum810.translatedRoot
  exponent := Elkies28.K28Z014.datum808.exponent
  root0 := Elkies28.K28Z014.datum808.root
  root1 := Elkies28.K28Z014.datum809.root
  root2 := Elkies28.K28Z014.datum810.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144008)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62225, by decide⟩ ⟨62226, by decide⟩ ⟨62227, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144008) = [(62225, 2), (62226, 2), (62227, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum808 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum809 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum810 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum808 (mem311 Elkies28.K28Z014.datum808 hm0) ⟨62225, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum809 (mem311 Elkies28.K28Z014.datum809 hm1) ⟨62226, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum810 (mem311 Elkies28.K28Z014.datum810 hm2) ⟨62227, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144008

namespace Row144009
local instance : Fact (Nat.Prime 779599) := ⟨Elkies28.K28Z014.datum811.prime⟩
noncomputable def split : SplitData 779599 where
  t0 := Elkies28.K28Z014.datum811.translatedRoot
  t1 := Elkies28.K28Z014.datum812.translatedRoot
  t2 := Elkies28.K28Z014.datum813.translatedRoot
  exponent := Elkies28.K28Z014.datum811.exponent
  root0 := Elkies28.K28Z014.datum811.root
  root1 := Elkies28.K28Z014.datum812.root
  root2 := Elkies28.K28Z014.datum813.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144009)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62228, by decide⟩ ⟨62229, by decide⟩ ⟨62230, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144009) = [(62228, 2), (62229, 2), (62230, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum811 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum812 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum813 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum811 (mem311 Elkies28.K28Z014.datum811 hm0) ⟨62228, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum812 (mem311 Elkies28.K28Z014.datum812 hm1) ⟨62229, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum813 (mem311 Elkies28.K28Z014.datum813 hm2) ⟨62230, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144009

namespace Row144010
local instance : Fact (Nat.Prime 779621) := ⟨Elkies28.K28Z014.datum815.prime⟩
noncomputable def split : SplitData 779621 where
  t0 := Elkies28.K28Z014.datum815.translatedRoot
  t1 := Elkies28.K28Z014.datum816.translatedRoot
  t2 := Elkies28.K28Z014.datum817.translatedRoot
  exponent := Elkies28.K28Z014.datum815.exponent
  root0 := Elkies28.K28Z014.datum815.root
  root1 := Elkies28.K28Z014.datum816.root
  root2 := Elkies28.K28Z014.datum817.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144010)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62232, by decide⟩ ⟨62233, by decide⟩ ⟨62234, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144010) = [(62232, 2), (62233, 2), (62234, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum815 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum816 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum817 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum815 (mem311 Elkies28.K28Z014.datum815 hm0) ⟨62232, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum816 (mem311 Elkies28.K28Z014.datum816 hm1) ⟨62233, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum817 (mem311 Elkies28.K28Z014.datum817 hm2) ⟨62234, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144010

namespace Row144011
local instance : Fact (Nat.Prime 779659) := ⟨Elkies28.K28Z014.datum819.prime⟩
noncomputable def split : SplitData 779659 where
  t0 := Elkies28.K28Z014.datum819.translatedRoot
  t1 := Elkies28.K28Z014.datum820.translatedRoot
  t2 := Elkies28.K28Z014.datum821.translatedRoot
  exponent := Elkies28.K28Z014.datum819.exponent
  root0 := Elkies28.K28Z014.datum819.root
  root1 := Elkies28.K28Z014.datum820.root
  root2 := Elkies28.K28Z014.datum821.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144011)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62236, by decide⟩ ⟨62237, by decide⟩ ⟨62238, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144011) = [(62236, 2), (62237, 2), (62238, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum819 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum820 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum821 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum819 (mem311 Elkies28.K28Z014.datum819 hm0) ⟨62236, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum820 (mem311 Elkies28.K28Z014.datum820 hm1) ⟨62237, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum821 (mem311 Elkies28.K28Z014.datum821 hm2) ⟨62238, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144011

namespace Row144012
local instance : Fact (Nat.Prime 779761) := ⟨Elkies28.K28Z014.datum826.prime⟩
noncomputable def split : SplitData 779761 where
  t0 := Elkies28.K28Z014.datum826.translatedRoot
  t1 := Elkies28.K28Z014.datum827.translatedRoot
  t2 := Elkies28.K28Z014.datum828.translatedRoot
  exponent := Elkies28.K28Z014.datum826.exponent
  root0 := Elkies28.K28Z014.datum826.root
  root1 := Elkies28.K28Z014.datum827.root
  root2 := Elkies28.K28Z014.datum828.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144012)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62243, by decide⟩ ⟨62244, by decide⟩ ⟨62245, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144012) = [(62243, 2), (62244, 2), (62245, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum826 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum827 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum828 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum826 (mem311 Elkies28.K28Z014.datum826 hm0) ⟨62243, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum827 (mem311 Elkies28.K28Z014.datum827 hm1) ⟨62244, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum828 (mem311 Elkies28.K28Z014.datum828 hm2) ⟨62245, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144012

namespace Row144013
local instance : Fact (Nat.Prime 779791) := ⟨Elkies28.K28Z014.datum830.prime⟩
noncomputable def split : SplitData 779791 where
  t0 := Elkies28.K28Z014.datum830.translatedRoot
  t1 := Elkies28.K28Z014.datum831.translatedRoot
  t2 := Elkies28.K28Z014.datum832.translatedRoot
  exponent := Elkies28.K28Z014.datum830.exponent
  root0 := Elkies28.K28Z014.datum830.root
  root1 := Elkies28.K28Z014.datum831.root
  root2 := Elkies28.K28Z014.datum832.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144013)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62247, by decide⟩ ⟨62248, by decide⟩ ⟨62249, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144013) = [(62247, 2), (62248, 2), (62249, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum830 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum831 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum832 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum830 (mem311 Elkies28.K28Z014.datum830 hm0) ⟨62247, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum831 (mem311 Elkies28.K28Z014.datum831 hm1) ⟨62248, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum832 (mem311 Elkies28.K28Z014.datum832 hm2) ⟨62249, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144013

namespace Row144014
local instance : Fact (Nat.Prime 779827) := ⟨Elkies28.K28Z014.datum834.prime⟩
noncomputable def split : SplitData 779827 where
  t0 := Elkies28.K28Z014.datum834.translatedRoot
  t1 := Elkies28.K28Z014.datum835.translatedRoot
  t2 := Elkies28.K28Z014.datum836.translatedRoot
  exponent := Elkies28.K28Z014.datum834.exponent
  root0 := Elkies28.K28Z014.datum834.root
  root1 := Elkies28.K28Z014.datum835.root
  root2 := Elkies28.K28Z014.datum836.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144014)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62251, by decide⟩ ⟨62252, by decide⟩ ⟨62253, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144014) = [(62251, 2), (62252, 2), (62253, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum834 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum835 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum836 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum834 (mem311 Elkies28.K28Z014.datum834 hm0) ⟨62251, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum835 (mem311 Elkies28.K28Z014.datum835 hm1) ⟨62252, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum836 (mem311 Elkies28.K28Z014.datum836 hm2) ⟨62253, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144014

namespace Row144015
local instance : Fact (Nat.Prime 779887) := ⟨Elkies28.K28Z014.datum840.prime⟩
noncomputable def split : SplitData 779887 where
  t0 := Elkies28.K28Z014.datum840.translatedRoot
  t1 := Elkies28.K28Z014.datum841.translatedRoot
  t2 := Elkies28.K28Z014.datum842.translatedRoot
  exponent := Elkies28.K28Z014.datum840.exponent
  root0 := Elkies28.K28Z014.datum840.root
  root1 := Elkies28.K28Z014.datum841.root
  root2 := Elkies28.K28Z014.datum842.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144015)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62257, by decide⟩ ⟨62258, by decide⟩ ⟨62259, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144015) = [(62257, 2), (62258, 2), (62259, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum840 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum841 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum842 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum840 (mem311 Elkies28.K28Z014.datum840 hm0) ⟨62257, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum841 (mem311 Elkies28.K28Z014.datum841 hm1) ⟨62258, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum842 (mem311 Elkies28.K28Z014.datum842 hm2) ⟨62259, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144015

namespace Row144016
local instance : Fact (Nat.Prime 780163) := ⟨Elkies28.K28Z014.datum856.prime⟩
noncomputable def split : SplitData 780163 where
  t0 := Elkies28.K28Z014.datum856.translatedRoot
  t1 := Elkies28.K28Z014.datum857.translatedRoot
  t2 := Elkies28.K28Z014.datum858.translatedRoot
  exponent := Elkies28.K28Z014.datum856.exponent
  root0 := Elkies28.K28Z014.datum856.root
  root1 := Elkies28.K28Z014.datum857.root
  root2 := Elkies28.K28Z014.datum858.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144016)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62273, by decide⟩ ⟨62274, by decide⟩ ⟨62275, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144016) = [(62273, 2), (62274, 2), (62275, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum856 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum857 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum858 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum856 (mem311 Elkies28.K28Z014.datum856 hm0) ⟨62273, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum857 (mem311 Elkies28.K28Z014.datum857 hm1) ⟨62274, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum858 (mem311 Elkies28.K28Z014.datum858 hm2) ⟨62275, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144016

namespace Row144017
local instance : Fact (Nat.Prime 780173) := ⟨Elkies28.K28Z014.datum859.prime⟩
noncomputable def split : SplitData 780173 where
  t0 := Elkies28.K28Z014.datum859.translatedRoot
  t1 := Elkies28.K28Z014.datum860.translatedRoot
  t2 := Elkies28.K28Z014.datum861.translatedRoot
  exponent := Elkies28.K28Z014.datum859.exponent
  root0 := Elkies28.K28Z014.datum859.root
  root1 := Elkies28.K28Z014.datum860.root
  root2 := Elkies28.K28Z014.datum861.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144017)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62276, by decide⟩ ⟨62277, by decide⟩ ⟨62278, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144017) = [(62276, 2), (62277, 2), (62278, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum859 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum860 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum861 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum859 (mem311 Elkies28.K28Z014.datum859 hm0) ⟨62276, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum860 (mem311 Elkies28.K28Z014.datum860 hm1) ⟨62277, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum861 (mem311 Elkies28.K28Z014.datum861 hm2) ⟨62278, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144017

namespace Row144018
local instance : Fact (Nat.Prime 780343) := ⟨Elkies28.K28Z014.datum869.prime⟩
noncomputable def split : SplitData 780343 where
  t0 := Elkies28.K28Z014.datum869.translatedRoot
  t1 := Elkies28.K28Z014.datum870.translatedRoot
  t2 := Elkies28.K28Z014.datum871.translatedRoot
  exponent := Elkies28.K28Z014.datum869.exponent
  root0 := Elkies28.K28Z014.datum869.root
  root1 := Elkies28.K28Z014.datum870.root
  root2 := Elkies28.K28Z014.datum871.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144018)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62286, by decide⟩ ⟨62287, by decide⟩ ⟨62288, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144018) = [(62286, 2), (62287, 2), (62288, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum869 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum870 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum871 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum869 (mem311 Elkies28.K28Z014.datum869 hm0) ⟨62286, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum870 (mem311 Elkies28.K28Z014.datum870 hm1) ⟨62287, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum871 (mem311 Elkies28.K28Z014.datum871 hm2) ⟨62288, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144018

namespace Row144019
local instance : Fact (Nat.Prime 780389) := ⟨Elkies28.K28Z014.datum876.prime⟩
noncomputable def split : SplitData 780389 where
  t0 := Elkies28.K28Z014.datum876.translatedRoot
  t1 := Elkies28.K28Z014.datum877.translatedRoot
  t2 := Elkies28.K28Z014.datum878.translatedRoot
  exponent := Elkies28.K28Z014.datum876.exponent
  root0 := Elkies28.K28Z014.datum876.root
  root1 := Elkies28.K28Z014.datum877.root
  root2 := Elkies28.K28Z014.datum878.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144019)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62293, by decide⟩ ⟨62294, by decide⟩ ⟨62295, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144019) = [(62293, 2), (62294, 2), (62295, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum876 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum877 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum878 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum876 (mem311 Elkies28.K28Z014.datum876 hm0) ⟨62293, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum877 (mem311 Elkies28.K28Z014.datum877 hm1) ⟨62294, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum878 (mem311 Elkies28.K28Z014.datum878 hm2) ⟨62295, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144019

namespace Row144020
local instance : Fact (Nat.Prime 780433) := ⟨Elkies28.K28Z014.datum880.prime⟩
noncomputable def split : SplitData 780433 where
  t0 := Elkies28.K28Z014.datum880.translatedRoot
  t1 := Elkies28.K28Z014.datum881.translatedRoot
  t2 := Elkies28.K28Z014.datum882.translatedRoot
  exponent := Elkies28.K28Z014.datum880.exponent
  root0 := Elkies28.K28Z014.datum880.root
  root1 := Elkies28.K28Z014.datum881.root
  root2 := Elkies28.K28Z014.datum882.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144020)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62297, by decide⟩ ⟨62298, by decide⟩ ⟨62299, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144020) = [(62297, 2), (62298, 2), (62299, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum880 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum881 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum882 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum880 (mem311 Elkies28.K28Z014.datum880 hm0) ⟨62297, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum881 (mem311 Elkies28.K28Z014.datum881 hm1) ⟨62298, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum882 (mem311 Elkies28.K28Z014.datum882 hm2) ⟨62299, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144020

namespace Row144021
local instance : Fact (Nat.Prime 780671) := ⟨Elkies28.K28Z014.datum889.prime⟩
noncomputable def split : SplitData 780671 where
  t0 := Elkies28.K28Z014.datum889.translatedRoot
  t1 := Elkies28.K28Z014.datum890.translatedRoot
  t2 := Elkies28.K28Z014.datum891.translatedRoot
  exponent := Elkies28.K28Z014.datum889.exponent
  root0 := Elkies28.K28Z014.datum889.root
  root1 := Elkies28.K28Z014.datum890.root
  root2 := Elkies28.K28Z014.datum891.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144021)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62306, by decide⟩ ⟨62307, by decide⟩ ⟨62308, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144021) = [(62306, 2), (62307, 2), (62308, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum889 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum890 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum891 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum889 (mem311 Elkies28.K28Z014.datum889 hm0) ⟨62306, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum890 (mem311 Elkies28.K28Z014.datum890 hm1) ⟨62307, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum891 (mem311 Elkies28.K28Z014.datum891 hm2) ⟨62308, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144021

namespace Row144022
local instance : Fact (Nat.Prime 780679) := ⟨Elkies28.K28Z014.datum892.prime⟩
noncomputable def split : SplitData 780679 where
  t0 := Elkies28.K28Z014.datum892.translatedRoot
  t1 := Elkies28.K28Z014.datum893.translatedRoot
  t2 := Elkies28.K28Z014.datum894.translatedRoot
  exponent := Elkies28.K28Z014.datum892.exponent
  root0 := Elkies28.K28Z014.datum892.root
  root1 := Elkies28.K28Z014.datum893.root
  root2 := Elkies28.K28Z014.datum894.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144022)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62309, by decide⟩ ⟨62310, by decide⟩ ⟨62311, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144022) = [(62309, 2), (62310, 2), (62311, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum892 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum893 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum894 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum892 (mem311 Elkies28.K28Z014.datum892 hm0) ⟨62309, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum893 (mem311 Elkies28.K28Z014.datum893 hm1) ⟨62310, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum894 (mem311 Elkies28.K28Z014.datum894 hm2) ⟨62311, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144022

namespace Row144023
local instance : Fact (Nat.Prime 780853) := ⟨Elkies28.K28Z014.datum904.prime⟩
noncomputable def split : SplitData 780853 where
  t0 := Elkies28.K28Z014.datum904.translatedRoot
  t1 := Elkies28.K28Z014.datum905.translatedRoot
  t2 := Elkies28.K28Z014.datum906.translatedRoot
  exponent := Elkies28.K28Z014.datum904.exponent
  root0 := Elkies28.K28Z014.datum904.root
  root1 := Elkies28.K28Z014.datum905.root
  root2 := Elkies28.K28Z014.datum906.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144023)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62321, by decide⟩ ⟨62322, by decide⟩ ⟨62323, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144023) = [(62321, 2), (62322, 2), (62323, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum904 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum905 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum906 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum904 (mem311 Elkies28.K28Z014.datum904 hm0) ⟨62321, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum905 (mem311 Elkies28.K28Z014.datum905 hm1) ⟨62322, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum906 (mem311 Elkies28.K28Z014.datum906 hm2) ⟨62323, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144023

namespace Row144024
local instance : Fact (Nat.Prime 780917) := ⟨Elkies28.K28Z014.datum909.prime⟩
noncomputable def split : SplitData 780917 where
  t0 := Elkies28.K28Z014.datum909.translatedRoot
  t1 := Elkies28.K28Z014.datum910.translatedRoot
  t2 := Elkies28.K28Z014.datum911.translatedRoot
  exponent := Elkies28.K28Z014.datum909.exponent
  root0 := Elkies28.K28Z014.datum909.root
  root1 := Elkies28.K28Z014.datum910.root
  root2 := Elkies28.K28Z014.datum911.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144024)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62326, by decide⟩ ⟨62327, by decide⟩ ⟨62328, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144024) = [(62326, 2), (62327, 2), (62328, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum909 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum910 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum911 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum909 (mem311 Elkies28.K28Z014.datum909 hm0) ⟨62326, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum910 (mem311 Elkies28.K28Z014.datum910 hm1) ⟨62327, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum911 (mem311 Elkies28.K28Z014.datum911 hm2) ⟨62328, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144024

namespace Row144025
local instance : Fact (Nat.Prime 781003) := ⟨Elkies28.K28Z014.datum915.prime⟩
noncomputable def split : SplitData 781003 where
  t0 := Elkies28.K28Z014.datum915.translatedRoot
  t1 := Elkies28.K28Z014.datum916.translatedRoot
  t2 := Elkies28.K28Z014.datum917.translatedRoot
  exponent := Elkies28.K28Z014.datum915.exponent
  root0 := Elkies28.K28Z014.datum915.root
  root1 := Elkies28.K28Z014.datum916.root
  root2 := Elkies28.K28Z014.datum917.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144025)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62332, by decide⟩ ⟨62333, by decide⟩ ⟨62334, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144025) = [(62332, 2), (62333, 2), (62334, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum915 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum916 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum917 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum915 (mem311 Elkies28.K28Z014.datum915 hm0) ⟨62332, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum916 (mem311 Elkies28.K28Z014.datum916 hm1) ⟨62333, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum917 (mem311 Elkies28.K28Z014.datum917 hm2) ⟨62334, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144025

namespace Row144026
local instance : Fact (Nat.Prime 781111) := ⟨Elkies28.K28Z014.datum922.prime⟩
noncomputable def split : SplitData 781111 where
  t0 := Elkies28.K28Z014.datum922.translatedRoot
  t1 := Elkies28.K28Z014.datum923.translatedRoot
  t2 := Elkies28.K28Z014.datum924.translatedRoot
  exponent := Elkies28.K28Z014.datum922.exponent
  root0 := Elkies28.K28Z014.datum922.root
  root1 := Elkies28.K28Z014.datum923.root
  root2 := Elkies28.K28Z014.datum924.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144026)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62339, by decide⟩ ⟨62340, by decide⟩ ⟨62341, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144026) = [(62339, 2), (62340, 2), (62341, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum922 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum923 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum924 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum922 (mem311 Elkies28.K28Z014.datum922 hm0) ⟨62339, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum923 (mem311 Elkies28.K28Z014.datum923 hm1) ⟨62340, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum924 (mem311 Elkies28.K28Z014.datum924 hm2) ⟨62341, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144026

namespace Row144027
local instance : Fact (Nat.Prime 781127) := ⟨Elkies28.K28Z014.datum925.prime⟩
noncomputable def split : SplitData 781127 where
  t0 := Elkies28.K28Z014.datum925.translatedRoot
  t1 := Elkies28.K28Z014.datum926.translatedRoot
  t2 := Elkies28.K28Z014.datum927.translatedRoot
  exponent := Elkies28.K28Z014.datum925.exponent
  root0 := Elkies28.K28Z014.datum925.root
  root1 := Elkies28.K28Z014.datum926.root
  root2 := Elkies28.K28Z014.datum927.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144027)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62342, by decide⟩ ⟨62343, by decide⟩ ⟨62344, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144027) = [(62342, 2), (62343, 2), (62344, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum925 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum926 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum927 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum925 (mem311 Elkies28.K28Z014.datum925 hm0) ⟨62342, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum926 (mem311 Elkies28.K28Z014.datum926 hm1) ⟨62343, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum927 (mem311 Elkies28.K28Z014.datum927 hm2) ⟨62344, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144027

namespace Row144028
local instance : Fact (Nat.Prime 781139) := ⟨Elkies28.K28Z014.datum929.prime⟩
noncomputable def split : SplitData 781139 where
  t0 := Elkies28.K28Z014.datum929.translatedRoot
  t1 := Elkies28.K28Z014.datum930.translatedRoot
  t2 := Elkies28.K28Z014.datum931.translatedRoot
  exponent := Elkies28.K28Z014.datum929.exponent
  root0 := Elkies28.K28Z014.datum929.root
  root1 := Elkies28.K28Z014.datum930.root
  root2 := Elkies28.K28Z014.datum931.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144028)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62346, by decide⟩ ⟨62347, by decide⟩ ⟨62348, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144028) = [(62346, 2), (62347, 2), (62348, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum929 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum930 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum931 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum929 (mem311 Elkies28.K28Z014.datum929 hm0) ⟨62346, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum930 (mem311 Elkies28.K28Z014.datum930 hm1) ⟨62347, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum931 (mem311 Elkies28.K28Z014.datum931 hm2) ⟨62348, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144028

namespace Row144029
local instance : Fact (Nat.Prime 781163) := ⟨Elkies28.K28Z014.datum932.prime⟩
noncomputable def split : SplitData 781163 where
  t0 := Elkies28.K28Z014.datum932.translatedRoot
  t1 := Elkies28.K28Z014.datum933.translatedRoot
  t2 := Elkies28.K28Z014.datum934.translatedRoot
  exponent := Elkies28.K28Z014.datum932.exponent
  root0 := Elkies28.K28Z014.datum932.root
  root1 := Elkies28.K28Z014.datum933.root
  root2 := Elkies28.K28Z014.datum934.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144029)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62349, by decide⟩ ⟨62350, by decide⟩ ⟨62351, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144029) = [(62349, 2), (62350, 2), (62351, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum932 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum933 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum934 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum932 (mem311 Elkies28.K28Z014.datum932 hm0) ⟨62349, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum933 (mem311 Elkies28.K28Z014.datum933 hm1) ⟨62350, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum934 (mem311 Elkies28.K28Z014.datum934 hm2) ⟨62351, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144029

namespace Row144030
local instance : Fact (Nat.Prime 781199) := ⟨Elkies28.K28Z014.datum936.prime⟩
noncomputable def split : SplitData 781199 where
  t0 := Elkies28.K28Z014.datum936.translatedRoot
  t1 := Elkies28.K28Z014.datum937.translatedRoot
  t2 := Elkies28.K28Z014.datum938.translatedRoot
  exponent := Elkies28.K28Z014.datum936.exponent
  root0 := Elkies28.K28Z014.datum936.root
  root1 := Elkies28.K28Z014.datum937.root
  root2 := Elkies28.K28Z014.datum938.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144030)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62353, by decide⟩ ⟨62354, by decide⟩ ⟨62355, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144030) = [(62353, 2), (62354, 2), (62355, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum936 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum937 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum938 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum936 (mem311 Elkies28.K28Z014.datum936 hm0) ⟨62353, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum937 (mem311 Elkies28.K28Z014.datum937 hm1) ⟨62354, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum938 (mem311 Elkies28.K28Z014.datum938 hm2) ⟨62355, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144030

namespace Row144031
local instance : Fact (Nat.Prime 781211) := ⟨Elkies28.K28Z014.datum939.prime⟩
noncomputable def split : SplitData 781211 where
  t0 := Elkies28.K28Z014.datum939.translatedRoot
  t1 := Elkies28.K28Z014.datum940.translatedRoot
  t2 := Elkies28.K28Z014.datum941.translatedRoot
  exponent := Elkies28.K28Z014.datum939.exponent
  root0 := Elkies28.K28Z014.datum939.root
  root1 := Elkies28.K28Z014.datum940.root
  root2 := Elkies28.K28Z014.datum941.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144031)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62356, by decide⟩ ⟨62357, by decide⟩ ⟨62358, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144031) = [(62356, 2), (62357, 2), (62358, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum939 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum940 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum941 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum939 (mem311 Elkies28.K28Z014.datum939 hm0) ⟨62356, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum940 (mem311 Elkies28.K28Z014.datum940 hm1) ⟨62357, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum941 (mem311 Elkies28.K28Z014.datum941 hm2) ⟨62358, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144031

namespace Row144032
local instance : Fact (Nat.Prime 781409) := ⟨Elkies28.K28Z014.datum952.prime⟩
noncomputable def split : SplitData 781409 where
  t0 := Elkies28.K28Z014.datum952.translatedRoot
  t1 := Elkies28.K28Z014.datum953.translatedRoot
  t2 := Elkies28.K28Z014.datum954.translatedRoot
  exponent := Elkies28.K28Z014.datum952.exponent
  root0 := Elkies28.K28Z014.datum952.root
  root1 := Elkies28.K28Z014.datum953.root
  root2 := Elkies28.K28Z014.datum954.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144032)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62369, by decide⟩ ⟨62370, by decide⟩ ⟨62371, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144032) = [(62369, 2), (62370, 2), (62371, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum952 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum953 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum954 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum952 (mem311 Elkies28.K28Z014.datum952 hm0) ⟨62369, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum953 (mem311 Elkies28.K28Z014.datum953 hm1) ⟨62370, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum954 (mem311 Elkies28.K28Z014.datum954 hm2) ⟨62371, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144032

namespace Row144033
local instance : Fact (Nat.Prime 781433) := ⟨Elkies28.K28Z014.datum957.prime⟩
noncomputable def split : SplitData 781433 where
  t0 := Elkies28.K28Z014.datum957.translatedRoot
  t1 := Elkies28.K28Z014.datum958.translatedRoot
  t2 := Elkies28.K28Z014.datum959.translatedRoot
  exponent := Elkies28.K28Z014.datum957.exponent
  root0 := Elkies28.K28Z014.datum957.root
  root1 := Elkies28.K28Z014.datum958.root
  root2 := Elkies28.K28Z014.datum959.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144033)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62374, by decide⟩ ⟨62375, by decide⟩ ⟨62376, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144033) = [(62374, 2), (62375, 2), (62376, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum957 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum958 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum959 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum957 (mem311 Elkies28.K28Z014.datum957 hm0) ⟨62374, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum958 (mem311 Elkies28.K28Z014.datum958 hm1) ⟨62375, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum959 (mem311 Elkies28.K28Z014.datum959 hm2) ⟨62376, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144033

namespace Row144034
local instance : Fact (Nat.Prime 781453) := ⟨Elkies28.K28Z014.datum960.prime⟩
noncomputable def split : SplitData 781453 where
  t0 := Elkies28.K28Z014.datum960.translatedRoot
  t1 := Elkies28.K28Z014.datum961.translatedRoot
  t2 := Elkies28.K28Z014.datum962.translatedRoot
  exponent := Elkies28.K28Z014.datum960.exponent
  root0 := Elkies28.K28Z014.datum960.root
  root1 := Elkies28.K28Z014.datum961.root
  root2 := Elkies28.K28Z014.datum962.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144034)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62377, by decide⟩ ⟨62378, by decide⟩ ⟨62379, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144034) = [(62377, 2), (62378, 2), (62379, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum960 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum961 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum962 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum960 (mem311 Elkies28.K28Z014.datum960 hm0) ⟨62377, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum961 (mem311 Elkies28.K28Z014.datum961 hm1) ⟨62378, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum962 (mem311 Elkies28.K28Z014.datum962 hm2) ⟨62379, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144034

namespace Row144035
local instance : Fact (Nat.Prime 781559) := ⟨Elkies28.K28Z014.datum968.prime⟩
noncomputable def split : SplitData 781559 where
  t0 := Elkies28.K28Z014.datum968.translatedRoot
  t1 := Elkies28.K28Z014.datum969.translatedRoot
  t2 := Elkies28.K28Z014.datum970.translatedRoot
  exponent := Elkies28.K28Z014.datum968.exponent
  root0 := Elkies28.K28Z014.datum968.root
  root1 := Elkies28.K28Z014.datum969.root
  root2 := Elkies28.K28Z014.datum970.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144035)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62385, by decide⟩ ⟨62386, by decide⟩ ⟨62387, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144035) = [(62385, 2), (62386, 2), (62387, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum968 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum969 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum970 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum968 (mem311 Elkies28.K28Z014.datum968 hm0) ⟨62385, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum969 (mem311 Elkies28.K28Z014.datum969 hm1) ⟨62386, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum970 (mem311 Elkies28.K28Z014.datum970 hm2) ⟨62387, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144035

namespace Row144036
local instance : Fact (Nat.Prime 781633) := ⟨Elkies28.K28Z014.datum977.prime⟩
noncomputable def split : SplitData 781633 where
  t0 := Elkies28.K28Z014.datum977.translatedRoot
  t1 := Elkies28.K28Z014.datum978.translatedRoot
  t2 := Elkies28.K28Z014.datum979.translatedRoot
  exponent := Elkies28.K28Z014.datum977.exponent
  root0 := Elkies28.K28Z014.datum977.root
  root1 := Elkies28.K28Z014.datum978.root
  root2 := Elkies28.K28Z014.datum979.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144036)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62394, by decide⟩ ⟨62395, by decide⟩ ⟨62396, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144036) = [(62394, 2), (62395, 2), (62396, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum977 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum978 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum979 ∈ Elkies28.K28C311.rawData := by simp [Elkies28.K28C311.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum977 (mem311 Elkies28.K28Z014.datum977 hm0) ⟨62394, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum978 (mem311 Elkies28.K28Z014.datum978 hm1) ⟨62395, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum979 (mem311 Elkies28.K28Z014.datum979 hm2) ⟨62396, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144036

namespace Row144037
local instance : Fact (Nat.Prime 781741) := ⟨Elkies28.K28Z014.datum983.prime⟩
noncomputable def split : SplitData 781741 where
  t0 := Elkies28.K28Z014.datum983.translatedRoot
  t1 := Elkies28.K28Z014.datum984.translatedRoot
  t2 := Elkies28.K28Z014.datum985.translatedRoot
  exponent := Elkies28.K28Z014.datum983.exponent
  root0 := Elkies28.K28Z014.datum983.root
  root1 := Elkies28.K28Z014.datum984.root
  root2 := Elkies28.K28Z014.datum985.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144037)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62400, by decide⟩ ⟨62401, by decide⟩ ⟨62402, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144037) = [(62400, 2), (62401, 2), (62402, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum983 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum984 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum985 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum983 (mem312 Elkies28.K28Z014.datum983 hm0) ⟨62400, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum984 (mem312 Elkies28.K28Z014.datum984 hm1) ⟨62401, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum985 (mem312 Elkies28.K28Z014.datum985 hm2) ⟨62402, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144037

namespace Row144038
local instance : Fact (Nat.Prime 781897) := ⟨Elkies28.K28Z014.datum990.prime⟩
noncomputable def split : SplitData 781897 where
  t0 := Elkies28.K28Z014.datum990.translatedRoot
  t1 := Elkies28.K28Z014.datum991.translatedRoot
  t2 := Elkies28.K28Z014.datum992.translatedRoot
  exponent := Elkies28.K28Z014.datum990.exponent
  root0 := Elkies28.K28Z014.datum990.root
  root1 := Elkies28.K28Z014.datum991.root
  root2 := Elkies28.K28Z014.datum992.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144038)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62407, by decide⟩ ⟨62408, by decide⟩ ⟨62409, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144038) = [(62407, 2), (62408, 2), (62409, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum990 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum991 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum992 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum990 (mem312 Elkies28.K28Z014.datum990 hm0) ⟨62407, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum991 (mem312 Elkies28.K28Z014.datum991 hm1) ⟨62408, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum992 (mem312 Elkies28.K28Z014.datum992 hm2) ⟨62409, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144038

namespace Row144039
local instance : Fact (Nat.Prime 781967) := ⟨Elkies28.K28Z014.datum994.prime⟩
noncomputable def split : SplitData 781967 where
  t0 := Elkies28.K28Z014.datum994.translatedRoot
  t1 := Elkies28.K28Z014.datum995.translatedRoot
  t2 := Elkies28.K28Z014.datum996.translatedRoot
  exponent := Elkies28.K28Z014.datum994.exponent
  root0 := Elkies28.K28Z014.datum994.root
  root1 := Elkies28.K28Z014.datum995.root
  root2 := Elkies28.K28Z014.datum996.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144039)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62411, by decide⟩ ⟨62412, by decide⟩ ⟨62413, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144039) = [(62411, 2), (62412, 2), (62413, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum994 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum995 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum996 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum994 (mem312 Elkies28.K28Z014.datum994 hm0) ⟨62411, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum995 (mem312 Elkies28.K28Z014.datum995 hm1) ⟨62412, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z014.datum996 (mem312 Elkies28.K28Z014.datum996 hm2) ⟨62413, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144039

namespace Row144040
local instance : Fact (Nat.Prime 781999) := ⟨Elkies28.K28Z014.datum999.prime⟩
noncomputable def split : SplitData 781999 where
  t0 := Elkies28.K28Z014.datum999.translatedRoot
  t1 := Elkies28.K28Z015.datum000.translatedRoot
  t2 := Elkies28.K28Z015.datum001.translatedRoot
  exponent := Elkies28.K28Z014.datum999.exponent
  root0 := Elkies28.K28Z014.datum999.root
  root1 := Elkies28.K28Z015.datum000.root
  root2 := Elkies28.K28Z015.datum001.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144040)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62416, by decide⟩ ⟨62417, by decide⟩ ⟨62418, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144040) = [(62416, 2), (62417, 2), (62418, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum999 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum000 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum001 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z014.datum999 (mem312 Elkies28.K28Z014.datum999 hm0) ⟨62416, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum000 (mem312 Elkies28.K28Z015.datum000 hm1) ⟨62417, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum001 (mem312 Elkies28.K28Z015.datum001 hm2) ⟨62418, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144040

namespace Row144041
local instance : Fact (Nat.Prime 782147) := ⟨Elkies28.K28Z015.datum007.prime⟩
noncomputable def split : SplitData 782147 where
  t0 := Elkies28.K28Z015.datum007.translatedRoot
  t1 := Elkies28.K28Z015.datum008.translatedRoot
  t2 := Elkies28.K28Z015.datum009.translatedRoot
  exponent := Elkies28.K28Z015.datum007.exponent
  root0 := Elkies28.K28Z015.datum007.root
  root1 := Elkies28.K28Z015.datum008.root
  root2 := Elkies28.K28Z015.datum009.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144041)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62424, by decide⟩ ⟨62425, by decide⟩ ⟨62426, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144041) = [(62424, 2), (62425, 2), (62426, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum007 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum008 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum009 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum007 (mem312 Elkies28.K28Z015.datum007 hm0) ⟨62424, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum008 (mem312 Elkies28.K28Z015.datum008 hm1) ⟨62425, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum009 (mem312 Elkies28.K28Z015.datum009 hm2) ⟨62426, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144041

namespace Row144042
local instance : Fact (Nat.Prime 782209) := ⟨Elkies28.K28Z015.datum013.prime⟩
noncomputable def split : SplitData 782209 where
  t0 := Elkies28.K28Z015.datum013.translatedRoot
  t1 := Elkies28.K28Z015.datum014.translatedRoot
  t2 := Elkies28.K28Z015.datum015.translatedRoot
  exponent := Elkies28.K28Z015.datum013.exponent
  root0 := Elkies28.K28Z015.datum013.root
  root1 := Elkies28.K28Z015.datum014.root
  root2 := Elkies28.K28Z015.datum015.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144042)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62430, by decide⟩ ⟨62431, by decide⟩ ⟨62432, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144042) = [(62430, 2), (62431, 2), (62432, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum013 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum014 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum015 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum013 (mem312 Elkies28.K28Z015.datum013 hm0) ⟨62430, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum014 (mem312 Elkies28.K28Z015.datum014 hm1) ⟨62431, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum015 (mem312 Elkies28.K28Z015.datum015 hm2) ⟨62432, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144042

namespace Row144043
local instance : Fact (Nat.Prime 782231) := ⟨Elkies28.K28Z015.datum017.prime⟩
noncomputable def split : SplitData 782231 where
  t0 := Elkies28.K28Z015.datum017.translatedRoot
  t1 := Elkies28.K28Z015.datum018.translatedRoot
  t2 := Elkies28.K28Z015.datum019.translatedRoot
  exponent := Elkies28.K28Z015.datum017.exponent
  root0 := Elkies28.K28Z015.datum017.root
  root1 := Elkies28.K28Z015.datum018.root
  root2 := Elkies28.K28Z015.datum019.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144043)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62434, by decide⟩ ⟨62435, by decide⟩ ⟨62436, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144043) = [(62434, 2), (62435, 2), (62436, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum017 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum018 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum019 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum017 (mem312 Elkies28.K28Z015.datum017 hm0) ⟨62434, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum018 (mem312 Elkies28.K28Z015.datum018 hm1) ⟨62435, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum019 (mem312 Elkies28.K28Z015.datum019 hm2) ⟨62436, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144043

namespace Row144044
local instance : Fact (Nat.Prime 782267) := ⟨Elkies28.K28Z015.datum022.prime⟩
noncomputable def split : SplitData 782267 where
  t0 := Elkies28.K28Z015.datum022.translatedRoot
  t1 := Elkies28.K28Z015.datum023.translatedRoot
  t2 := Elkies28.K28Z015.datum024.translatedRoot
  exponent := Elkies28.K28Z015.datum022.exponent
  root0 := Elkies28.K28Z015.datum022.root
  root1 := Elkies28.K28Z015.datum023.root
  root2 := Elkies28.K28Z015.datum024.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144044)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62439, by decide⟩ ⟨62440, by decide⟩ ⟨62441, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144044) = [(62439, 2), (62440, 2), (62441, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum022 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum023 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum024 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum022 (mem312 Elkies28.K28Z015.datum022 hm0) ⟨62439, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum023 (mem312 Elkies28.K28Z015.datum023 hm1) ⟨62440, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum024 (mem312 Elkies28.K28Z015.datum024 hm2) ⟨62441, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144044

namespace Row144045
local instance : Fact (Nat.Prime 782371) := ⟨Elkies28.K28Z015.datum028.prime⟩
noncomputable def split : SplitData 782371 where
  t0 := Elkies28.K28Z015.datum028.translatedRoot
  t1 := Elkies28.K28Z015.datum029.translatedRoot
  t2 := Elkies28.K28Z015.datum030.translatedRoot
  exponent := Elkies28.K28Z015.datum028.exponent
  root0 := Elkies28.K28Z015.datum028.root
  root1 := Elkies28.K28Z015.datum029.root
  root2 := Elkies28.K28Z015.datum030.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144045)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62445, by decide⟩ ⟨62446, by decide⟩ ⟨62447, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144045) = [(62445, 2), (62446, 2), (62447, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum028 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum029 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum030 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum028 (mem312 Elkies28.K28Z015.datum028 hm0) ⟨62445, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum029 (mem312 Elkies28.K28Z015.datum029 hm1) ⟨62446, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum030 (mem312 Elkies28.K28Z015.datum030 hm2) ⟨62447, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144045

namespace Row144046
local instance : Fact (Nat.Prime 782381) := ⟨Elkies28.K28Z015.datum031.prime⟩
noncomputable def split : SplitData 782381 where
  t0 := Elkies28.K28Z015.datum031.translatedRoot
  t1 := Elkies28.K28Z015.datum032.translatedRoot
  t2 := Elkies28.K28Z015.datum033.translatedRoot
  exponent := Elkies28.K28Z015.datum031.exponent
  root0 := Elkies28.K28Z015.datum031.root
  root1 := Elkies28.K28Z015.datum032.root
  root2 := Elkies28.K28Z015.datum033.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144046)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62448, by decide⟩ ⟨62449, by decide⟩ ⟨62450, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144046) = [(62448, 2), (62449, 2), (62450, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum031 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum032 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum033 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum031 (mem312 Elkies28.K28Z015.datum031 hm0) ⟨62448, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum032 (mem312 Elkies28.K28Z015.datum032 hm1) ⟨62449, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum033 (mem312 Elkies28.K28Z015.datum033 hm2) ⟨62450, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144046

namespace Row144047
local instance : Fact (Nat.Prime 782389) := ⟨Elkies28.K28Z015.datum034.prime⟩
noncomputable def split : SplitData 782389 where
  t0 := Elkies28.K28Z015.datum034.translatedRoot
  t1 := Elkies28.K28Z015.datum035.translatedRoot
  t2 := Elkies28.K28Z015.datum036.translatedRoot
  exponent := Elkies28.K28Z015.datum034.exponent
  root0 := Elkies28.K28Z015.datum034.root
  root1 := Elkies28.K28Z015.datum035.root
  root2 := Elkies28.K28Z015.datum036.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144047)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62451, by decide⟩ ⟨62452, by decide⟩ ⟨62453, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144047) = [(62451, 2), (62452, 2), (62453, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum034 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum035 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum036 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum034 (mem312 Elkies28.K28Z015.datum034 hm0) ⟨62451, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum035 (mem312 Elkies28.K28Z015.datum035 hm1) ⟨62452, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum036 (mem312 Elkies28.K28Z015.datum036 hm2) ⟨62453, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144047

def part000 : List (Fin 149155) := [rowFin 143948, rowFin 143949, rowFin 143950, rowFin 143951, rowFin 143952, rowFin 143953, rowFin 143954, rowFin 143955, rowFin 143956, rowFin 143957]

def part001 : List (Fin 149155) := [rowFin 143958, rowFin 143959, rowFin 143960, rowFin 143961, rowFin 143962, rowFin 143963, rowFin 143964, rowFin 143965, rowFin 143966, rowFin 143967]

def part002 : List (Fin 149155) := [rowFin 143968, rowFin 143969, rowFin 143970, rowFin 143971, rowFin 143972, rowFin 143973, rowFin 143974, rowFin 143975, rowFin 143976, rowFin 143977]

def part003 : List (Fin 149155) := [rowFin 143978, rowFin 143979, rowFin 143980, rowFin 143981, rowFin 143982, rowFin 143983, rowFin 143984, rowFin 143985, rowFin 143986, rowFin 143987]

def part004 : List (Fin 149155) := [rowFin 143988, rowFin 143989, rowFin 143990, rowFin 143991, rowFin 143992, rowFin 143993, rowFin 143994, rowFin 143995, rowFin 143996, rowFin 143997]

def part005 : List (Fin 149155) := [rowFin 143998, rowFin 143999, rowFin 144000, rowFin 144001, rowFin 144002, rowFin 144003, rowFin 144004, rowFin 144005, rowFin 144006, rowFin 144007]

def part006 : List (Fin 149155) := [rowFin 144008, rowFin 144009, rowFin 144010, rowFin 144011, rowFin 144012, rowFin 144013, rowFin 144014, rowFin 144015, rowFin 144016, rowFin 144017]

def part007 : List (Fin 149155) := [rowFin 144018, rowFin 144019, rowFin 144020, rowFin 144021, rowFin 144022, rowFin 144023, rowFin 144024, rowFin 144025, rowFin 144026, rowFin 144027]

def part008 : List (Fin 149155) := [rowFin 144028, rowFin 144029, rowFin 144030, rowFin 144031, rowFin 144032, rowFin 144033, rowFin 144034, rowFin 144035, rowFin 144036, rowFin 144037]

def part009 : List (Fin 149155) := [rowFin 144038, rowFin 144039, rowFin 144040, rowFin 144041, rowFin 144042, rowFin 144043, rowFin 144044, rowFin 144045, rowFin 144046, rowFin 144047]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143948.done (And.intro Row143949.done (And.intro Row143950.done (And.intro Row143951.done (And.intro Row143952.done (And.intro Row143953.done (And.intro Row143954.done (And.intro Row143955.done (And.intro Row143956.done (Row143957.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143958.done (And.intro Row143959.done (And.intro Row143960.done (And.intro Row143961.done (And.intro Row143962.done (And.intro Row143963.done (And.intro Row143964.done (And.intro Row143965.done (And.intro Row143966.done (Row143967.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143968.done (And.intro Row143969.done (And.intro Row143970.done (And.intro Row143971.done (And.intro Row143972.done (And.intro Row143973.done (And.intro Row143974.done (And.intro Row143975.done (And.intro Row143976.done (Row143977.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143978.done (And.intro Row143979.done (And.intro Row143980.done (And.intro Row143981.done (And.intro Row143982.done (And.intro Row143983.done (And.intro Row143984.done (And.intro Row143985.done (And.intro Row143986.done (Row143987.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143988.done (And.intro Row143989.done (And.intro Row143990.done (And.intro Row143991.done (And.intro Row143992.done (And.intro Row143993.done (And.intro Row143994.done (And.intro Row143995.done (And.intro Row143996.done (Row143997.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143998.done (And.intro Row143999.done (And.intro Row144000.done (And.intro Row144001.done (And.intro Row144002.done (And.intro Row144003.done (And.intro Row144004.done (And.intro Row144005.done (And.intro Row144006.done (Row144007.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144008.done (And.intro Row144009.done (And.intro Row144010.done (And.intro Row144011.done (And.intro Row144012.done (And.intro Row144013.done (And.intro Row144014.done (And.intro Row144015.done (And.intro Row144016.done (Row144017.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144018.done (And.intro Row144019.done (And.intro Row144020.done (And.intro Row144021.done (And.intro Row144022.done (And.intro Row144023.done (And.intro Row144024.done (And.intro Row144025.done (And.intro Row144026.done (Row144027.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144028.done (And.intro Row144029.done (And.intro Row144030.done (And.intro Row144031.done (And.intro Row144032.done (And.intro Row144033.done (And.intro Row144034.done (And.intro Row144035.done (And.intro Row144036.done (Row144037.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144038.done (And.intro Row144039.done (And.intro Row144040.done (And.intro Row144041.done (And.intro Row144042.done (And.intro Row144043.done (And.intro Row144044.done (And.intro Row144045.done (And.intro Row144046.done (Row144047.done)))))))))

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
end Elkies28.ScalarShards.G104
