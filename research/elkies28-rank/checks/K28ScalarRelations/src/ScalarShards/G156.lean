import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Z045

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G156
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem464 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C464.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N007.rawData,
    Elkies28.K28T00N058.rawData, List.mem_append]
  exact (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl h)))))

namespace Row149148
local instance : Fact (Nat.Prime 1202329) := ⟨Elkies28.K28Z045.datum496.prime⟩
noncomputable def split : SplitData 1202329 where
  t0 := Elkies28.K28Z045.datum496.translatedRoot
  t1 := Elkies28.K28Z045.datum497.translatedRoot
  t2 := Elkies28.K28Z045.datum498.translatedRoot
  exponent := Elkies28.K28Z045.datum496.exponent
  root0 := Elkies28.K28Z045.datum496.root
  root1 := Elkies28.K28Z045.datum497.root
  root2 := Elkies28.K28Z045.datum498.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149148)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92913, by decide⟩ ⟨92914, by decide⟩ ⟨92915, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149148) = [(92913, 2), (92914, 2), (92915, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum496 ∈ Elkies28.K28C464.rawData := by simp [Elkies28.K28C464.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum497 ∈ Elkies28.K28C464.rawData := by simp [Elkies28.K28C464.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum498 ∈ Elkies28.K28C464.rawData := by simp [Elkies28.K28C464.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum496 (mem464 Elkies28.K28Z045.datum496 hm0) ⟨92913, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum497 (mem464 Elkies28.K28Z045.datum497 hm1) ⟨92914, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum498 (mem464 Elkies28.K28Z045.datum498 hm2) ⟨92915, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149148

namespace Row149149
local instance : Fact (Nat.Prime 1202429) := ⟨Elkies28.K28Z045.datum502.prime⟩
noncomputable def split : SplitData 1202429 where
  t0 := Elkies28.K28Z045.datum502.translatedRoot
  t1 := Elkies28.K28Z045.datum503.translatedRoot
  t2 := Elkies28.K28Z045.datum504.translatedRoot
  exponent := Elkies28.K28Z045.datum502.exponent
  root0 := Elkies28.K28Z045.datum502.root
  root1 := Elkies28.K28Z045.datum503.root
  root2 := Elkies28.K28Z045.datum504.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149149)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92919, by decide⟩ ⟨92920, by decide⟩ ⟨92921, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149149) = [(92919, 2), (92920, 2), (92921, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum502 ∈ Elkies28.K28C464.rawData := by simp [Elkies28.K28C464.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum503 ∈ Elkies28.K28C464.rawData := by simp [Elkies28.K28C464.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum504 ∈ Elkies28.K28C464.rawData := by simp [Elkies28.K28C464.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum502 (mem464 Elkies28.K28Z045.datum502 hm0) ⟨92919, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum503 (mem464 Elkies28.K28Z045.datum503 hm1) ⟨92920, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum504 (mem464 Elkies28.K28Z045.datum504 hm2) ⟨92921, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149149

namespace Row149150
local instance : Fact (Nat.Prime 1202483) := ⟨Elkies28.K28Z045.datum510.prime⟩
noncomputable def split : SplitData 1202483 where
  t0 := Elkies28.K28Z045.datum510.translatedRoot
  t1 := Elkies28.K28Z045.datum511.translatedRoot
  t2 := Elkies28.K28Z045.datum512.translatedRoot
  exponent := Elkies28.K28Z045.datum510.exponent
  root0 := Elkies28.K28Z045.datum510.root
  root1 := Elkies28.K28Z045.datum511.root
  root2 := Elkies28.K28Z045.datum512.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149150)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92927, by decide⟩ ⟨92928, by decide⟩ ⟨92929, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149150) = [(92927, 2), (92928, 2), (92929, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum510 ∈ Elkies28.K28C464.rawData := by simp [Elkies28.K28C464.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum511 ∈ Elkies28.K28C464.rawData := by simp [Elkies28.K28C464.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum512 ∈ Elkies28.K28C464.rawData := by simp [Elkies28.K28C464.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum510 (mem464 Elkies28.K28Z045.datum510 hm0) ⟨92927, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum511 (mem464 Elkies28.K28Z045.datum511 hm1) ⟨92928, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum512 (mem464 Elkies28.K28Z045.datum512 hm2) ⟨92929, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149150

namespace Row149151
local instance : Fact (Nat.Prime 1202561) := ⟨Elkies28.K28Z045.datum516.prime⟩
noncomputable def split : SplitData 1202561 where
  t0 := Elkies28.K28Z045.datum516.translatedRoot
  t1 := Elkies28.K28Z045.datum517.translatedRoot
  t2 := Elkies28.K28Z045.datum518.translatedRoot
  exponent := Elkies28.K28Z045.datum516.exponent
  root0 := Elkies28.K28Z045.datum516.root
  root1 := Elkies28.K28Z045.datum517.root
  root2 := Elkies28.K28Z045.datum518.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149151)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92933, by decide⟩ ⟨92934, by decide⟩ ⟨92935, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149151) = [(92933, 2), (92934, 2), (92935, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum516 ∈ Elkies28.K28C464.rawData := by simp [Elkies28.K28C464.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum517 ∈ Elkies28.K28C464.rawData := by simp [Elkies28.K28C464.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum518 ∈ Elkies28.K28C464.rawData := by simp [Elkies28.K28C464.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum516 (mem464 Elkies28.K28Z045.datum516 hm0) ⟨92933, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum517 (mem464 Elkies28.K28Z045.datum517 hm1) ⟨92934, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum518 (mem464 Elkies28.K28Z045.datum518 hm2) ⟨92935, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149151

namespace Row149152
local instance : Fact (Nat.Prime 1202569) := ⟨Elkies28.K28Z045.datum519.prime⟩
noncomputable def split : SplitData 1202569 where
  t0 := Elkies28.K28Z045.datum519.translatedRoot
  t1 := Elkies28.K28Z045.datum520.translatedRoot
  t2 := Elkies28.K28Z045.datum521.translatedRoot
  exponent := Elkies28.K28Z045.datum519.exponent
  root0 := Elkies28.K28Z045.datum519.root
  root1 := Elkies28.K28Z045.datum520.root
  root2 := Elkies28.K28Z045.datum521.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149152)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92936, by decide⟩ ⟨92937, by decide⟩ ⟨92938, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149152) = [(92936, 2), (92937, 2), (92938, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum519 ∈ Elkies28.K28C464.rawData := by simp [Elkies28.K28C464.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum520 ∈ Elkies28.K28C464.rawData := by simp [Elkies28.K28C464.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum521 ∈ Elkies28.K28C464.rawData := by simp [Elkies28.K28C464.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum519 (mem464 Elkies28.K28Z045.datum519 hm0) ⟨92936, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum520 (mem464 Elkies28.K28Z045.datum520 hm1) ⟨92937, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum521 (mem464 Elkies28.K28Z045.datum521 hm2) ⟨92938, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149152

namespace Row149153
local instance : Fact (Nat.Prime 1202603) := ⟨Elkies28.K28Z045.datum522.prime⟩
noncomputable def split : SplitData 1202603 where
  t0 := Elkies28.K28Z045.datum522.translatedRoot
  t1 := Elkies28.K28Z045.datum523.translatedRoot
  t2 := Elkies28.K28Z045.datum524.translatedRoot
  exponent := Elkies28.K28Z045.datum522.exponent
  root0 := Elkies28.K28Z045.datum522.root
  root1 := Elkies28.K28Z045.datum523.root
  root2 := Elkies28.K28Z045.datum524.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149153)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92939, by decide⟩ ⟨92940, by decide⟩ ⟨92941, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149153) = [(92939, 2), (92940, 2), (92941, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum522 ∈ Elkies28.K28C464.rawData := by simp [Elkies28.K28C464.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum523 ∈ Elkies28.K28C464.rawData := by simp [Elkies28.K28C464.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum524 ∈ Elkies28.K28C464.rawData := by simp [Elkies28.K28C464.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum522 (mem464 Elkies28.K28Z045.datum522 hm0) ⟨92939, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum523 (mem464 Elkies28.K28Z045.datum523 hm1) ⟨92940, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum524 (mem464 Elkies28.K28Z045.datum524 hm2) ⟨92941, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149153

namespace Row149154
local instance : Fact (Nat.Prime 1202629) := ⟨Elkies28.K28Z045.datum525.prime⟩
noncomputable def split : SplitData 1202629 where
  t0 := Elkies28.K28Z045.datum525.translatedRoot
  t1 := Elkies28.K28Z045.datum526.translatedRoot
  t2 := Elkies28.K28Z045.datum527.translatedRoot
  exponent := Elkies28.K28Z045.datum525.exponent
  root0 := Elkies28.K28Z045.datum525.root
  root1 := Elkies28.K28Z045.datum526.root
  root2 := Elkies28.K28Z045.datum527.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149154)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92942, by decide⟩ ⟨92943, by decide⟩ ⟨92944, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149154) = [(92942, 2), (92943, 2), (92944, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum525 ∈ Elkies28.K28C464.rawData := by simp [Elkies28.K28C464.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum526 ∈ Elkies28.K28C464.rawData := by simp [Elkies28.K28C464.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum527 ∈ Elkies28.K28C464.rawData := by simp [Elkies28.K28C464.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum525 (mem464 Elkies28.K28Z045.datum525 hm0) ⟨92942, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum526 (mem464 Elkies28.K28Z045.datum526 hm1) ⟨92943, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum527 (mem464 Elkies28.K28Z045.datum527 hm2) ⟨92944, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149154

def part000 : List (Fin 149155) := [rowFin 149148, rowFin 149149, rowFin 149150, rowFin 149151, rowFin 149152, rowFin 149153, rowFin 149154]

def indices : List (Fin 149155) := part000 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row149148.done (And.intro Row149149.done (And.intro Row149150.done (And.intro Row149151.done (And.intro Row149152.done (And.intro Row149153.done (Row149154.done))))))

theorem proofs : indices.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) :=
  List.forall_append.mpr ⟨proofs000, (by simp)⟩

theorem done {i : Fin 149155} (hi : i ∈ indices) :
    ordinaryPi (FullData.A.row i) = 0 :=
  (List.forall_iff_forall_mem.mp proofs) i hi


end
end Elkies28.ScalarShards.G156
