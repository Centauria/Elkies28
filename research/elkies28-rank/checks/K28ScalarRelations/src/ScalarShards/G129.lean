import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Z029

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G129
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem383 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C383.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N005.rawData,
    Elkies28.K28T00N047.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inr h))))))))

private lemma mem384 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C384.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N006.rawData,
    Elkies28.K28T00N048.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))))))))))))))))

private lemma mem385 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C385.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N006.rawData,
    Elkies28.K28T00N048.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))

namespace Row146448
local instance : Fact (Nat.Prime 975811) := ⟨Elkies28.K28Z029.datum276.prime⟩
noncomputable def split : SplitData 975811 where
  t0 := Elkies28.K28Z029.datum276.translatedRoot
  t1 := Elkies28.K28Z029.datum277.translatedRoot
  t2 := Elkies28.K28Z029.datum278.translatedRoot
  exponent := Elkies28.K28Z029.datum276.exponent
  root0 := Elkies28.K28Z029.datum276.root
  root1 := Elkies28.K28Z029.datum277.root
  root2 := Elkies28.K28Z029.datum278.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146448)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76693, by decide⟩ ⟨76694, by decide⟩ ⟨76695, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146448) = [(76693, 2), (76694, 2), (76695, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum276 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum277 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum278 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum276 (mem383 Elkies28.K28Z029.datum276 hm0) ⟨76693, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum277 (mem383 Elkies28.K28Z029.datum277 hm1) ⟨76694, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum278 (mem383 Elkies28.K28Z029.datum278 hm2) ⟨76695, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146448

namespace Row146449
local instance : Fact (Nat.Prime 975899) := ⟨Elkies28.K28Z029.datum282.prime⟩
noncomputable def split : SplitData 975899 where
  t0 := Elkies28.K28Z029.datum282.translatedRoot
  t1 := Elkies28.K28Z029.datum283.translatedRoot
  t2 := Elkies28.K28Z029.datum284.translatedRoot
  exponent := Elkies28.K28Z029.datum282.exponent
  root0 := Elkies28.K28Z029.datum282.root
  root1 := Elkies28.K28Z029.datum283.root
  root2 := Elkies28.K28Z029.datum284.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146449)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76699, by decide⟩ ⟨76700, by decide⟩ ⟨76701, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146449) = [(76699, 2), (76700, 2), (76701, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum282 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum283 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum284 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum282 (mem383 Elkies28.K28Z029.datum282 hm0) ⟨76699, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum283 (mem383 Elkies28.K28Z029.datum283 hm1) ⟨76700, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum284 (mem383 Elkies28.K28Z029.datum284 hm2) ⟨76701, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146449

namespace Row146450
local instance : Fact (Nat.Prime 975901) := ⟨Elkies28.K28Z029.datum285.prime⟩
noncomputable def split : SplitData 975901 where
  t0 := Elkies28.K28Z029.datum285.translatedRoot
  t1 := Elkies28.K28Z029.datum286.translatedRoot
  t2 := Elkies28.K28Z029.datum287.translatedRoot
  exponent := Elkies28.K28Z029.datum285.exponent
  root0 := Elkies28.K28Z029.datum285.root
  root1 := Elkies28.K28Z029.datum286.root
  root2 := Elkies28.K28Z029.datum287.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146450)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76702, by decide⟩ ⟨76703, by decide⟩ ⟨76704, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146450) = [(76702, 2), (76703, 2), (76704, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum285 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum286 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum287 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum285 (mem383 Elkies28.K28Z029.datum285 hm0) ⟨76702, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum286 (mem383 Elkies28.K28Z029.datum286 hm1) ⟨76703, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum287 (mem383 Elkies28.K28Z029.datum287 hm2) ⟨76704, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146450

namespace Row146451
local instance : Fact (Nat.Prime 975941) := ⟨Elkies28.K28Z029.datum288.prime⟩
noncomputable def split : SplitData 975941 where
  t0 := Elkies28.K28Z029.datum288.translatedRoot
  t1 := Elkies28.K28Z029.datum289.translatedRoot
  t2 := Elkies28.K28Z029.datum290.translatedRoot
  exponent := Elkies28.K28Z029.datum288.exponent
  root0 := Elkies28.K28Z029.datum288.root
  root1 := Elkies28.K28Z029.datum289.root
  root2 := Elkies28.K28Z029.datum290.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146451)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76705, by decide⟩ ⟨76706, by decide⟩ ⟨76707, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146451) = [(76705, 2), (76706, 2), (76707, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum288 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum289 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum290 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum288 (mem383 Elkies28.K28Z029.datum288 hm0) ⟨76705, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum289 (mem383 Elkies28.K28Z029.datum289 hm1) ⟨76706, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum290 (mem383 Elkies28.K28Z029.datum290 hm2) ⟨76707, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146451

namespace Row146452
local instance : Fact (Nat.Prime 976091) := ⟨Elkies28.K28Z029.datum298.prime⟩
noncomputable def split : SplitData 976091 where
  t0 := Elkies28.K28Z029.datum298.translatedRoot
  t1 := Elkies28.K28Z029.datum299.translatedRoot
  t2 := Elkies28.K28Z029.datum300.translatedRoot
  exponent := Elkies28.K28Z029.datum298.exponent
  root0 := Elkies28.K28Z029.datum298.root
  root1 := Elkies28.K28Z029.datum299.root
  root2 := Elkies28.K28Z029.datum300.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146452)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76715, by decide⟩ ⟨76716, by decide⟩ ⟨76717, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146452) = [(76715, 2), (76716, 2), (76717, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum298 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum299 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum300 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum298 (mem383 Elkies28.K28Z029.datum298 hm0) ⟨76715, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum299 (mem383 Elkies28.K28Z029.datum299 hm1) ⟨76716, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum300 (mem383 Elkies28.K28Z029.datum300 hm2) ⟨76717, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146452

namespace Row146453
local instance : Fact (Nat.Prime 976177) := ⟨Elkies28.K28Z029.datum306.prime⟩
noncomputable def split : SplitData 976177 where
  t0 := Elkies28.K28Z029.datum306.translatedRoot
  t1 := Elkies28.K28Z029.datum307.translatedRoot
  t2 := Elkies28.K28Z029.datum308.translatedRoot
  exponent := Elkies28.K28Z029.datum306.exponent
  root0 := Elkies28.K28Z029.datum306.root
  root1 := Elkies28.K28Z029.datum307.root
  root2 := Elkies28.K28Z029.datum308.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146453)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76723, by decide⟩ ⟨76724, by decide⟩ ⟨76725, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146453) = [(76723, 2), (76724, 2), (76725, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum306 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum307 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum308 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum306 (mem383 Elkies28.K28Z029.datum306 hm0) ⟨76723, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum307 (mem383 Elkies28.K28Z029.datum307 hm1) ⟨76724, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum308 (mem383 Elkies28.K28Z029.datum308 hm2) ⟨76725, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146453

namespace Row146454
local instance : Fact (Nat.Prime 976193) := ⟨Elkies28.K28Z029.datum310.prime⟩
noncomputable def split : SplitData 976193 where
  t0 := Elkies28.K28Z029.datum310.translatedRoot
  t1 := Elkies28.K28Z029.datum311.translatedRoot
  t2 := Elkies28.K28Z029.datum312.translatedRoot
  exponent := Elkies28.K28Z029.datum310.exponent
  root0 := Elkies28.K28Z029.datum310.root
  root1 := Elkies28.K28Z029.datum311.root
  root2 := Elkies28.K28Z029.datum312.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146454)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76727, by decide⟩ ⟨76728, by decide⟩ ⟨76729, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146454) = [(76727, 2), (76728, 2), (76729, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum310 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum311 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum312 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum310 (mem383 Elkies28.K28Z029.datum310 hm0) ⟨76727, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum311 (mem383 Elkies28.K28Z029.datum311 hm1) ⟨76728, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum312 (mem383 Elkies28.K28Z029.datum312 hm2) ⟨76729, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146454

namespace Row146455
local instance : Fact (Nat.Prime 976211) := ⟨Elkies28.K28Z029.datum313.prime⟩
noncomputable def split : SplitData 976211 where
  t0 := Elkies28.K28Z029.datum313.translatedRoot
  t1 := Elkies28.K28Z029.datum314.translatedRoot
  t2 := Elkies28.K28Z029.datum315.translatedRoot
  exponent := Elkies28.K28Z029.datum313.exponent
  root0 := Elkies28.K28Z029.datum313.root
  root1 := Elkies28.K28Z029.datum314.root
  root2 := Elkies28.K28Z029.datum315.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146455)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76730, by decide⟩ ⟨76731, by decide⟩ ⟨76732, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146455) = [(76730, 2), (76731, 2), (76732, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum313 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum314 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum315 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum313 (mem383 Elkies28.K28Z029.datum313 hm0) ⟨76730, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum314 (mem383 Elkies28.K28Z029.datum314 hm1) ⟨76731, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum315 (mem383 Elkies28.K28Z029.datum315 hm2) ⟨76732, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146455

namespace Row146456
local instance : Fact (Nat.Prime 976301) := ⟨Elkies28.K28Z029.datum317.prime⟩
noncomputable def split : SplitData 976301 where
  t0 := Elkies28.K28Z029.datum317.translatedRoot
  t1 := Elkies28.K28Z029.datum318.translatedRoot
  t2 := Elkies28.K28Z029.datum319.translatedRoot
  exponent := Elkies28.K28Z029.datum317.exponent
  root0 := Elkies28.K28Z029.datum317.root
  root1 := Elkies28.K28Z029.datum318.root
  root2 := Elkies28.K28Z029.datum319.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146456)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76734, by decide⟩ ⟨76735, by decide⟩ ⟨76736, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146456) = [(76734, 2), (76735, 2), (76736, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum317 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum318 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum319 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum317 (mem383 Elkies28.K28Z029.datum317 hm0) ⟨76734, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum318 (mem383 Elkies28.K28Z029.datum318 hm1) ⟨76735, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum319 (mem383 Elkies28.K28Z029.datum319 hm2) ⟨76736, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146456

namespace Row146457
local instance : Fact (Nat.Prime 976369) := ⟨Elkies28.K28Z029.datum322.prime⟩
noncomputable def split : SplitData 976369 where
  t0 := Elkies28.K28Z029.datum322.translatedRoot
  t1 := Elkies28.K28Z029.datum323.translatedRoot
  t2 := Elkies28.K28Z029.datum324.translatedRoot
  exponent := Elkies28.K28Z029.datum322.exponent
  root0 := Elkies28.K28Z029.datum322.root
  root1 := Elkies28.K28Z029.datum323.root
  root2 := Elkies28.K28Z029.datum324.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146457)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76739, by decide⟩ ⟨76740, by decide⟩ ⟨76741, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146457) = [(76739, 2), (76740, 2), (76741, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum322 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum323 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum324 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum322 (mem383 Elkies28.K28Z029.datum322 hm0) ⟨76739, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum323 (mem383 Elkies28.K28Z029.datum323 hm1) ⟨76740, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum324 (mem383 Elkies28.K28Z029.datum324 hm2) ⟨76741, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146457

namespace Row146458
local instance : Fact (Nat.Prime 976453) := ⟨Elkies28.K28Z029.datum328.prime⟩
noncomputable def split : SplitData 976453 where
  t0 := Elkies28.K28Z029.datum328.translatedRoot
  t1 := Elkies28.K28Z029.datum329.translatedRoot
  t2 := Elkies28.K28Z029.datum330.translatedRoot
  exponent := Elkies28.K28Z029.datum328.exponent
  root0 := Elkies28.K28Z029.datum328.root
  root1 := Elkies28.K28Z029.datum329.root
  root2 := Elkies28.K28Z029.datum330.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146458)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76745, by decide⟩ ⟨76746, by decide⟩ ⟨76747, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146458) = [(76745, 2), (76746, 2), (76747, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum328 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum329 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum330 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum328 (mem383 Elkies28.K28Z029.datum328 hm0) ⟨76745, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum329 (mem383 Elkies28.K28Z029.datum329 hm1) ⟨76746, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum330 (mem383 Elkies28.K28Z029.datum330 hm2) ⟨76747, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146458

namespace Row146459
local instance : Fact (Nat.Prime 976501) := ⟨Elkies28.K28Z029.datum334.prime⟩
noncomputable def split : SplitData 976501 where
  t0 := Elkies28.K28Z029.datum334.translatedRoot
  t1 := Elkies28.K28Z029.datum335.translatedRoot
  t2 := Elkies28.K28Z029.datum336.translatedRoot
  exponent := Elkies28.K28Z029.datum334.exponent
  root0 := Elkies28.K28Z029.datum334.root
  root1 := Elkies28.K28Z029.datum335.root
  root2 := Elkies28.K28Z029.datum336.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146459)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76751, by decide⟩ ⟨76752, by decide⟩ ⟨76753, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146459) = [(76751, 2), (76752, 2), (76753, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum334 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum335 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum336 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum334 (mem383 Elkies28.K28Z029.datum334 hm0) ⟨76751, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum335 (mem383 Elkies28.K28Z029.datum335 hm1) ⟨76752, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum336 (mem383 Elkies28.K28Z029.datum336 hm2) ⟨76753, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146459

namespace Row146460
local instance : Fact (Nat.Prime 976637) := ⟨Elkies28.K28Z029.datum340.prime⟩
noncomputable def split : SplitData 976637 where
  t0 := Elkies28.K28Z029.datum340.translatedRoot
  t1 := Elkies28.K28Z029.datum341.translatedRoot
  t2 := Elkies28.K28Z029.datum342.translatedRoot
  exponent := Elkies28.K28Z029.datum340.exponent
  root0 := Elkies28.K28Z029.datum340.root
  root1 := Elkies28.K28Z029.datum341.root
  root2 := Elkies28.K28Z029.datum342.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146460)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76757, by decide⟩ ⟨76758, by decide⟩ ⟨76759, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146460) = [(76757, 2), (76758, 2), (76759, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum340 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum341 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum342 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum340 (mem383 Elkies28.K28Z029.datum340 hm0) ⟨76757, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum341 (mem383 Elkies28.K28Z029.datum341 hm1) ⟨76758, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum342 (mem383 Elkies28.K28Z029.datum342 hm2) ⟨76759, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146460

namespace Row146461
local instance : Fact (Nat.Prime 976669) := ⟨Elkies28.K28Z029.datum344.prime⟩
noncomputable def split : SplitData 976669 where
  t0 := Elkies28.K28Z029.datum344.translatedRoot
  t1 := Elkies28.K28Z029.datum345.translatedRoot
  t2 := Elkies28.K28Z029.datum346.translatedRoot
  exponent := Elkies28.K28Z029.datum344.exponent
  root0 := Elkies28.K28Z029.datum344.root
  root1 := Elkies28.K28Z029.datum345.root
  root2 := Elkies28.K28Z029.datum346.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146461)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76761, by decide⟩ ⟨76762, by decide⟩ ⟨76763, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146461) = [(76761, 2), (76762, 2), (76763, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum344 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum345 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum346 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum344 (mem383 Elkies28.K28Z029.datum344 hm0) ⟨76761, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum345 (mem383 Elkies28.K28Z029.datum345 hm1) ⟨76762, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum346 (mem383 Elkies28.K28Z029.datum346 hm2) ⟨76763, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146461

namespace Row146462
local instance : Fact (Nat.Prime 976699) := ⟨Elkies28.K28Z029.datum347.prime⟩
noncomputable def split : SplitData 976699 where
  t0 := Elkies28.K28Z029.datum347.translatedRoot
  t1 := Elkies28.K28Z029.datum348.translatedRoot
  t2 := Elkies28.K28Z029.datum349.translatedRoot
  exponent := Elkies28.K28Z029.datum347.exponent
  root0 := Elkies28.K28Z029.datum347.root
  root1 := Elkies28.K28Z029.datum348.root
  root2 := Elkies28.K28Z029.datum349.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146462)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76764, by decide⟩ ⟨76765, by decide⟩ ⟨76766, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146462) = [(76764, 2), (76765, 2), (76766, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum347 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum348 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum349 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum347 (mem383 Elkies28.K28Z029.datum347 hm0) ⟨76764, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum348 (mem383 Elkies28.K28Z029.datum348 hm1) ⟨76765, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum349 (mem383 Elkies28.K28Z029.datum349 hm2) ⟨76766, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146462

namespace Row146463
local instance : Fact (Nat.Prime 976951) := ⟨Elkies28.K28Z029.datum358.prime⟩
noncomputable def split : SplitData 976951 where
  t0 := Elkies28.K28Z029.datum358.translatedRoot
  t1 := Elkies28.K28Z029.datum359.translatedRoot
  t2 := Elkies28.K28Z029.datum360.translatedRoot
  exponent := Elkies28.K28Z029.datum358.exponent
  root0 := Elkies28.K28Z029.datum358.root
  root1 := Elkies28.K28Z029.datum359.root
  root2 := Elkies28.K28Z029.datum360.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146463)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76775, by decide⟩ ⟨76776, by decide⟩ ⟨76777, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146463) = [(76775, 2), (76776, 2), (76777, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum358 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum359 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum360 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum358 (mem383 Elkies28.K28Z029.datum358 hm0) ⟨76775, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum359 (mem383 Elkies28.K28Z029.datum359 hm1) ⟨76776, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum360 (mem383 Elkies28.K28Z029.datum360 hm2) ⟨76777, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146463

namespace Row146464
local instance : Fact (Nat.Prime 977021) := ⟨Elkies28.K28Z029.datum363.prime⟩
noncomputable def split : SplitData 977021 where
  t0 := Elkies28.K28Z029.datum363.translatedRoot
  t1 := Elkies28.K28Z029.datum364.translatedRoot
  t2 := Elkies28.K28Z029.datum365.translatedRoot
  exponent := Elkies28.K28Z029.datum363.exponent
  root0 := Elkies28.K28Z029.datum363.root
  root1 := Elkies28.K28Z029.datum364.root
  root2 := Elkies28.K28Z029.datum365.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146464)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76780, by decide⟩ ⟨76781, by decide⟩ ⟨76782, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146464) = [(76780, 2), (76781, 2), (76782, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum363 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum364 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum365 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum363 (mem383 Elkies28.K28Z029.datum363 hm0) ⟨76780, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum364 (mem383 Elkies28.K28Z029.datum364 hm1) ⟨76781, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum365 (mem383 Elkies28.K28Z029.datum365 hm2) ⟨76782, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146464

namespace Row146465
local instance : Fact (Nat.Prime 977069) := ⟨Elkies28.K28Z029.datum368.prime⟩
noncomputable def split : SplitData 977069 where
  t0 := Elkies28.K28Z029.datum368.translatedRoot
  t1 := Elkies28.K28Z029.datum369.translatedRoot
  t2 := Elkies28.K28Z029.datum370.translatedRoot
  exponent := Elkies28.K28Z029.datum368.exponent
  root0 := Elkies28.K28Z029.datum368.root
  root1 := Elkies28.K28Z029.datum369.root
  root2 := Elkies28.K28Z029.datum370.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146465)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76785, by decide⟩ ⟨76786, by decide⟩ ⟨76787, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146465) = [(76785, 2), (76786, 2), (76787, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum368 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum369 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum370 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum368 (mem383 Elkies28.K28Z029.datum368 hm0) ⟨76785, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum369 (mem383 Elkies28.K28Z029.datum369 hm1) ⟨76786, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum370 (mem383 Elkies28.K28Z029.datum370 hm2) ⟨76787, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146465

namespace Row146466
local instance : Fact (Nat.Prime 977087) := ⟨Elkies28.K28Z029.datum371.prime⟩
noncomputable def split : SplitData 977087 where
  t0 := Elkies28.K28Z029.datum371.translatedRoot
  t1 := Elkies28.K28Z029.datum372.translatedRoot
  t2 := Elkies28.K28Z029.datum373.translatedRoot
  exponent := Elkies28.K28Z029.datum371.exponent
  root0 := Elkies28.K28Z029.datum371.root
  root1 := Elkies28.K28Z029.datum372.root
  root2 := Elkies28.K28Z029.datum373.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146466)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76788, by decide⟩ ⟨76789, by decide⟩ ⟨76790, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146466) = [(76788, 2), (76789, 2), (76790, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum371 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum372 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum373 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum371 (mem383 Elkies28.K28Z029.datum371 hm0) ⟨76788, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum372 (mem383 Elkies28.K28Z029.datum372 hm1) ⟨76789, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum373 (mem383 Elkies28.K28Z029.datum373 hm2) ⟨76790, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146466

namespace Row146467
local instance : Fact (Nat.Prime 977191) := ⟨Elkies28.K28Z029.datum376.prime⟩
noncomputable def split : SplitData 977191 where
  t0 := Elkies28.K28Z029.datum376.translatedRoot
  t1 := Elkies28.K28Z029.datum377.translatedRoot
  t2 := Elkies28.K28Z029.datum378.translatedRoot
  exponent := Elkies28.K28Z029.datum376.exponent
  root0 := Elkies28.K28Z029.datum376.root
  root1 := Elkies28.K28Z029.datum377.root
  root2 := Elkies28.K28Z029.datum378.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146467)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76793, by decide⟩ ⟨76794, by decide⟩ ⟨76795, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146467) = [(76793, 2), (76794, 2), (76795, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum376 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum377 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum378 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum376 (mem383 Elkies28.K28Z029.datum376 hm0) ⟨76793, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum377 (mem383 Elkies28.K28Z029.datum377 hm1) ⟨76794, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum378 (mem383 Elkies28.K28Z029.datum378 hm2) ⟨76795, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146467

namespace Row146468
local instance : Fact (Nat.Prime 977351) := ⟨Elkies28.K28Z029.datum384.prime⟩
noncomputable def split : SplitData 977351 where
  t0 := Elkies28.K28Z029.datum384.translatedRoot
  t1 := Elkies28.K28Z029.datum385.translatedRoot
  t2 := Elkies28.K28Z029.datum386.translatedRoot
  exponent := Elkies28.K28Z029.datum384.exponent
  root0 := Elkies28.K28Z029.datum384.root
  root1 := Elkies28.K28Z029.datum385.root
  root2 := Elkies28.K28Z029.datum386.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146468)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76801, by decide⟩ ⟨76802, by decide⟩ ⟨76803, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146468) = [(76801, 2), (76802, 2), (76803, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum384 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum385 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum386 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum384 (mem384 Elkies28.K28Z029.datum384 hm0) ⟨76801, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum385 (mem384 Elkies28.K28Z029.datum385 hm1) ⟨76802, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum386 (mem384 Elkies28.K28Z029.datum386 hm2) ⟨76803, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146468

namespace Row146469
local instance : Fact (Nat.Prime 977411) := ⟨Elkies28.K28Z029.datum390.prime⟩
noncomputable def split : SplitData 977411 where
  t0 := Elkies28.K28Z029.datum390.translatedRoot
  t1 := Elkies28.K28Z029.datum391.translatedRoot
  t2 := Elkies28.K28Z029.datum392.translatedRoot
  exponent := Elkies28.K28Z029.datum390.exponent
  root0 := Elkies28.K28Z029.datum390.root
  root1 := Elkies28.K28Z029.datum391.root
  root2 := Elkies28.K28Z029.datum392.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146469)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76807, by decide⟩ ⟨76808, by decide⟩ ⟨76809, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146469) = [(76807, 2), (76808, 2), (76809, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum390 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum391 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum392 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum390 (mem384 Elkies28.K28Z029.datum390 hm0) ⟨76807, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum391 (mem384 Elkies28.K28Z029.datum391 hm1) ⟨76808, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum392 (mem384 Elkies28.K28Z029.datum392 hm2) ⟨76809, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146469

namespace Row146470
local instance : Fact (Nat.Prime 977413) := ⟨Elkies28.K28Z029.datum393.prime⟩
noncomputable def split : SplitData 977413 where
  t0 := Elkies28.K28Z029.datum393.translatedRoot
  t1 := Elkies28.K28Z029.datum394.translatedRoot
  t2 := Elkies28.K28Z029.datum395.translatedRoot
  exponent := Elkies28.K28Z029.datum393.exponent
  root0 := Elkies28.K28Z029.datum393.root
  root1 := Elkies28.K28Z029.datum394.root
  root2 := Elkies28.K28Z029.datum395.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146470)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76810, by decide⟩ ⟨76811, by decide⟩ ⟨76812, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146470) = [(76810, 2), (76811, 2), (76812, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum393 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum394 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum395 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum393 (mem384 Elkies28.K28Z029.datum393 hm0) ⟨76810, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum394 (mem384 Elkies28.K28Z029.datum394 hm1) ⟨76811, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum395 (mem384 Elkies28.K28Z029.datum395 hm2) ⟨76812, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146470

namespace Row146471
local instance : Fact (Nat.Prime 977507) := ⟨Elkies28.K28Z029.datum398.prime⟩
noncomputable def split : SplitData 977507 where
  t0 := Elkies28.K28Z029.datum398.translatedRoot
  t1 := Elkies28.K28Z029.datum399.translatedRoot
  t2 := Elkies28.K28Z029.datum400.translatedRoot
  exponent := Elkies28.K28Z029.datum398.exponent
  root0 := Elkies28.K28Z029.datum398.root
  root1 := Elkies28.K28Z029.datum399.root
  root2 := Elkies28.K28Z029.datum400.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146471)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76815, by decide⟩ ⟨76816, by decide⟩ ⟨76817, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146471) = [(76815, 2), (76816, 2), (76817, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum398 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum399 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum400 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum398 (mem384 Elkies28.K28Z029.datum398 hm0) ⟨76815, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum399 (mem384 Elkies28.K28Z029.datum399 hm1) ⟨76816, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum400 (mem384 Elkies28.K28Z029.datum400 hm2) ⟨76817, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146471

namespace Row146472
local instance : Fact (Nat.Prime 977513) := ⟨Elkies28.K28Z029.datum401.prime⟩
noncomputable def split : SplitData 977513 where
  t0 := Elkies28.K28Z029.datum401.translatedRoot
  t1 := Elkies28.K28Z029.datum402.translatedRoot
  t2 := Elkies28.K28Z029.datum403.translatedRoot
  exponent := Elkies28.K28Z029.datum401.exponent
  root0 := Elkies28.K28Z029.datum401.root
  root1 := Elkies28.K28Z029.datum402.root
  root2 := Elkies28.K28Z029.datum403.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146472)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76818, by decide⟩ ⟨76819, by decide⟩ ⟨76820, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146472) = [(76818, 2), (76819, 2), (76820, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum401 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum402 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum403 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum401 (mem384 Elkies28.K28Z029.datum401 hm0) ⟨76818, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum402 (mem384 Elkies28.K28Z029.datum402 hm1) ⟨76819, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum403 (mem384 Elkies28.K28Z029.datum403 hm2) ⟨76820, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146472

namespace Row146473
local instance : Fact (Nat.Prime 977567) := ⟨Elkies28.K28Z029.datum405.prime⟩
noncomputable def split : SplitData 977567 where
  t0 := Elkies28.K28Z029.datum405.translatedRoot
  t1 := Elkies28.K28Z029.datum406.translatedRoot
  t2 := Elkies28.K28Z029.datum407.translatedRoot
  exponent := Elkies28.K28Z029.datum405.exponent
  root0 := Elkies28.K28Z029.datum405.root
  root1 := Elkies28.K28Z029.datum406.root
  root2 := Elkies28.K28Z029.datum407.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146473)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76822, by decide⟩ ⟨76823, by decide⟩ ⟨76824, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146473) = [(76822, 2), (76823, 2), (76824, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum405 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum406 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum407 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum405 (mem384 Elkies28.K28Z029.datum405 hm0) ⟨76822, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum406 (mem384 Elkies28.K28Z029.datum406 hm1) ⟨76823, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum407 (mem384 Elkies28.K28Z029.datum407 hm2) ⟨76824, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146473

namespace Row146474
local instance : Fact (Nat.Prime 977593) := ⟨Elkies28.K28Z029.datum408.prime⟩
noncomputable def split : SplitData 977593 where
  t0 := Elkies28.K28Z029.datum408.translatedRoot
  t1 := Elkies28.K28Z029.datum409.translatedRoot
  t2 := Elkies28.K28Z029.datum410.translatedRoot
  exponent := Elkies28.K28Z029.datum408.exponent
  root0 := Elkies28.K28Z029.datum408.root
  root1 := Elkies28.K28Z029.datum409.root
  root2 := Elkies28.K28Z029.datum410.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146474)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76825, by decide⟩ ⟨76826, by decide⟩ ⟨76827, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146474) = [(76825, 2), (76826, 2), (76827, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum408 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum409 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum410 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum408 (mem384 Elkies28.K28Z029.datum408 hm0) ⟨76825, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum409 (mem384 Elkies28.K28Z029.datum409 hm1) ⟨76826, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum410 (mem384 Elkies28.K28Z029.datum410 hm2) ⟨76827, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146474

namespace Row146475
local instance : Fact (Nat.Prime 977611) := ⟨Elkies28.K28Z029.datum411.prime⟩
noncomputable def split : SplitData 977611 where
  t0 := Elkies28.K28Z029.datum411.translatedRoot
  t1 := Elkies28.K28Z029.datum412.translatedRoot
  t2 := Elkies28.K28Z029.datum413.translatedRoot
  exponent := Elkies28.K28Z029.datum411.exponent
  root0 := Elkies28.K28Z029.datum411.root
  root1 := Elkies28.K28Z029.datum412.root
  root2 := Elkies28.K28Z029.datum413.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146475)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76828, by decide⟩ ⟨76829, by decide⟩ ⟨76830, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146475) = [(76828, 2), (76829, 2), (76830, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum411 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum412 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum413 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum411 (mem384 Elkies28.K28Z029.datum411 hm0) ⟨76828, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum412 (mem384 Elkies28.K28Z029.datum412 hm1) ⟨76829, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum413 (mem384 Elkies28.K28Z029.datum413 hm2) ⟨76830, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146475

namespace Row146476
local instance : Fact (Nat.Prime 977747) := ⟨Elkies28.K28Z029.datum418.prime⟩
noncomputable def split : SplitData 977747 where
  t0 := Elkies28.K28Z029.datum418.translatedRoot
  t1 := Elkies28.K28Z029.datum419.translatedRoot
  t2 := Elkies28.K28Z029.datum420.translatedRoot
  exponent := Elkies28.K28Z029.datum418.exponent
  root0 := Elkies28.K28Z029.datum418.root
  root1 := Elkies28.K28Z029.datum419.root
  root2 := Elkies28.K28Z029.datum420.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146476)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76835, by decide⟩ ⟨76836, by decide⟩ ⟨76837, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146476) = [(76835, 2), (76836, 2), (76837, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum418 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum419 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum420 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum418 (mem384 Elkies28.K28Z029.datum418 hm0) ⟨76835, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum419 (mem384 Elkies28.K28Z029.datum419 hm1) ⟨76836, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum420 (mem384 Elkies28.K28Z029.datum420 hm2) ⟨76837, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146476

namespace Row146477
local instance : Fact (Nat.Prime 977813) := ⟨Elkies28.K28Z029.datum424.prime⟩
noncomputable def split : SplitData 977813 where
  t0 := Elkies28.K28Z029.datum424.translatedRoot
  t1 := Elkies28.K28Z029.datum425.translatedRoot
  t2 := Elkies28.K28Z029.datum426.translatedRoot
  exponent := Elkies28.K28Z029.datum424.exponent
  root0 := Elkies28.K28Z029.datum424.root
  root1 := Elkies28.K28Z029.datum425.root
  root2 := Elkies28.K28Z029.datum426.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146477)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76841, by decide⟩ ⟨76842, by decide⟩ ⟨76843, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146477) = [(76841, 2), (76842, 2), (76843, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum424 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum425 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum426 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum424 (mem384 Elkies28.K28Z029.datum424 hm0) ⟨76841, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum425 (mem384 Elkies28.K28Z029.datum425 hm1) ⟨76842, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum426 (mem384 Elkies28.K28Z029.datum426 hm2) ⟨76843, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146477

namespace Row146478
local instance : Fact (Nat.Prime 977897) := ⟨Elkies28.K28Z029.datum431.prime⟩
noncomputable def split : SplitData 977897 where
  t0 := Elkies28.K28Z029.datum431.translatedRoot
  t1 := Elkies28.K28Z029.datum432.translatedRoot
  t2 := Elkies28.K28Z029.datum433.translatedRoot
  exponent := Elkies28.K28Z029.datum431.exponent
  root0 := Elkies28.K28Z029.datum431.root
  root1 := Elkies28.K28Z029.datum432.root
  root2 := Elkies28.K28Z029.datum433.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146478)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76848, by decide⟩ ⟨76849, by decide⟩ ⟨76850, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146478) = [(76848, 2), (76849, 2), (76850, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum431 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum432 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum433 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum431 (mem384 Elkies28.K28Z029.datum431 hm0) ⟨76848, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum432 (mem384 Elkies28.K28Z029.datum432 hm1) ⟨76849, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum433 (mem384 Elkies28.K28Z029.datum433 hm2) ⟨76850, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146478

namespace Row146479
local instance : Fact (Nat.Prime 978151) := ⟨Elkies28.K28Z029.datum443.prime⟩
noncomputable def split : SplitData 978151 where
  t0 := Elkies28.K28Z029.datum443.translatedRoot
  t1 := Elkies28.K28Z029.datum444.translatedRoot
  t2 := Elkies28.K28Z029.datum445.translatedRoot
  exponent := Elkies28.K28Z029.datum443.exponent
  root0 := Elkies28.K28Z029.datum443.root
  root1 := Elkies28.K28Z029.datum444.root
  root2 := Elkies28.K28Z029.datum445.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146479)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76860, by decide⟩ ⟨76861, by decide⟩ ⟨76862, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146479) = [(76860, 2), (76861, 2), (76862, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum443 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum444 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum445 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum443 (mem384 Elkies28.K28Z029.datum443 hm0) ⟨76860, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum444 (mem384 Elkies28.K28Z029.datum444 hm1) ⟨76861, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum445 (mem384 Elkies28.K28Z029.datum445 hm2) ⟨76862, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146479

namespace Row146480
local instance : Fact (Nat.Prime 978157) := ⟨Elkies28.K28Z029.datum446.prime⟩
noncomputable def split : SplitData 978157 where
  t0 := Elkies28.K28Z029.datum446.translatedRoot
  t1 := Elkies28.K28Z029.datum447.translatedRoot
  t2 := Elkies28.K28Z029.datum448.translatedRoot
  exponent := Elkies28.K28Z029.datum446.exponent
  root0 := Elkies28.K28Z029.datum446.root
  root1 := Elkies28.K28Z029.datum447.root
  root2 := Elkies28.K28Z029.datum448.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146480)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76863, by decide⟩ ⟨76864, by decide⟩ ⟨76865, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146480) = [(76863, 2), (76864, 2), (76865, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum446 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum447 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum448 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum446 (mem384 Elkies28.K28Z029.datum446 hm0) ⟨76863, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum447 (mem384 Elkies28.K28Z029.datum447 hm1) ⟨76864, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum448 (mem384 Elkies28.K28Z029.datum448 hm2) ⟨76865, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146480

namespace Row146481
local instance : Fact (Nat.Prime 978179) := ⟨Elkies28.K28Z029.datum449.prime⟩
noncomputable def split : SplitData 978179 where
  t0 := Elkies28.K28Z029.datum449.translatedRoot
  t1 := Elkies28.K28Z029.datum450.translatedRoot
  t2 := Elkies28.K28Z029.datum451.translatedRoot
  exponent := Elkies28.K28Z029.datum449.exponent
  root0 := Elkies28.K28Z029.datum449.root
  root1 := Elkies28.K28Z029.datum450.root
  root2 := Elkies28.K28Z029.datum451.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146481)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76866, by decide⟩ ⟨76867, by decide⟩ ⟨76868, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146481) = [(76866, 2), (76867, 2), (76868, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum449 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum450 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum451 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum449 (mem384 Elkies28.K28Z029.datum449 hm0) ⟨76866, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum450 (mem384 Elkies28.K28Z029.datum450 hm1) ⟨76867, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum451 (mem384 Elkies28.K28Z029.datum451 hm2) ⟨76868, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146481

namespace Row146482
local instance : Fact (Nat.Prime 978233) := ⟨Elkies28.K28Z029.datum456.prime⟩
noncomputable def split : SplitData 978233 where
  t0 := Elkies28.K28Z029.datum456.translatedRoot
  t1 := Elkies28.K28Z029.datum457.translatedRoot
  t2 := Elkies28.K28Z029.datum458.translatedRoot
  exponent := Elkies28.K28Z029.datum456.exponent
  root0 := Elkies28.K28Z029.datum456.root
  root1 := Elkies28.K28Z029.datum457.root
  root2 := Elkies28.K28Z029.datum458.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146482)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76873, by decide⟩ ⟨76874, by decide⟩ ⟨76875, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146482) = [(76873, 2), (76874, 2), (76875, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum456 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum457 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum458 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum456 (mem384 Elkies28.K28Z029.datum456 hm0) ⟨76873, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum457 (mem384 Elkies28.K28Z029.datum457 hm1) ⟨76874, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum458 (mem384 Elkies28.K28Z029.datum458 hm2) ⟨76875, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146482

namespace Row146483
local instance : Fact (Nat.Prime 978239) := ⟨Elkies28.K28Z029.datum459.prime⟩
noncomputable def split : SplitData 978239 where
  t0 := Elkies28.K28Z029.datum459.translatedRoot
  t1 := Elkies28.K28Z029.datum460.translatedRoot
  t2 := Elkies28.K28Z029.datum461.translatedRoot
  exponent := Elkies28.K28Z029.datum459.exponent
  root0 := Elkies28.K28Z029.datum459.root
  root1 := Elkies28.K28Z029.datum460.root
  root2 := Elkies28.K28Z029.datum461.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146483)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76876, by decide⟩ ⟨76877, by decide⟩ ⟨76878, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146483) = [(76876, 2), (76877, 2), (76878, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum459 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum460 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum461 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum459 (mem384 Elkies28.K28Z029.datum459 hm0) ⟨76876, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum460 (mem384 Elkies28.K28Z029.datum460 hm1) ⟨76877, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum461 (mem384 Elkies28.K28Z029.datum461 hm2) ⟨76878, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146483

namespace Row146484
local instance : Fact (Nat.Prime 978283) := ⟨Elkies28.K28Z029.datum464.prime⟩
noncomputable def split : SplitData 978283 where
  t0 := Elkies28.K28Z029.datum464.translatedRoot
  t1 := Elkies28.K28Z029.datum465.translatedRoot
  t2 := Elkies28.K28Z029.datum466.translatedRoot
  exponent := Elkies28.K28Z029.datum464.exponent
  root0 := Elkies28.K28Z029.datum464.root
  root1 := Elkies28.K28Z029.datum465.root
  root2 := Elkies28.K28Z029.datum466.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146484)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76881, by decide⟩ ⟨76882, by decide⟩ ⟨76883, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146484) = [(76881, 2), (76882, 2), (76883, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum464 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum465 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum466 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum464 (mem384 Elkies28.K28Z029.datum464 hm0) ⟨76881, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum465 (mem384 Elkies28.K28Z029.datum465 hm1) ⟨76882, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum466 (mem384 Elkies28.K28Z029.datum466 hm2) ⟨76883, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146484

namespace Row146485
local instance : Fact (Nat.Prime 978349) := ⟨Elkies28.K28Z029.datum470.prime⟩
noncomputable def split : SplitData 978349 where
  t0 := Elkies28.K28Z029.datum470.translatedRoot
  t1 := Elkies28.K28Z029.datum471.translatedRoot
  t2 := Elkies28.K28Z029.datum472.translatedRoot
  exponent := Elkies28.K28Z029.datum470.exponent
  root0 := Elkies28.K28Z029.datum470.root
  root1 := Elkies28.K28Z029.datum471.root
  root2 := Elkies28.K28Z029.datum472.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146485)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76887, by decide⟩ ⟨76888, by decide⟩ ⟨76889, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146485) = [(76887, 2), (76888, 2), (76889, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum470 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum471 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum472 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum470 (mem384 Elkies28.K28Z029.datum470 hm0) ⟨76887, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum471 (mem384 Elkies28.K28Z029.datum471 hm1) ⟨76888, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum472 (mem384 Elkies28.K28Z029.datum472 hm2) ⟨76889, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146485

namespace Row146486
local instance : Fact (Nat.Prime 978473) := ⟨Elkies28.K28Z029.datum480.prime⟩
noncomputable def split : SplitData 978473 where
  t0 := Elkies28.K28Z029.datum480.translatedRoot
  t1 := Elkies28.K28Z029.datum481.translatedRoot
  t2 := Elkies28.K28Z029.datum482.translatedRoot
  exponent := Elkies28.K28Z029.datum480.exponent
  root0 := Elkies28.K28Z029.datum480.root
  root1 := Elkies28.K28Z029.datum481.root
  root2 := Elkies28.K28Z029.datum482.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146486)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76897, by decide⟩ ⟨76898, by decide⟩ ⟨76899, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146486) = [(76897, 2), (76898, 2), (76899, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum480 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum481 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum482 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum480 (mem384 Elkies28.K28Z029.datum480 hm0) ⟨76897, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum481 (mem384 Elkies28.K28Z029.datum481 hm1) ⟨76898, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum482 (mem384 Elkies28.K28Z029.datum482 hm2) ⟨76899, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146486

namespace Row146487
local instance : Fact (Nat.Prime 978541) := ⟨Elkies28.K28Z029.datum487.prime⟩
noncomputable def split : SplitData 978541 where
  t0 := Elkies28.K28Z029.datum487.translatedRoot
  t1 := Elkies28.K28Z029.datum488.translatedRoot
  t2 := Elkies28.K28Z029.datum489.translatedRoot
  exponent := Elkies28.K28Z029.datum487.exponent
  root0 := Elkies28.K28Z029.datum487.root
  root1 := Elkies28.K28Z029.datum488.root
  root2 := Elkies28.K28Z029.datum489.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146487)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76904, by decide⟩ ⟨76905, by decide⟩ ⟨76906, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146487) = [(76904, 2), (76905, 2), (76906, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum487 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum488 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum489 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum487 (mem384 Elkies28.K28Z029.datum487 hm0) ⟨76904, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum488 (mem384 Elkies28.K28Z029.datum488 hm1) ⟨76905, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum489 (mem384 Elkies28.K28Z029.datum489 hm2) ⟨76906, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146487

namespace Row146488
local instance : Fact (Nat.Prime 978611) := ⟨Elkies28.K28Z029.datum491.prime⟩
noncomputable def split : SplitData 978611 where
  t0 := Elkies28.K28Z029.datum491.translatedRoot
  t1 := Elkies28.K28Z029.datum492.translatedRoot
  t2 := Elkies28.K28Z029.datum493.translatedRoot
  exponent := Elkies28.K28Z029.datum491.exponent
  root0 := Elkies28.K28Z029.datum491.root
  root1 := Elkies28.K28Z029.datum492.root
  root2 := Elkies28.K28Z029.datum493.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146488)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76908, by decide⟩ ⟨76909, by decide⟩ ⟨76910, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146488) = [(76908, 2), (76909, 2), (76910, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum491 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum492 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum493 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum491 (mem384 Elkies28.K28Z029.datum491 hm0) ⟨76908, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum492 (mem384 Elkies28.K28Z029.datum492 hm1) ⟨76909, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum493 (mem384 Elkies28.K28Z029.datum493 hm2) ⟨76910, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146488

namespace Row146489
local instance : Fact (Nat.Prime 978821) := ⟨Elkies28.K28Z029.datum499.prime⟩
noncomputable def split : SplitData 978821 where
  t0 := Elkies28.K28Z029.datum499.translatedRoot
  t1 := Elkies28.K28Z029.datum500.translatedRoot
  t2 := Elkies28.K28Z029.datum501.translatedRoot
  exponent := Elkies28.K28Z029.datum499.exponent
  root0 := Elkies28.K28Z029.datum499.root
  root1 := Elkies28.K28Z029.datum500.root
  root2 := Elkies28.K28Z029.datum501.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146489)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76916, by decide⟩ ⟨76917, by decide⟩ ⟨76918, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146489) = [(76916, 2), (76917, 2), (76918, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum499 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum500 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum501 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum499 (mem384 Elkies28.K28Z029.datum499 hm0) ⟨76916, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum500 (mem384 Elkies28.K28Z029.datum500 hm1) ⟨76917, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum501 (mem384 Elkies28.K28Z029.datum501 hm2) ⟨76918, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146489

namespace Row146490
local instance : Fact (Nat.Prime 978839) := ⟨Elkies28.K28Z029.datum502.prime⟩
noncomputable def split : SplitData 978839 where
  t0 := Elkies28.K28Z029.datum502.translatedRoot
  t1 := Elkies28.K28Z029.datum503.translatedRoot
  t2 := Elkies28.K28Z029.datum504.translatedRoot
  exponent := Elkies28.K28Z029.datum502.exponent
  root0 := Elkies28.K28Z029.datum502.root
  root1 := Elkies28.K28Z029.datum503.root
  root2 := Elkies28.K28Z029.datum504.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146490)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76919, by decide⟩ ⟨76920, by decide⟩ ⟨76921, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146490) = [(76919, 2), (76920, 2), (76921, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum502 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum503 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum504 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum502 (mem384 Elkies28.K28Z029.datum502 hm0) ⟨76919, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum503 (mem384 Elkies28.K28Z029.datum503 hm1) ⟨76920, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum504 (mem384 Elkies28.K28Z029.datum504 hm2) ⟨76921, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146490

namespace Row146491
local instance : Fact (Nat.Prime 979093) := ⟨Elkies28.K28Z029.datum515.prime⟩
noncomputable def split : SplitData 979093 where
  t0 := Elkies28.K28Z029.datum515.translatedRoot
  t1 := Elkies28.K28Z029.datum516.translatedRoot
  t2 := Elkies28.K28Z029.datum517.translatedRoot
  exponent := Elkies28.K28Z029.datum515.exponent
  root0 := Elkies28.K28Z029.datum515.root
  root1 := Elkies28.K28Z029.datum516.root
  root2 := Elkies28.K28Z029.datum517.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146491)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76932, by decide⟩ ⟨76933, by decide⟩ ⟨76934, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146491) = [(76932, 2), (76933, 2), (76934, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum515 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum516 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum517 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum515 (mem384 Elkies28.K28Z029.datum515 hm0) ⟨76932, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum516 (mem384 Elkies28.K28Z029.datum516 hm1) ⟨76933, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum517 (mem384 Elkies28.K28Z029.datum517 hm2) ⟨76934, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146491

namespace Row146492
local instance : Fact (Nat.Prime 979163) := ⟨Elkies28.K28Z029.datum520.prime⟩
noncomputable def split : SplitData 979163 where
  t0 := Elkies28.K28Z029.datum520.translatedRoot
  t1 := Elkies28.K28Z029.datum521.translatedRoot
  t2 := Elkies28.K28Z029.datum522.translatedRoot
  exponent := Elkies28.K28Z029.datum520.exponent
  root0 := Elkies28.K28Z029.datum520.root
  root1 := Elkies28.K28Z029.datum521.root
  root2 := Elkies28.K28Z029.datum522.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146492)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76937, by decide⟩ ⟨76938, by decide⟩ ⟨76939, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146492) = [(76937, 2), (76938, 2), (76939, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum520 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum521 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum522 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum520 (mem384 Elkies28.K28Z029.datum520 hm0) ⟨76937, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum521 (mem384 Elkies28.K28Z029.datum521 hm1) ⟨76938, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum522 (mem384 Elkies28.K28Z029.datum522 hm2) ⟨76939, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146492

namespace Row146493
local instance : Fact (Nat.Prime 979211) := ⟨Elkies28.K28Z029.datum528.prime⟩
noncomputable def split : SplitData 979211 where
  t0 := Elkies28.K28Z029.datum528.translatedRoot
  t1 := Elkies28.K28Z029.datum529.translatedRoot
  t2 := Elkies28.K28Z029.datum530.translatedRoot
  exponent := Elkies28.K28Z029.datum528.exponent
  root0 := Elkies28.K28Z029.datum528.root
  root1 := Elkies28.K28Z029.datum529.root
  root2 := Elkies28.K28Z029.datum530.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146493)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76945, by decide⟩ ⟨76946, by decide⟩ ⟨76947, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146493) = [(76945, 2), (76946, 2), (76947, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum528 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum529 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum530 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum528 (mem384 Elkies28.K28Z029.datum528 hm0) ⟨76945, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum529 (mem384 Elkies28.K28Z029.datum529 hm1) ⟨76946, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum530 (mem384 Elkies28.K28Z029.datum530 hm2) ⟨76947, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146493

namespace Row146494
local instance : Fact (Nat.Prime 979313) := ⟨Elkies28.K28Z029.datum535.prime⟩
noncomputable def split : SplitData 979313 where
  t0 := Elkies28.K28Z029.datum535.translatedRoot
  t1 := Elkies28.K28Z029.datum536.translatedRoot
  t2 := Elkies28.K28Z029.datum537.translatedRoot
  exponent := Elkies28.K28Z029.datum535.exponent
  root0 := Elkies28.K28Z029.datum535.root
  root1 := Elkies28.K28Z029.datum536.root
  root2 := Elkies28.K28Z029.datum537.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146494)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76952, by decide⟩ ⟨76953, by decide⟩ ⟨76954, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146494) = [(76952, 2), (76953, 2), (76954, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum535 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum536 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum537 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum535 (mem384 Elkies28.K28Z029.datum535 hm0) ⟨76952, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum536 (mem384 Elkies28.K28Z029.datum536 hm1) ⟨76953, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum537 (mem384 Elkies28.K28Z029.datum537 hm2) ⟨76954, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146494

namespace Row146495
local instance : Fact (Nat.Prime 979327) := ⟨Elkies28.K28Z029.datum538.prime⟩
noncomputable def split : SplitData 979327 where
  t0 := Elkies28.K28Z029.datum538.translatedRoot
  t1 := Elkies28.K28Z029.datum539.translatedRoot
  t2 := Elkies28.K28Z029.datum540.translatedRoot
  exponent := Elkies28.K28Z029.datum538.exponent
  root0 := Elkies28.K28Z029.datum538.root
  root1 := Elkies28.K28Z029.datum539.root
  root2 := Elkies28.K28Z029.datum540.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146495)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76955, by decide⟩ ⟨76956, by decide⟩ ⟨76957, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146495) = [(76955, 2), (76956, 2), (76957, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum538 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum539 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum540 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum538 (mem384 Elkies28.K28Z029.datum538 hm0) ⟨76955, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum539 (mem384 Elkies28.K28Z029.datum539 hm1) ⟨76956, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum540 (mem384 Elkies28.K28Z029.datum540 hm2) ⟨76957, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146495

namespace Row146496
local instance : Fact (Nat.Prime 979337) := ⟨Elkies28.K28Z029.datum542.prime⟩
noncomputable def split : SplitData 979337 where
  t0 := Elkies28.K28Z029.datum542.translatedRoot
  t1 := Elkies28.K28Z029.datum543.translatedRoot
  t2 := Elkies28.K28Z029.datum544.translatedRoot
  exponent := Elkies28.K28Z029.datum542.exponent
  root0 := Elkies28.K28Z029.datum542.root
  root1 := Elkies28.K28Z029.datum543.root
  root2 := Elkies28.K28Z029.datum544.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146496)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76959, by decide⟩ ⟨76960, by decide⟩ ⟨76961, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146496) = [(76959, 2), (76960, 2), (76961, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum542 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum543 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum544 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum542 (mem384 Elkies28.K28Z029.datum542 hm0) ⟨76959, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum543 (mem384 Elkies28.K28Z029.datum543 hm1) ⟨76960, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum544 (mem384 Elkies28.K28Z029.datum544 hm2) ⟨76961, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146496

namespace Row146497
local instance : Fact (Nat.Prime 979379) := ⟨Elkies28.K28Z029.datum549.prime⟩
noncomputable def split : SplitData 979379 where
  t0 := Elkies28.K28Z029.datum549.translatedRoot
  t1 := Elkies28.K28Z029.datum550.translatedRoot
  t2 := Elkies28.K28Z029.datum551.translatedRoot
  exponent := Elkies28.K28Z029.datum549.exponent
  root0 := Elkies28.K28Z029.datum549.root
  root1 := Elkies28.K28Z029.datum550.root
  root2 := Elkies28.K28Z029.datum551.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146497)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76966, by decide⟩ ⟨76967, by decide⟩ ⟨76968, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146497) = [(76966, 2), (76967, 2), (76968, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum549 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum550 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum551 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum549 (mem384 Elkies28.K28Z029.datum549 hm0) ⟨76966, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum550 (mem384 Elkies28.K28Z029.datum550 hm1) ⟨76967, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum551 (mem384 Elkies28.K28Z029.datum551 hm2) ⟨76968, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146497

namespace Row146498
local instance : Fact (Nat.Prime 979403) := ⟨Elkies28.K28Z029.datum552.prime⟩
noncomputable def split : SplitData 979403 where
  t0 := Elkies28.K28Z029.datum552.translatedRoot
  t1 := Elkies28.K28Z029.datum553.translatedRoot
  t2 := Elkies28.K28Z029.datum554.translatedRoot
  exponent := Elkies28.K28Z029.datum552.exponent
  root0 := Elkies28.K28Z029.datum552.root
  root1 := Elkies28.K28Z029.datum553.root
  root2 := Elkies28.K28Z029.datum554.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146498)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76969, by decide⟩ ⟨76970, by decide⟩ ⟨76971, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146498) = [(76969, 2), (76970, 2), (76971, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum552 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum553 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum554 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum552 (mem384 Elkies28.K28Z029.datum552 hm0) ⟨76969, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum553 (mem384 Elkies28.K28Z029.datum553 hm1) ⟨76970, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum554 (mem384 Elkies28.K28Z029.datum554 hm2) ⟨76971, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146498

namespace Row146499
local instance : Fact (Nat.Prime 979457) := ⟨Elkies28.K28Z029.datum556.prime⟩
noncomputable def split : SplitData 979457 where
  t0 := Elkies28.K28Z029.datum556.translatedRoot
  t1 := Elkies28.K28Z029.datum557.translatedRoot
  t2 := Elkies28.K28Z029.datum558.translatedRoot
  exponent := Elkies28.K28Z029.datum556.exponent
  root0 := Elkies28.K28Z029.datum556.root
  root1 := Elkies28.K28Z029.datum557.root
  root2 := Elkies28.K28Z029.datum558.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146499)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76973, by decide⟩ ⟨76974, by decide⟩ ⟨76975, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146499) = [(76973, 2), (76974, 2), (76975, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum556 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum557 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum558 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum556 (mem384 Elkies28.K28Z029.datum556 hm0) ⟨76973, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum557 (mem384 Elkies28.K28Z029.datum557 hm1) ⟨76974, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum558 (mem384 Elkies28.K28Z029.datum558 hm2) ⟨76975, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146499

namespace Row146500
local instance : Fact (Nat.Prime 979519) := ⟨Elkies28.K28Z029.datum561.prime⟩
noncomputable def split : SplitData 979519 where
  t0 := Elkies28.K28Z029.datum561.translatedRoot
  t1 := Elkies28.K28Z029.datum562.translatedRoot
  t2 := Elkies28.K28Z029.datum563.translatedRoot
  exponent := Elkies28.K28Z029.datum561.exponent
  root0 := Elkies28.K28Z029.datum561.root
  root1 := Elkies28.K28Z029.datum562.root
  root2 := Elkies28.K28Z029.datum563.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146500)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76978, by decide⟩ ⟨76979, by decide⟩ ⟨76980, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146500) = [(76978, 2), (76979, 2), (76980, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum561 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum562 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum563 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum561 (mem384 Elkies28.K28Z029.datum561 hm0) ⟨76978, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum562 (mem384 Elkies28.K28Z029.datum562 hm1) ⟨76979, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum563 (mem384 Elkies28.K28Z029.datum563 hm2) ⟨76980, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146500

namespace Row146501
local instance : Fact (Nat.Prime 979709) := ⟨Elkies28.K28Z029.datum567.prime⟩
noncomputable def split : SplitData 979709 where
  t0 := Elkies28.K28Z029.datum567.translatedRoot
  t1 := Elkies28.K28Z029.datum568.translatedRoot
  t2 := Elkies28.K28Z029.datum569.translatedRoot
  exponent := Elkies28.K28Z029.datum567.exponent
  root0 := Elkies28.K28Z029.datum567.root
  root1 := Elkies28.K28Z029.datum568.root
  root2 := Elkies28.K28Z029.datum569.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146501)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76984, by decide⟩ ⟨76985, by decide⟩ ⟨76986, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146501) = [(76984, 2), (76985, 2), (76986, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum567 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum568 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum569 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum567 (mem384 Elkies28.K28Z029.datum567 hm0) ⟨76984, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum568 (mem384 Elkies28.K28Z029.datum568 hm1) ⟨76985, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum569 (mem384 Elkies28.K28Z029.datum569 hm2) ⟨76986, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146501

namespace Row146502
local instance : Fact (Nat.Prime 979807) := ⟨Elkies28.K28Z029.datum574.prime⟩
noncomputable def split : SplitData 979807 where
  t0 := Elkies28.K28Z029.datum574.translatedRoot
  t1 := Elkies28.K28Z029.datum575.translatedRoot
  t2 := Elkies28.K28Z029.datum576.translatedRoot
  exponent := Elkies28.K28Z029.datum574.exponent
  root0 := Elkies28.K28Z029.datum574.root
  root1 := Elkies28.K28Z029.datum575.root
  root2 := Elkies28.K28Z029.datum576.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146502)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76991, by decide⟩ ⟨76992, by decide⟩ ⟨76993, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146502) = [(76991, 2), (76992, 2), (76993, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum574 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum575 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum576 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum574 (mem384 Elkies28.K28Z029.datum574 hm0) ⟨76991, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum575 (mem384 Elkies28.K28Z029.datum575 hm1) ⟨76992, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum576 (mem384 Elkies28.K28Z029.datum576 hm2) ⟨76993, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146502

namespace Row146503
local instance : Fact (Nat.Prime 979889) := ⟨Elkies28.K28Z029.datum580.prime⟩
noncomputable def split : SplitData 979889 where
  t0 := Elkies28.K28Z029.datum580.translatedRoot
  t1 := Elkies28.K28Z029.datum581.translatedRoot
  t2 := Elkies28.K28Z029.datum582.translatedRoot
  exponent := Elkies28.K28Z029.datum580.exponent
  root0 := Elkies28.K28Z029.datum580.root
  root1 := Elkies28.K28Z029.datum581.root
  root2 := Elkies28.K28Z029.datum582.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146503)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76997, by decide⟩ ⟨76998, by decide⟩ ⟨76999, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146503) = [(76997, 2), (76998, 2), (76999, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum580 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum581 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum582 ∈ Elkies28.K28C384.rawData := by simp [Elkies28.K28C384.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum580 (mem384 Elkies28.K28Z029.datum580 hm0) ⟨76997, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum581 (mem384 Elkies28.K28Z029.datum581 hm1) ⟨76998, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum582 (mem384 Elkies28.K28Z029.datum582 hm2) ⟨76999, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146503

namespace Row146504
local instance : Fact (Nat.Prime 979969) := ⟨Elkies28.K28Z029.datum585.prime⟩
noncomputable def split : SplitData 979969 where
  t0 := Elkies28.K28Z029.datum585.translatedRoot
  t1 := Elkies28.K28Z029.datum586.translatedRoot
  t2 := Elkies28.K28Z029.datum587.translatedRoot
  exponent := Elkies28.K28Z029.datum585.exponent
  root0 := Elkies28.K28Z029.datum585.root
  root1 := Elkies28.K28Z029.datum586.root
  root2 := Elkies28.K28Z029.datum587.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146504)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77002, by decide⟩ ⟨77003, by decide⟩ ⟨77004, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146504) = [(77002, 2), (77003, 2), (77004, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum585 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum586 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum587 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum585 (mem385 Elkies28.K28Z029.datum585 hm0) ⟨77002, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum586 (mem385 Elkies28.K28Z029.datum586 hm1) ⟨77003, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum587 (mem385 Elkies28.K28Z029.datum587 hm2) ⟨77004, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146504

namespace Row146505
local instance : Fact (Nat.Prime 980047) := ⟨Elkies28.K28Z029.datum589.prime⟩
noncomputable def split : SplitData 980047 where
  t0 := Elkies28.K28Z029.datum589.translatedRoot
  t1 := Elkies28.K28Z029.datum590.translatedRoot
  t2 := Elkies28.K28Z029.datum591.translatedRoot
  exponent := Elkies28.K28Z029.datum589.exponent
  root0 := Elkies28.K28Z029.datum589.root
  root1 := Elkies28.K28Z029.datum590.root
  root2 := Elkies28.K28Z029.datum591.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146505)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77006, by decide⟩ ⟨77007, by decide⟩ ⟨77008, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146505) = [(77006, 2), (77007, 2), (77008, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum589 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum590 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum591 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum589 (mem385 Elkies28.K28Z029.datum589 hm0) ⟨77006, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum590 (mem385 Elkies28.K28Z029.datum590 hm1) ⟨77007, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum591 (mem385 Elkies28.K28Z029.datum591 hm2) ⟨77008, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146505

namespace Row146506
local instance : Fact (Nat.Prime 980069) := ⟨Elkies28.K28Z029.datum592.prime⟩
noncomputable def split : SplitData 980069 where
  t0 := Elkies28.K28Z029.datum592.translatedRoot
  t1 := Elkies28.K28Z029.datum593.translatedRoot
  t2 := Elkies28.K28Z029.datum594.translatedRoot
  exponent := Elkies28.K28Z029.datum592.exponent
  root0 := Elkies28.K28Z029.datum592.root
  root1 := Elkies28.K28Z029.datum593.root
  root2 := Elkies28.K28Z029.datum594.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146506)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77009, by decide⟩ ⟨77010, by decide⟩ ⟨77011, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146506) = [(77009, 2), (77010, 2), (77011, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum592 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum593 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum594 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum592 (mem385 Elkies28.K28Z029.datum592 hm0) ⟨77009, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum593 (mem385 Elkies28.K28Z029.datum593 hm1) ⟨77010, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum594 (mem385 Elkies28.K28Z029.datum594 hm2) ⟨77011, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146506

namespace Row146507
local instance : Fact (Nat.Prime 980107) := ⟨Elkies28.K28Z029.datum596.prime⟩
noncomputable def split : SplitData 980107 where
  t0 := Elkies28.K28Z029.datum596.translatedRoot
  t1 := Elkies28.K28Z029.datum597.translatedRoot
  t2 := Elkies28.K28Z029.datum598.translatedRoot
  exponent := Elkies28.K28Z029.datum596.exponent
  root0 := Elkies28.K28Z029.datum596.root
  root1 := Elkies28.K28Z029.datum597.root
  root2 := Elkies28.K28Z029.datum598.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146507)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77013, by decide⟩ ⟨77014, by decide⟩ ⟨77015, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146507) = [(77013, 2), (77014, 2), (77015, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum596 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum597 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum598 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum596 (mem385 Elkies28.K28Z029.datum596 hm0) ⟨77013, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum597 (mem385 Elkies28.K28Z029.datum597 hm1) ⟨77014, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum598 (mem385 Elkies28.K28Z029.datum598 hm2) ⟨77015, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146507

namespace Row146508
local instance : Fact (Nat.Prime 980137) := ⟨Elkies28.K28Z029.datum600.prime⟩
noncomputable def split : SplitData 980137 where
  t0 := Elkies28.K28Z029.datum600.translatedRoot
  t1 := Elkies28.K28Z029.datum601.translatedRoot
  t2 := Elkies28.K28Z029.datum602.translatedRoot
  exponent := Elkies28.K28Z029.datum600.exponent
  root0 := Elkies28.K28Z029.datum600.root
  root1 := Elkies28.K28Z029.datum601.root
  root2 := Elkies28.K28Z029.datum602.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146508)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77017, by decide⟩ ⟨77018, by decide⟩ ⟨77019, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146508) = [(77017, 2), (77018, 2), (77019, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum600 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum601 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum602 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum600 (mem385 Elkies28.K28Z029.datum600 hm0) ⟨77017, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum601 (mem385 Elkies28.K28Z029.datum601 hm1) ⟨77018, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum602 (mem385 Elkies28.K28Z029.datum602 hm2) ⟨77019, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146508

namespace Row146509
local instance : Fact (Nat.Prime 980321) := ⟨Elkies28.K28Z029.datum610.prime⟩
noncomputable def split : SplitData 980321 where
  t0 := Elkies28.K28Z029.datum610.translatedRoot
  t1 := Elkies28.K28Z029.datum611.translatedRoot
  t2 := Elkies28.K28Z029.datum612.translatedRoot
  exponent := Elkies28.K28Z029.datum610.exponent
  root0 := Elkies28.K28Z029.datum610.root
  root1 := Elkies28.K28Z029.datum611.root
  root2 := Elkies28.K28Z029.datum612.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146509)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77027, by decide⟩ ⟨77028, by decide⟩ ⟨77029, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146509) = [(77027, 2), (77028, 2), (77029, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum610 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum611 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum612 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum610 (mem385 Elkies28.K28Z029.datum610 hm0) ⟨77027, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum611 (mem385 Elkies28.K28Z029.datum611 hm1) ⟨77028, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum612 (mem385 Elkies28.K28Z029.datum612 hm2) ⟨77029, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146509

namespace Row146510
local instance : Fact (Nat.Prime 980327) := ⟨Elkies28.K28Z029.datum613.prime⟩
noncomputable def split : SplitData 980327 where
  t0 := Elkies28.K28Z029.datum613.translatedRoot
  t1 := Elkies28.K28Z029.datum614.translatedRoot
  t2 := Elkies28.K28Z029.datum615.translatedRoot
  exponent := Elkies28.K28Z029.datum613.exponent
  root0 := Elkies28.K28Z029.datum613.root
  root1 := Elkies28.K28Z029.datum614.root
  root2 := Elkies28.K28Z029.datum615.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146510)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77030, by decide⟩ ⟨77031, by decide⟩ ⟨77032, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146510) = [(77030, 2), (77031, 2), (77032, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum613 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum614 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum615 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum613 (mem385 Elkies28.K28Z029.datum613 hm0) ⟨77030, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum614 (mem385 Elkies28.K28Z029.datum614 hm1) ⟨77031, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum615 (mem385 Elkies28.K28Z029.datum615 hm2) ⟨77032, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146510

namespace Row146511
local instance : Fact (Nat.Prime 980431) := ⟨Elkies28.K28Z029.datum621.prime⟩
noncomputable def split : SplitData 980431 where
  t0 := Elkies28.K28Z029.datum621.translatedRoot
  t1 := Elkies28.K28Z029.datum622.translatedRoot
  t2 := Elkies28.K28Z029.datum623.translatedRoot
  exponent := Elkies28.K28Z029.datum621.exponent
  root0 := Elkies28.K28Z029.datum621.root
  root1 := Elkies28.K28Z029.datum622.root
  root2 := Elkies28.K28Z029.datum623.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146511)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77038, by decide⟩ ⟨77039, by decide⟩ ⟨77040, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146511) = [(77038, 2), (77039, 2), (77040, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum621 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum622 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum623 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum621 (mem385 Elkies28.K28Z029.datum621 hm0) ⟨77038, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum622 (mem385 Elkies28.K28Z029.datum622 hm1) ⟨77039, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum623 (mem385 Elkies28.K28Z029.datum623 hm2) ⟨77040, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146511

namespace Row146512
local instance : Fact (Nat.Prime 980459) := ⟨Elkies28.K28Z029.datum625.prime⟩
noncomputable def split : SplitData 980459 where
  t0 := Elkies28.K28Z029.datum625.translatedRoot
  t1 := Elkies28.K28Z029.datum626.translatedRoot
  t2 := Elkies28.K28Z029.datum627.translatedRoot
  exponent := Elkies28.K28Z029.datum625.exponent
  root0 := Elkies28.K28Z029.datum625.root
  root1 := Elkies28.K28Z029.datum626.root
  root2 := Elkies28.K28Z029.datum627.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146512)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77042, by decide⟩ ⟨77043, by decide⟩ ⟨77044, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146512) = [(77042, 2), (77043, 2), (77044, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum625 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum626 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum627 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum625 (mem385 Elkies28.K28Z029.datum625 hm0) ⟨77042, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum626 (mem385 Elkies28.K28Z029.datum626 hm1) ⟨77043, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum627 (mem385 Elkies28.K28Z029.datum627 hm2) ⟨77044, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146512

namespace Row146513
local instance : Fact (Nat.Prime 980503) := ⟨Elkies28.K28Z029.datum630.prime⟩
noncomputable def split : SplitData 980503 where
  t0 := Elkies28.K28Z029.datum630.translatedRoot
  t1 := Elkies28.K28Z029.datum631.translatedRoot
  t2 := Elkies28.K28Z029.datum632.translatedRoot
  exponent := Elkies28.K28Z029.datum630.exponent
  root0 := Elkies28.K28Z029.datum630.root
  root1 := Elkies28.K28Z029.datum631.root
  root2 := Elkies28.K28Z029.datum632.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146513)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77047, by decide⟩ ⟨77048, by decide⟩ ⟨77049, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146513) = [(77047, 2), (77048, 2), (77049, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum630 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum631 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum632 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum630 (mem385 Elkies28.K28Z029.datum630 hm0) ⟨77047, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum631 (mem385 Elkies28.K28Z029.datum631 hm1) ⟨77048, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum632 (mem385 Elkies28.K28Z029.datum632 hm2) ⟨77049, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146513

namespace Row146514
local instance : Fact (Nat.Prime 980549) := ⟨Elkies28.K28Z029.datum633.prime⟩
noncomputable def split : SplitData 980549 where
  t0 := Elkies28.K28Z029.datum633.translatedRoot
  t1 := Elkies28.K28Z029.datum634.translatedRoot
  t2 := Elkies28.K28Z029.datum635.translatedRoot
  exponent := Elkies28.K28Z029.datum633.exponent
  root0 := Elkies28.K28Z029.datum633.root
  root1 := Elkies28.K28Z029.datum634.root
  root2 := Elkies28.K28Z029.datum635.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146514)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77050, by decide⟩ ⟨77051, by decide⟩ ⟨77052, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146514) = [(77050, 2), (77051, 2), (77052, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum633 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum634 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum635 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum633 (mem385 Elkies28.K28Z029.datum633 hm0) ⟨77050, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum634 (mem385 Elkies28.K28Z029.datum634 hm1) ⟨77051, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum635 (mem385 Elkies28.K28Z029.datum635 hm2) ⟨77052, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146514

namespace Row146515
local instance : Fact (Nat.Prime 980599) := ⟨Elkies28.K28Z029.datum641.prime⟩
noncomputable def split : SplitData 980599 where
  t0 := Elkies28.K28Z029.datum641.translatedRoot
  t1 := Elkies28.K28Z029.datum642.translatedRoot
  t2 := Elkies28.K28Z029.datum643.translatedRoot
  exponent := Elkies28.K28Z029.datum641.exponent
  root0 := Elkies28.K28Z029.datum641.root
  root1 := Elkies28.K28Z029.datum642.root
  root2 := Elkies28.K28Z029.datum643.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146515)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77058, by decide⟩ ⟨77059, by decide⟩ ⟨77060, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146515) = [(77058, 2), (77059, 2), (77060, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum641 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum642 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum643 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum641 (mem385 Elkies28.K28Z029.datum641 hm0) ⟨77058, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum642 (mem385 Elkies28.K28Z029.datum642 hm1) ⟨77059, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum643 (mem385 Elkies28.K28Z029.datum643 hm2) ⟨77060, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146515

namespace Row146516
local instance : Fact (Nat.Prime 980641) := ⟨Elkies28.K28Z029.datum644.prime⟩
noncomputable def split : SplitData 980641 where
  t0 := Elkies28.K28Z029.datum644.translatedRoot
  t1 := Elkies28.K28Z029.datum645.translatedRoot
  t2 := Elkies28.K28Z029.datum646.translatedRoot
  exponent := Elkies28.K28Z029.datum644.exponent
  root0 := Elkies28.K28Z029.datum644.root
  root1 := Elkies28.K28Z029.datum645.root
  root2 := Elkies28.K28Z029.datum646.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146516)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77061, by decide⟩ ⟨77062, by decide⟩ ⟨77063, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146516) = [(77061, 2), (77062, 2), (77063, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum644 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum645 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum646 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum644 (mem385 Elkies28.K28Z029.datum644 hm0) ⟨77061, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum645 (mem385 Elkies28.K28Z029.datum645 hm1) ⟨77062, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum646 (mem385 Elkies28.K28Z029.datum646 hm2) ⟨77063, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146516

namespace Row146517
local instance : Fact (Nat.Prime 980687) := ⟨Elkies28.K28Z029.datum647.prime⟩
noncomputable def split : SplitData 980687 where
  t0 := Elkies28.K28Z029.datum647.translatedRoot
  t1 := Elkies28.K28Z029.datum648.translatedRoot
  t2 := Elkies28.K28Z029.datum649.translatedRoot
  exponent := Elkies28.K28Z029.datum647.exponent
  root0 := Elkies28.K28Z029.datum647.root
  root1 := Elkies28.K28Z029.datum648.root
  root2 := Elkies28.K28Z029.datum649.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146517)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77064, by decide⟩ ⟨77065, by decide⟩ ⟨77066, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146517) = [(77064, 2), (77065, 2), (77066, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum647 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum648 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum649 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum647 (mem385 Elkies28.K28Z029.datum647 hm0) ⟨77064, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum648 (mem385 Elkies28.K28Z029.datum648 hm1) ⟨77065, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum649 (mem385 Elkies28.K28Z029.datum649 hm2) ⟨77066, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146517

namespace Row146518
local instance : Fact (Nat.Prime 980689) := ⟨Elkies28.K28Z029.datum650.prime⟩
noncomputable def split : SplitData 980689 where
  t0 := Elkies28.K28Z029.datum650.translatedRoot
  t1 := Elkies28.K28Z029.datum651.translatedRoot
  t2 := Elkies28.K28Z029.datum652.translatedRoot
  exponent := Elkies28.K28Z029.datum650.exponent
  root0 := Elkies28.K28Z029.datum650.root
  root1 := Elkies28.K28Z029.datum651.root
  root2 := Elkies28.K28Z029.datum652.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146518)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77067, by decide⟩ ⟨77068, by decide⟩ ⟨77069, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146518) = [(77067, 2), (77068, 2), (77069, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum650 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum651 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum652 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum650 (mem385 Elkies28.K28Z029.datum650 hm0) ⟨77067, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum651 (mem385 Elkies28.K28Z029.datum651 hm1) ⟨77068, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum652 (mem385 Elkies28.K28Z029.datum652 hm2) ⟨77069, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146518

namespace Row146519
local instance : Fact (Nat.Prime 980731) := ⟨Elkies28.K28Z029.datum656.prime⟩
noncomputable def split : SplitData 980731 where
  t0 := Elkies28.K28Z029.datum656.translatedRoot
  t1 := Elkies28.K28Z029.datum657.translatedRoot
  t2 := Elkies28.K28Z029.datum658.translatedRoot
  exponent := Elkies28.K28Z029.datum656.exponent
  root0 := Elkies28.K28Z029.datum656.root
  root1 := Elkies28.K28Z029.datum657.root
  root2 := Elkies28.K28Z029.datum658.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146519)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77073, by decide⟩ ⟨77074, by decide⟩ ⟨77075, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146519) = [(77073, 2), (77074, 2), (77075, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum656 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum657 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum658 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum656 (mem385 Elkies28.K28Z029.datum656 hm0) ⟨77073, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum657 (mem385 Elkies28.K28Z029.datum657 hm1) ⟨77074, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum658 (mem385 Elkies28.K28Z029.datum658 hm2) ⟨77075, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146519

namespace Row146520
local instance : Fact (Nat.Prime 980803) := ⟨Elkies28.K28Z029.datum659.prime⟩
noncomputable def split : SplitData 980803 where
  t0 := Elkies28.K28Z029.datum659.translatedRoot
  t1 := Elkies28.K28Z029.datum660.translatedRoot
  t2 := Elkies28.K28Z029.datum661.translatedRoot
  exponent := Elkies28.K28Z029.datum659.exponent
  root0 := Elkies28.K28Z029.datum659.root
  root1 := Elkies28.K28Z029.datum660.root
  root2 := Elkies28.K28Z029.datum661.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146520)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77076, by decide⟩ ⟨77077, by decide⟩ ⟨77078, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146520) = [(77076, 2), (77077, 2), (77078, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum659 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum660 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum661 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum659 (mem385 Elkies28.K28Z029.datum659 hm0) ⟨77076, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum660 (mem385 Elkies28.K28Z029.datum660 hm1) ⟨77077, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum661 (mem385 Elkies28.K28Z029.datum661 hm2) ⟨77078, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146520

namespace Row146521
local instance : Fact (Nat.Prime 980887) := ⟨Elkies28.K28Z029.datum665.prime⟩
noncomputable def split : SplitData 980887 where
  t0 := Elkies28.K28Z029.datum665.translatedRoot
  t1 := Elkies28.K28Z029.datum666.translatedRoot
  t2 := Elkies28.K28Z029.datum667.translatedRoot
  exponent := Elkies28.K28Z029.datum665.exponent
  root0 := Elkies28.K28Z029.datum665.root
  root1 := Elkies28.K28Z029.datum666.root
  root2 := Elkies28.K28Z029.datum667.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146521)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77082, by decide⟩ ⟨77083, by decide⟩ ⟨77084, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146521) = [(77082, 2), (77083, 2), (77084, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum665 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum666 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum667 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum665 (mem385 Elkies28.K28Z029.datum665 hm0) ⟨77082, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum666 (mem385 Elkies28.K28Z029.datum666 hm1) ⟨77083, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum667 (mem385 Elkies28.K28Z029.datum667 hm2) ⟨77084, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146521

namespace Row146522
local instance : Fact (Nat.Prime 980999) := ⟨Elkies28.K28Z029.datum673.prime⟩
noncomputable def split : SplitData 980999 where
  t0 := Elkies28.K28Z029.datum673.translatedRoot
  t1 := Elkies28.K28Z029.datum674.translatedRoot
  t2 := Elkies28.K28Z029.datum675.translatedRoot
  exponent := Elkies28.K28Z029.datum673.exponent
  root0 := Elkies28.K28Z029.datum673.root
  root1 := Elkies28.K28Z029.datum674.root
  root2 := Elkies28.K28Z029.datum675.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146522)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77090, by decide⟩ ⟨77091, by decide⟩ ⟨77092, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146522) = [(77090, 2), (77091, 2), (77092, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum673 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum674 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum675 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum673 (mem385 Elkies28.K28Z029.datum673 hm0) ⟨77090, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum674 (mem385 Elkies28.K28Z029.datum674 hm1) ⟨77091, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum675 (mem385 Elkies28.K28Z029.datum675 hm2) ⟨77092, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146522

namespace Row146523
local instance : Fact (Nat.Prime 981011) := ⟨Elkies28.K28Z029.datum676.prime⟩
noncomputable def split : SplitData 981011 where
  t0 := Elkies28.K28Z029.datum676.translatedRoot
  t1 := Elkies28.K28Z029.datum677.translatedRoot
  t2 := Elkies28.K28Z029.datum678.translatedRoot
  exponent := Elkies28.K28Z029.datum676.exponent
  root0 := Elkies28.K28Z029.datum676.root
  root1 := Elkies28.K28Z029.datum677.root
  root2 := Elkies28.K28Z029.datum678.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146523)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77093, by decide⟩ ⟨77094, by decide⟩ ⟨77095, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146523) = [(77093, 2), (77094, 2), (77095, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum676 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum677 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum678 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum676 (mem385 Elkies28.K28Z029.datum676 hm0) ⟨77093, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum677 (mem385 Elkies28.K28Z029.datum677 hm1) ⟨77094, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum678 (mem385 Elkies28.K28Z029.datum678 hm2) ⟨77095, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146523

namespace Row146524
local instance : Fact (Nat.Prime 981017) := ⟨Elkies28.K28Z029.datum679.prime⟩
noncomputable def split : SplitData 981017 where
  t0 := Elkies28.K28Z029.datum679.translatedRoot
  t1 := Elkies28.K28Z029.datum680.translatedRoot
  t2 := Elkies28.K28Z029.datum681.translatedRoot
  exponent := Elkies28.K28Z029.datum679.exponent
  root0 := Elkies28.K28Z029.datum679.root
  root1 := Elkies28.K28Z029.datum680.root
  root2 := Elkies28.K28Z029.datum681.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146524)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77096, by decide⟩ ⟨77097, by decide⟩ ⟨77098, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146524) = [(77096, 2), (77097, 2), (77098, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum679 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum680 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum681 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum679 (mem385 Elkies28.K28Z029.datum679 hm0) ⟨77096, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum680 (mem385 Elkies28.K28Z029.datum680 hm1) ⟨77097, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum681 (mem385 Elkies28.K28Z029.datum681 hm2) ⟨77098, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146524

namespace Row146525
local instance : Fact (Nat.Prime 981023) := ⟨Elkies28.K28Z029.datum682.prime⟩
noncomputable def split : SplitData 981023 where
  t0 := Elkies28.K28Z029.datum682.translatedRoot
  t1 := Elkies28.K28Z029.datum683.translatedRoot
  t2 := Elkies28.K28Z029.datum684.translatedRoot
  exponent := Elkies28.K28Z029.datum682.exponent
  root0 := Elkies28.K28Z029.datum682.root
  root1 := Elkies28.K28Z029.datum683.root
  root2 := Elkies28.K28Z029.datum684.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146525)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77099, by decide⟩ ⟨77100, by decide⟩ ⟨77101, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146525) = [(77099, 2), (77100, 2), (77101, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum682 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum683 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum684 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum682 (mem385 Elkies28.K28Z029.datum682 hm0) ⟨77099, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum683 (mem385 Elkies28.K28Z029.datum683 hm1) ⟨77100, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum684 (mem385 Elkies28.K28Z029.datum684 hm2) ⟨77101, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146525

namespace Row146526
local instance : Fact (Nat.Prime 981037) := ⟨Elkies28.K28Z029.datum685.prime⟩
noncomputable def split : SplitData 981037 where
  t0 := Elkies28.K28Z029.datum685.translatedRoot
  t1 := Elkies28.K28Z029.datum686.translatedRoot
  t2 := Elkies28.K28Z029.datum687.translatedRoot
  exponent := Elkies28.K28Z029.datum685.exponent
  root0 := Elkies28.K28Z029.datum685.root
  root1 := Elkies28.K28Z029.datum686.root
  root2 := Elkies28.K28Z029.datum687.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146526)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77102, by decide⟩ ⟨77103, by decide⟩ ⟨77104, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146526) = [(77102, 2), (77103, 2), (77104, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum685 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum686 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum687 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum685 (mem385 Elkies28.K28Z029.datum685 hm0) ⟨77102, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum686 (mem385 Elkies28.K28Z029.datum686 hm1) ⟨77103, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum687 (mem385 Elkies28.K28Z029.datum687 hm2) ⟨77104, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146526

namespace Row146527
local instance : Fact (Nat.Prime 981187) := ⟨Elkies28.K28Z029.datum693.prime⟩
noncomputable def split : SplitData 981187 where
  t0 := Elkies28.K28Z029.datum693.translatedRoot
  t1 := Elkies28.K28Z029.datum694.translatedRoot
  t2 := Elkies28.K28Z029.datum695.translatedRoot
  exponent := Elkies28.K28Z029.datum693.exponent
  root0 := Elkies28.K28Z029.datum693.root
  root1 := Elkies28.K28Z029.datum694.root
  root2 := Elkies28.K28Z029.datum695.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146527)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77110, by decide⟩ ⟨77111, by decide⟩ ⟨77112, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146527) = [(77110, 2), (77111, 2), (77112, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum693 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum694 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum695 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum693 (mem385 Elkies28.K28Z029.datum693 hm0) ⟨77110, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum694 (mem385 Elkies28.K28Z029.datum694 hm1) ⟨77111, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum695 (mem385 Elkies28.K28Z029.datum695 hm2) ⟨77112, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146527

namespace Row146528
local instance : Fact (Nat.Prime 981199) := ⟨Elkies28.K28Z029.datum696.prime⟩
noncomputable def split : SplitData 981199 where
  t0 := Elkies28.K28Z029.datum696.translatedRoot
  t1 := Elkies28.K28Z029.datum697.translatedRoot
  t2 := Elkies28.K28Z029.datum698.translatedRoot
  exponent := Elkies28.K28Z029.datum696.exponent
  root0 := Elkies28.K28Z029.datum696.root
  root1 := Elkies28.K28Z029.datum697.root
  root2 := Elkies28.K28Z029.datum698.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146528)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77113, by decide⟩ ⟨77114, by decide⟩ ⟨77115, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146528) = [(77113, 2), (77114, 2), (77115, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum696 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum697 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum698 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum696 (mem385 Elkies28.K28Z029.datum696 hm0) ⟨77113, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum697 (mem385 Elkies28.K28Z029.datum697 hm1) ⟨77114, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum698 (mem385 Elkies28.K28Z029.datum698 hm2) ⟨77115, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146528

namespace Row146529
local instance : Fact (Nat.Prime 981209) := ⟨Elkies28.K28Z029.datum699.prime⟩
noncomputable def split : SplitData 981209 where
  t0 := Elkies28.K28Z029.datum699.translatedRoot
  t1 := Elkies28.K28Z029.datum700.translatedRoot
  t2 := Elkies28.K28Z029.datum701.translatedRoot
  exponent := Elkies28.K28Z029.datum699.exponent
  root0 := Elkies28.K28Z029.datum699.root
  root1 := Elkies28.K28Z029.datum700.root
  root2 := Elkies28.K28Z029.datum701.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146529)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77116, by decide⟩ ⟨77117, by decide⟩ ⟨77118, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146529) = [(77116, 2), (77117, 2), (77118, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum699 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum700 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum701 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum699 (mem385 Elkies28.K28Z029.datum699 hm0) ⟨77116, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum700 (mem385 Elkies28.K28Z029.datum700 hm1) ⟨77117, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum701 (mem385 Elkies28.K28Z029.datum701 hm2) ⟨77118, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146529

namespace Row146530
local instance : Fact (Nat.Prime 981283) := ⟨Elkies28.K28Z029.datum704.prime⟩
noncomputable def split : SplitData 981283 where
  t0 := Elkies28.K28Z029.datum704.translatedRoot
  t1 := Elkies28.K28Z029.datum705.translatedRoot
  t2 := Elkies28.K28Z029.datum706.translatedRoot
  exponent := Elkies28.K28Z029.datum704.exponent
  root0 := Elkies28.K28Z029.datum704.root
  root1 := Elkies28.K28Z029.datum705.root
  root2 := Elkies28.K28Z029.datum706.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146530)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77121, by decide⟩ ⟨77122, by decide⟩ ⟨77123, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146530) = [(77121, 2), (77122, 2), (77123, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum704 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum705 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum706 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum704 (mem385 Elkies28.K28Z029.datum704 hm0) ⟨77121, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum705 (mem385 Elkies28.K28Z029.datum705 hm1) ⟨77122, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum706 (mem385 Elkies28.K28Z029.datum706 hm2) ⟨77123, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146530

namespace Row146531
local instance : Fact (Nat.Prime 981287) := ⟨Elkies28.K28Z029.datum707.prime⟩
noncomputable def split : SplitData 981287 where
  t0 := Elkies28.K28Z029.datum707.translatedRoot
  t1 := Elkies28.K28Z029.datum708.translatedRoot
  t2 := Elkies28.K28Z029.datum709.translatedRoot
  exponent := Elkies28.K28Z029.datum707.exponent
  root0 := Elkies28.K28Z029.datum707.root
  root1 := Elkies28.K28Z029.datum708.root
  root2 := Elkies28.K28Z029.datum709.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146531)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77124, by decide⟩ ⟨77125, by decide⟩ ⟨77126, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146531) = [(77124, 2), (77125, 2), (77126, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum707 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum708 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum709 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum707 (mem385 Elkies28.K28Z029.datum707 hm0) ⟨77124, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum708 (mem385 Elkies28.K28Z029.datum708 hm1) ⟨77125, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum709 (mem385 Elkies28.K28Z029.datum709 hm2) ⟨77126, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146531

namespace Row146532
local instance : Fact (Nat.Prime 981289) := ⟨Elkies28.K28Z029.datum710.prime⟩
noncomputable def split : SplitData 981289 where
  t0 := Elkies28.K28Z029.datum710.translatedRoot
  t1 := Elkies28.K28Z029.datum711.translatedRoot
  t2 := Elkies28.K28Z029.datum712.translatedRoot
  exponent := Elkies28.K28Z029.datum710.exponent
  root0 := Elkies28.K28Z029.datum710.root
  root1 := Elkies28.K28Z029.datum711.root
  root2 := Elkies28.K28Z029.datum712.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146532)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77127, by decide⟩ ⟨77128, by decide⟩ ⟨77129, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146532) = [(77127, 2), (77128, 2), (77129, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum710 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum711 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum712 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum710 (mem385 Elkies28.K28Z029.datum710 hm0) ⟨77127, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum711 (mem385 Elkies28.K28Z029.datum711 hm1) ⟨77128, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum712 (mem385 Elkies28.K28Z029.datum712 hm2) ⟨77129, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146532

namespace Row146533
local instance : Fact (Nat.Prime 981311) := ⟨Elkies28.K28Z029.datum714.prime⟩
noncomputable def split : SplitData 981311 where
  t0 := Elkies28.K28Z029.datum714.translatedRoot
  t1 := Elkies28.K28Z029.datum715.translatedRoot
  t2 := Elkies28.K28Z029.datum716.translatedRoot
  exponent := Elkies28.K28Z029.datum714.exponent
  root0 := Elkies28.K28Z029.datum714.root
  root1 := Elkies28.K28Z029.datum715.root
  root2 := Elkies28.K28Z029.datum716.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146533)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77131, by decide⟩ ⟨77132, by decide⟩ ⟨77133, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146533) = [(77131, 2), (77132, 2), (77133, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum714 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum715 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum716 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum714 (mem385 Elkies28.K28Z029.datum714 hm0) ⟨77131, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum715 (mem385 Elkies28.K28Z029.datum715 hm1) ⟨77132, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum716 (mem385 Elkies28.K28Z029.datum716 hm2) ⟨77133, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146533

namespace Row146534
local instance : Fact (Nat.Prime 981373) := ⟨Elkies28.K28Z029.datum718.prime⟩
noncomputable def split : SplitData 981373 where
  t0 := Elkies28.K28Z029.datum718.translatedRoot
  t1 := Elkies28.K28Z029.datum719.translatedRoot
  t2 := Elkies28.K28Z029.datum720.translatedRoot
  exponent := Elkies28.K28Z029.datum718.exponent
  root0 := Elkies28.K28Z029.datum718.root
  root1 := Elkies28.K28Z029.datum719.root
  root2 := Elkies28.K28Z029.datum720.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146534)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77135, by decide⟩ ⟨77136, by decide⟩ ⟨77137, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146534) = [(77135, 2), (77136, 2), (77137, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum718 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum719 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum720 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum718 (mem385 Elkies28.K28Z029.datum718 hm0) ⟨77135, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum719 (mem385 Elkies28.K28Z029.datum719 hm1) ⟨77136, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum720 (mem385 Elkies28.K28Z029.datum720 hm2) ⟨77137, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146534

namespace Row146535
local instance : Fact (Nat.Prime 981377) := ⟨Elkies28.K28Z029.datum721.prime⟩
noncomputable def split : SplitData 981377 where
  t0 := Elkies28.K28Z029.datum721.translatedRoot
  t1 := Elkies28.K28Z029.datum722.translatedRoot
  t2 := Elkies28.K28Z029.datum723.translatedRoot
  exponent := Elkies28.K28Z029.datum721.exponent
  root0 := Elkies28.K28Z029.datum721.root
  root1 := Elkies28.K28Z029.datum722.root
  root2 := Elkies28.K28Z029.datum723.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146535)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77138, by decide⟩ ⟨77139, by decide⟩ ⟨77140, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146535) = [(77138, 2), (77139, 2), (77140, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum721 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum722 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum723 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum721 (mem385 Elkies28.K28Z029.datum721 hm0) ⟨77138, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum722 (mem385 Elkies28.K28Z029.datum722 hm1) ⟨77139, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum723 (mem385 Elkies28.K28Z029.datum723 hm2) ⟨77140, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146535

namespace Row146536
local instance : Fact (Nat.Prime 981391) := ⟨Elkies28.K28Z029.datum724.prime⟩
noncomputable def split : SplitData 981391 where
  t0 := Elkies28.K28Z029.datum724.translatedRoot
  t1 := Elkies28.K28Z029.datum725.translatedRoot
  t2 := Elkies28.K28Z029.datum726.translatedRoot
  exponent := Elkies28.K28Z029.datum724.exponent
  root0 := Elkies28.K28Z029.datum724.root
  root1 := Elkies28.K28Z029.datum725.root
  root2 := Elkies28.K28Z029.datum726.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146536)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77141, by decide⟩ ⟨77142, by decide⟩ ⟨77143, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146536) = [(77141, 2), (77142, 2), (77143, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum724 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum725 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum726 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum724 (mem385 Elkies28.K28Z029.datum724 hm0) ⟨77141, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum725 (mem385 Elkies28.K28Z029.datum725 hm1) ⟨77142, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum726 (mem385 Elkies28.K28Z029.datum726 hm2) ⟨77143, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146536

namespace Row146537
local instance : Fact (Nat.Prime 981397) := ⟨Elkies28.K28Z029.datum727.prime⟩
noncomputable def split : SplitData 981397 where
  t0 := Elkies28.K28Z029.datum727.translatedRoot
  t1 := Elkies28.K28Z029.datum728.translatedRoot
  t2 := Elkies28.K28Z029.datum729.translatedRoot
  exponent := Elkies28.K28Z029.datum727.exponent
  root0 := Elkies28.K28Z029.datum727.root
  root1 := Elkies28.K28Z029.datum728.root
  root2 := Elkies28.K28Z029.datum729.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146537)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77144, by decide⟩ ⟨77145, by decide⟩ ⟨77146, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146537) = [(77144, 2), (77145, 2), (77146, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum727 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum728 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum729 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum727 (mem385 Elkies28.K28Z029.datum727 hm0) ⟨77144, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum728 (mem385 Elkies28.K28Z029.datum728 hm1) ⟨77145, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum729 (mem385 Elkies28.K28Z029.datum729 hm2) ⟨77146, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146537

namespace Row146538
local instance : Fact (Nat.Prime 981437) := ⟨Elkies28.K28Z029.datum731.prime⟩
noncomputable def split : SplitData 981437 where
  t0 := Elkies28.K28Z029.datum731.translatedRoot
  t1 := Elkies28.K28Z029.datum732.translatedRoot
  t2 := Elkies28.K28Z029.datum733.translatedRoot
  exponent := Elkies28.K28Z029.datum731.exponent
  root0 := Elkies28.K28Z029.datum731.root
  root1 := Elkies28.K28Z029.datum732.root
  root2 := Elkies28.K28Z029.datum733.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146538)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77148, by decide⟩ ⟨77149, by decide⟩ ⟨77150, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146538) = [(77148, 2), (77149, 2), (77150, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum731 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum732 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum733 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum731 (mem385 Elkies28.K28Z029.datum731 hm0) ⟨77148, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum732 (mem385 Elkies28.K28Z029.datum732 hm1) ⟨77149, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum733 (mem385 Elkies28.K28Z029.datum733 hm2) ⟨77150, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146538

namespace Row146539
local instance : Fact (Nat.Prime 981577) := ⟨Elkies28.K28Z029.datum741.prime⟩
noncomputable def split : SplitData 981577 where
  t0 := Elkies28.K28Z029.datum741.translatedRoot
  t1 := Elkies28.K28Z029.datum742.translatedRoot
  t2 := Elkies28.K28Z029.datum743.translatedRoot
  exponent := Elkies28.K28Z029.datum741.exponent
  root0 := Elkies28.K28Z029.datum741.root
  root1 := Elkies28.K28Z029.datum742.root
  root2 := Elkies28.K28Z029.datum743.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146539)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77158, by decide⟩ ⟨77159, by decide⟩ ⟨77160, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146539) = [(77158, 2), (77159, 2), (77160, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum741 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum742 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum743 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum741 (mem385 Elkies28.K28Z029.datum741 hm0) ⟨77158, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum742 (mem385 Elkies28.K28Z029.datum742 hm1) ⟨77159, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum743 (mem385 Elkies28.K28Z029.datum743 hm2) ⟨77160, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146539

namespace Row146540
local instance : Fact (Nat.Prime 981587) := ⟨Elkies28.K28Z029.datum744.prime⟩
noncomputable def split : SplitData 981587 where
  t0 := Elkies28.K28Z029.datum744.translatedRoot
  t1 := Elkies28.K28Z029.datum745.translatedRoot
  t2 := Elkies28.K28Z029.datum746.translatedRoot
  exponent := Elkies28.K28Z029.datum744.exponent
  root0 := Elkies28.K28Z029.datum744.root
  root1 := Elkies28.K28Z029.datum745.root
  root2 := Elkies28.K28Z029.datum746.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146540)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77161, by decide⟩ ⟨77162, by decide⟩ ⟨77163, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146540) = [(77161, 2), (77162, 2), (77163, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum744 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum745 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum746 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum744 (mem385 Elkies28.K28Z029.datum744 hm0) ⟨77161, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum745 (mem385 Elkies28.K28Z029.datum745 hm1) ⟨77162, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum746 (mem385 Elkies28.K28Z029.datum746 hm2) ⟨77163, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146540

namespace Row146541
local instance : Fact (Nat.Prime 981703) := ⟨Elkies28.K28Z029.datum751.prime⟩
noncomputable def split : SplitData 981703 where
  t0 := Elkies28.K28Z029.datum751.translatedRoot
  t1 := Elkies28.K28Z029.datum752.translatedRoot
  t2 := Elkies28.K28Z029.datum753.translatedRoot
  exponent := Elkies28.K28Z029.datum751.exponent
  root0 := Elkies28.K28Z029.datum751.root
  root1 := Elkies28.K28Z029.datum752.root
  root2 := Elkies28.K28Z029.datum753.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146541)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77168, by decide⟩ ⟨77169, by decide⟩ ⟨77170, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146541) = [(77168, 2), (77169, 2), (77170, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum751 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum752 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum753 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum751 (mem385 Elkies28.K28Z029.datum751 hm0) ⟨77168, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum752 (mem385 Elkies28.K28Z029.datum752 hm1) ⟨77169, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum753 (mem385 Elkies28.K28Z029.datum753 hm2) ⟨77170, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146541

namespace Row146542
local instance : Fact (Nat.Prime 981713) := ⟨Elkies28.K28Z029.datum754.prime⟩
noncomputable def split : SplitData 981713 where
  t0 := Elkies28.K28Z029.datum754.translatedRoot
  t1 := Elkies28.K28Z029.datum755.translatedRoot
  t2 := Elkies28.K28Z029.datum756.translatedRoot
  exponent := Elkies28.K28Z029.datum754.exponent
  root0 := Elkies28.K28Z029.datum754.root
  root1 := Elkies28.K28Z029.datum755.root
  root2 := Elkies28.K28Z029.datum756.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146542)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77171, by decide⟩ ⟨77172, by decide⟩ ⟨77173, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146542) = [(77171, 2), (77172, 2), (77173, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum754 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum755 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum756 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum754 (mem385 Elkies28.K28Z029.datum754 hm0) ⟨77171, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum755 (mem385 Elkies28.K28Z029.datum755 hm1) ⟨77172, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum756 (mem385 Elkies28.K28Z029.datum756 hm2) ⟨77173, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146542

namespace Row146543
local instance : Fact (Nat.Prime 981797) := ⟨Elkies28.K28Z029.datum758.prime⟩
noncomputable def split : SplitData 981797 where
  t0 := Elkies28.K28Z029.datum758.translatedRoot
  t1 := Elkies28.K28Z029.datum759.translatedRoot
  t2 := Elkies28.K28Z029.datum760.translatedRoot
  exponent := Elkies28.K28Z029.datum758.exponent
  root0 := Elkies28.K28Z029.datum758.root
  root1 := Elkies28.K28Z029.datum759.root
  root2 := Elkies28.K28Z029.datum760.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146543)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77175, by decide⟩ ⟨77176, by decide⟩ ⟨77177, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146543) = [(77175, 2), (77176, 2), (77177, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum758 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum759 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum760 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum758 (mem385 Elkies28.K28Z029.datum758 hm0) ⟨77175, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum759 (mem385 Elkies28.K28Z029.datum759 hm1) ⟨77176, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum760 (mem385 Elkies28.K28Z029.datum760 hm2) ⟨77177, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146543

namespace Row146544
local instance : Fact (Nat.Prime 981811) := ⟨Elkies28.K28Z029.datum761.prime⟩
noncomputable def split : SplitData 981811 where
  t0 := Elkies28.K28Z029.datum761.translatedRoot
  t1 := Elkies28.K28Z029.datum762.translatedRoot
  t2 := Elkies28.K28Z029.datum763.translatedRoot
  exponent := Elkies28.K28Z029.datum761.exponent
  root0 := Elkies28.K28Z029.datum761.root
  root1 := Elkies28.K28Z029.datum762.root
  root2 := Elkies28.K28Z029.datum763.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146544)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77178, by decide⟩ ⟨77179, by decide⟩ ⟨77180, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146544) = [(77178, 2), (77179, 2), (77180, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum761 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum762 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum763 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum761 (mem385 Elkies28.K28Z029.datum761 hm0) ⟨77178, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum762 (mem385 Elkies28.K28Z029.datum762 hm1) ⟨77179, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum763 (mem385 Elkies28.K28Z029.datum763 hm2) ⟨77180, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146544

namespace Row146545
local instance : Fact (Nat.Prime 981913) := ⟨Elkies28.K28Z029.datum766.prime⟩
noncomputable def split : SplitData 981913 where
  t0 := Elkies28.K28Z029.datum766.translatedRoot
  t1 := Elkies28.K28Z029.datum767.translatedRoot
  t2 := Elkies28.K28Z029.datum768.translatedRoot
  exponent := Elkies28.K28Z029.datum766.exponent
  root0 := Elkies28.K28Z029.datum766.root
  root1 := Elkies28.K28Z029.datum767.root
  root2 := Elkies28.K28Z029.datum768.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146545)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77183, by decide⟩ ⟨77184, by decide⟩ ⟨77185, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146545) = [(77183, 2), (77184, 2), (77185, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum766 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum767 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum768 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum766 (mem385 Elkies28.K28Z029.datum766 hm0) ⟨77183, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum767 (mem385 Elkies28.K28Z029.datum767 hm1) ⟨77184, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum768 (mem385 Elkies28.K28Z029.datum768 hm2) ⟨77185, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146545

namespace Row146546
local instance : Fact (Nat.Prime 982057) := ⟨Elkies28.K28Z029.datum776.prime⟩
noncomputable def split : SplitData 982057 where
  t0 := Elkies28.K28Z029.datum776.translatedRoot
  t1 := Elkies28.K28Z029.datum777.translatedRoot
  t2 := Elkies28.K28Z029.datum778.translatedRoot
  exponent := Elkies28.K28Z029.datum776.exponent
  root0 := Elkies28.K28Z029.datum776.root
  root1 := Elkies28.K28Z029.datum777.root
  root2 := Elkies28.K28Z029.datum778.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146546)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77193, by decide⟩ ⟨77194, by decide⟩ ⟨77195, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146546) = [(77193, 2), (77194, 2), (77195, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum776 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum777 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum778 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum776 (mem385 Elkies28.K28Z029.datum776 hm0) ⟨77193, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum777 (mem385 Elkies28.K28Z029.datum777 hm1) ⟨77194, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum778 (mem385 Elkies28.K28Z029.datum778 hm2) ⟨77195, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146546

namespace Row146547
local instance : Fact (Nat.Prime 982061) := ⟨Elkies28.K28Z029.datum779.prime⟩
noncomputable def split : SplitData 982061 where
  t0 := Elkies28.K28Z029.datum779.translatedRoot
  t1 := Elkies28.K28Z029.datum780.translatedRoot
  t2 := Elkies28.K28Z029.datum781.translatedRoot
  exponent := Elkies28.K28Z029.datum779.exponent
  root0 := Elkies28.K28Z029.datum779.root
  root1 := Elkies28.K28Z029.datum780.root
  root2 := Elkies28.K28Z029.datum781.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146547)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77196, by decide⟩ ⟨77197, by decide⟩ ⟨77198, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146547) = [(77196, 2), (77197, 2), (77198, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum779 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum780 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum781 ∈ Elkies28.K28C385.rawData := by simp [Elkies28.K28C385.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum779 (mem385 Elkies28.K28Z029.datum779 hm0) ⟨77196, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum780 (mem385 Elkies28.K28Z029.datum780 hm1) ⟨77197, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum781 (mem385 Elkies28.K28Z029.datum781 hm2) ⟨77198, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146547

def part000 : List (Fin 149155) := [rowFin 146448, rowFin 146449, rowFin 146450, rowFin 146451, rowFin 146452, rowFin 146453, rowFin 146454, rowFin 146455, rowFin 146456, rowFin 146457]

def part001 : List (Fin 149155) := [rowFin 146458, rowFin 146459, rowFin 146460, rowFin 146461, rowFin 146462, rowFin 146463, rowFin 146464, rowFin 146465, rowFin 146466, rowFin 146467]

def part002 : List (Fin 149155) := [rowFin 146468, rowFin 146469, rowFin 146470, rowFin 146471, rowFin 146472, rowFin 146473, rowFin 146474, rowFin 146475, rowFin 146476, rowFin 146477]

def part003 : List (Fin 149155) := [rowFin 146478, rowFin 146479, rowFin 146480, rowFin 146481, rowFin 146482, rowFin 146483, rowFin 146484, rowFin 146485, rowFin 146486, rowFin 146487]

def part004 : List (Fin 149155) := [rowFin 146488, rowFin 146489, rowFin 146490, rowFin 146491, rowFin 146492, rowFin 146493, rowFin 146494, rowFin 146495, rowFin 146496, rowFin 146497]

def part005 : List (Fin 149155) := [rowFin 146498, rowFin 146499, rowFin 146500, rowFin 146501, rowFin 146502, rowFin 146503, rowFin 146504, rowFin 146505, rowFin 146506, rowFin 146507]

def part006 : List (Fin 149155) := [rowFin 146508, rowFin 146509, rowFin 146510, rowFin 146511, rowFin 146512, rowFin 146513, rowFin 146514, rowFin 146515, rowFin 146516, rowFin 146517]

def part007 : List (Fin 149155) := [rowFin 146518, rowFin 146519, rowFin 146520, rowFin 146521, rowFin 146522, rowFin 146523, rowFin 146524, rowFin 146525, rowFin 146526, rowFin 146527]

def part008 : List (Fin 149155) := [rowFin 146528, rowFin 146529, rowFin 146530, rowFin 146531, rowFin 146532, rowFin 146533, rowFin 146534, rowFin 146535, rowFin 146536, rowFin 146537]

def part009 : List (Fin 149155) := [rowFin 146538, rowFin 146539, rowFin 146540, rowFin 146541, rowFin 146542, rowFin 146543, rowFin 146544, rowFin 146545, rowFin 146546, rowFin 146547]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146448.done (And.intro Row146449.done (And.intro Row146450.done (And.intro Row146451.done (And.intro Row146452.done (And.intro Row146453.done (And.intro Row146454.done (And.intro Row146455.done (And.intro Row146456.done (Row146457.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146458.done (And.intro Row146459.done (And.intro Row146460.done (And.intro Row146461.done (And.intro Row146462.done (And.intro Row146463.done (And.intro Row146464.done (And.intro Row146465.done (And.intro Row146466.done (Row146467.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146468.done (And.intro Row146469.done (And.intro Row146470.done (And.intro Row146471.done (And.intro Row146472.done (And.intro Row146473.done (And.intro Row146474.done (And.intro Row146475.done (And.intro Row146476.done (Row146477.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146478.done (And.intro Row146479.done (And.intro Row146480.done (And.intro Row146481.done (And.intro Row146482.done (And.intro Row146483.done (And.intro Row146484.done (And.intro Row146485.done (And.intro Row146486.done (Row146487.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146488.done (And.intro Row146489.done (And.intro Row146490.done (And.intro Row146491.done (And.intro Row146492.done (And.intro Row146493.done (And.intro Row146494.done (And.intro Row146495.done (And.intro Row146496.done (Row146497.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146498.done (And.intro Row146499.done (And.intro Row146500.done (And.intro Row146501.done (And.intro Row146502.done (And.intro Row146503.done (And.intro Row146504.done (And.intro Row146505.done (And.intro Row146506.done (Row146507.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146508.done (And.intro Row146509.done (And.intro Row146510.done (And.intro Row146511.done (And.intro Row146512.done (And.intro Row146513.done (And.intro Row146514.done (And.intro Row146515.done (And.intro Row146516.done (Row146517.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146518.done (And.intro Row146519.done (And.intro Row146520.done (And.intro Row146521.done (And.intro Row146522.done (And.intro Row146523.done (And.intro Row146524.done (And.intro Row146525.done (And.intro Row146526.done (Row146527.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146528.done (And.intro Row146529.done (And.intro Row146530.done (And.intro Row146531.done (And.intro Row146532.done (And.intro Row146533.done (And.intro Row146534.done (And.intro Row146535.done (And.intro Row146536.done (Row146537.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146538.done (And.intro Row146539.done (And.intro Row146540.done (And.intro Row146541.done (And.intro Row146542.done (And.intro Row146543.done (And.intro Row146544.done (And.intro Row146545.done (And.intro Row146546.done (Row146547.done)))))))))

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
end Elkies28.ScalarShards.G129
