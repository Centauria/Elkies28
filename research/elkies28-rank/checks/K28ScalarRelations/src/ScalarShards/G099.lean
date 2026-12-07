import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Z011
import roots.K28Z012

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G099
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem294 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C294.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N004.rawData,
    Elkies28.K28T00N036.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr h)))))))))))))

private lemma mem295 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C295.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N004.rawData,
    Elkies28.K28T00N036.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr h))))))))))))

private lemma mem296 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C296.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N004.rawData,
    Elkies28.K28T00N037.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))))))))))))))

private lemma mem297 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C297.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N004.rawData,
    Elkies28.K28T00N037.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))

namespace Row143448
local instance : Fact (Nat.Prime 733651) := ⟨Elkies28.K28Z011.datum437.prime⟩
noncomputable def split : SplitData 733651 where
  t0 := Elkies28.K28Z011.datum437.translatedRoot
  t1 := Elkies28.K28Z011.datum438.translatedRoot
  t2 := Elkies28.K28Z011.datum439.translatedRoot
  exponent := Elkies28.K28Z011.datum437.exponent
  root0 := Elkies28.K28Z011.datum437.root
  root1 := Elkies28.K28Z011.datum438.root
  root2 := Elkies28.K28Z011.datum439.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143448)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58854, by decide⟩ ⟨58855, by decide⟩ ⟨58856, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143448) = [(58854, 2), (58855, 2), (58856, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum437 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum438 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum439 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum437 (mem294 Elkies28.K28Z011.datum437 hm0) ⟨58854, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum438 (mem294 Elkies28.K28Z011.datum438 hm1) ⟨58855, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum439 (mem294 Elkies28.K28Z011.datum439 hm2) ⟨58856, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143448

namespace Row143449
local instance : Fact (Nat.Prime 733823) := ⟨Elkies28.K28Z011.datum449.prime⟩
noncomputable def split : SplitData 733823 where
  t0 := Elkies28.K28Z011.datum449.translatedRoot
  t1 := Elkies28.K28Z011.datum450.translatedRoot
  t2 := Elkies28.K28Z011.datum451.translatedRoot
  exponent := Elkies28.K28Z011.datum449.exponent
  root0 := Elkies28.K28Z011.datum449.root
  root1 := Elkies28.K28Z011.datum450.root
  root2 := Elkies28.K28Z011.datum451.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143449)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58866, by decide⟩ ⟨58867, by decide⟩ ⟨58868, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143449) = [(58866, 2), (58867, 2), (58868, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum449 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum450 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum451 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum449 (mem294 Elkies28.K28Z011.datum449 hm0) ⟨58866, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum450 (mem294 Elkies28.K28Z011.datum450 hm1) ⟨58867, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum451 (mem294 Elkies28.K28Z011.datum451 hm2) ⟨58868, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143449

namespace Row143450
local instance : Fact (Nat.Prime 733841) := ⟨Elkies28.K28Z011.datum452.prime⟩
noncomputable def split : SplitData 733841 where
  t0 := Elkies28.K28Z011.datum452.translatedRoot
  t1 := Elkies28.K28Z011.datum453.translatedRoot
  t2 := Elkies28.K28Z011.datum454.translatedRoot
  exponent := Elkies28.K28Z011.datum452.exponent
  root0 := Elkies28.K28Z011.datum452.root
  root1 := Elkies28.K28Z011.datum453.root
  root2 := Elkies28.K28Z011.datum454.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143450)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58869, by decide⟩ ⟨58870, by decide⟩ ⟨58871, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143450) = [(58869, 2), (58870, 2), (58871, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum452 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum453 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum454 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum452 (mem294 Elkies28.K28Z011.datum452 hm0) ⟨58869, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum453 (mem294 Elkies28.K28Z011.datum453 hm1) ⟨58870, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum454 (mem294 Elkies28.K28Z011.datum454 hm2) ⟨58871, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143450

namespace Row143451
local instance : Fact (Nat.Prime 734003) := ⟨Elkies28.K28Z011.datum462.prime⟩
noncomputable def split : SplitData 734003 where
  t0 := Elkies28.K28Z011.datum462.translatedRoot
  t1 := Elkies28.K28Z011.datum463.translatedRoot
  t2 := Elkies28.K28Z011.datum464.translatedRoot
  exponent := Elkies28.K28Z011.datum462.exponent
  root0 := Elkies28.K28Z011.datum462.root
  root1 := Elkies28.K28Z011.datum463.root
  root2 := Elkies28.K28Z011.datum464.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143451)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58879, by decide⟩ ⟨58880, by decide⟩ ⟨58881, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143451) = [(58879, 2), (58880, 2), (58881, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum462 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum463 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum464 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum462 (mem294 Elkies28.K28Z011.datum462 hm0) ⟨58879, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum463 (mem294 Elkies28.K28Z011.datum463 hm1) ⟨58880, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum464 (mem294 Elkies28.K28Z011.datum464 hm2) ⟨58881, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143451

namespace Row143452
local instance : Fact (Nat.Prime 734057) := ⟨Elkies28.K28Z011.datum468.prime⟩
noncomputable def split : SplitData 734057 where
  t0 := Elkies28.K28Z011.datum468.translatedRoot
  t1 := Elkies28.K28Z011.datum469.translatedRoot
  t2 := Elkies28.K28Z011.datum470.translatedRoot
  exponent := Elkies28.K28Z011.datum468.exponent
  root0 := Elkies28.K28Z011.datum468.root
  root1 := Elkies28.K28Z011.datum469.root
  root2 := Elkies28.K28Z011.datum470.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143452)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58885, by decide⟩ ⟨58886, by decide⟩ ⟨58887, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143452) = [(58885, 2), (58886, 2), (58887, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum468 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum469 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum470 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum468 (mem294 Elkies28.K28Z011.datum468 hm0) ⟨58885, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum469 (mem294 Elkies28.K28Z011.datum469 hm1) ⟨58886, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum470 (mem294 Elkies28.K28Z011.datum470 hm2) ⟨58887, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143452

namespace Row143453
local instance : Fact (Nat.Prime 734177) := ⟨Elkies28.K28Z011.datum475.prime⟩
noncomputable def split : SplitData 734177 where
  t0 := Elkies28.K28Z011.datum475.translatedRoot
  t1 := Elkies28.K28Z011.datum476.translatedRoot
  t2 := Elkies28.K28Z011.datum477.translatedRoot
  exponent := Elkies28.K28Z011.datum475.exponent
  root0 := Elkies28.K28Z011.datum475.root
  root1 := Elkies28.K28Z011.datum476.root
  root2 := Elkies28.K28Z011.datum477.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143453)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58892, by decide⟩ ⟨58893, by decide⟩ ⟨58894, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143453) = [(58892, 2), (58893, 2), (58894, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum475 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum476 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum477 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum475 (mem294 Elkies28.K28Z011.datum475 hm0) ⟨58892, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum476 (mem294 Elkies28.K28Z011.datum476 hm1) ⟨58893, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum477 (mem294 Elkies28.K28Z011.datum477 hm2) ⟨58894, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143453

namespace Row143454
local instance : Fact (Nat.Prime 734221) := ⟨Elkies28.K28Z011.datum481.prime⟩
noncomputable def split : SplitData 734221 where
  t0 := Elkies28.K28Z011.datum481.translatedRoot
  t1 := Elkies28.K28Z011.datum482.translatedRoot
  t2 := Elkies28.K28Z011.datum483.translatedRoot
  exponent := Elkies28.K28Z011.datum481.exponent
  root0 := Elkies28.K28Z011.datum481.root
  root1 := Elkies28.K28Z011.datum482.root
  root2 := Elkies28.K28Z011.datum483.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143454)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58898, by decide⟩ ⟨58899, by decide⟩ ⟨58900, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143454) = [(58898, 2), (58899, 2), (58900, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum481 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum482 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum483 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum481 (mem294 Elkies28.K28Z011.datum481 hm0) ⟨58898, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum482 (mem294 Elkies28.K28Z011.datum482 hm1) ⟨58899, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum483 (mem294 Elkies28.K28Z011.datum483 hm2) ⟨58900, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143454

namespace Row143455
local instance : Fact (Nat.Prime 734273) := ⟨Elkies28.K28Z011.datum485.prime⟩
noncomputable def split : SplitData 734273 where
  t0 := Elkies28.K28Z011.datum485.translatedRoot
  t1 := Elkies28.K28Z011.datum486.translatedRoot
  t2 := Elkies28.K28Z011.datum487.translatedRoot
  exponent := Elkies28.K28Z011.datum485.exponent
  root0 := Elkies28.K28Z011.datum485.root
  root1 := Elkies28.K28Z011.datum486.root
  root2 := Elkies28.K28Z011.datum487.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143455)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58902, by decide⟩ ⟨58903, by decide⟩ ⟨58904, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143455) = [(58902, 2), (58903, 2), (58904, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum485 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum486 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum487 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum485 (mem294 Elkies28.K28Z011.datum485 hm0) ⟨58902, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum486 (mem294 Elkies28.K28Z011.datum486 hm1) ⟨58903, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum487 (mem294 Elkies28.K28Z011.datum487 hm2) ⟨58904, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143455

namespace Row143456
local instance : Fact (Nat.Prime 734291) := ⟨Elkies28.K28Z011.datum488.prime⟩
noncomputable def split : SplitData 734291 where
  t0 := Elkies28.K28Z011.datum488.translatedRoot
  t1 := Elkies28.K28Z011.datum489.translatedRoot
  t2 := Elkies28.K28Z011.datum490.translatedRoot
  exponent := Elkies28.K28Z011.datum488.exponent
  root0 := Elkies28.K28Z011.datum488.root
  root1 := Elkies28.K28Z011.datum489.root
  root2 := Elkies28.K28Z011.datum490.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143456)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58905, by decide⟩ ⟨58906, by decide⟩ ⟨58907, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143456) = [(58905, 2), (58906, 2), (58907, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum488 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum489 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum490 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum488 (mem294 Elkies28.K28Z011.datum488 hm0) ⟨58905, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum489 (mem294 Elkies28.K28Z011.datum489 hm1) ⟨58906, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum490 (mem294 Elkies28.K28Z011.datum490 hm2) ⟨58907, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143456

namespace Row143457
local instance : Fact (Nat.Prime 734303) := ⟨Elkies28.K28Z011.datum491.prime⟩
noncomputable def split : SplitData 734303 where
  t0 := Elkies28.K28Z011.datum491.translatedRoot
  t1 := Elkies28.K28Z011.datum492.translatedRoot
  t2 := Elkies28.K28Z011.datum493.translatedRoot
  exponent := Elkies28.K28Z011.datum491.exponent
  root0 := Elkies28.K28Z011.datum491.root
  root1 := Elkies28.K28Z011.datum492.root
  root2 := Elkies28.K28Z011.datum493.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143457)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58908, by decide⟩ ⟨58909, by decide⟩ ⟨58910, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143457) = [(58908, 2), (58909, 2), (58910, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum491 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum492 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum493 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum491 (mem294 Elkies28.K28Z011.datum491 hm0) ⟨58908, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum492 (mem294 Elkies28.K28Z011.datum492 hm1) ⟨58909, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum493 (mem294 Elkies28.K28Z011.datum493 hm2) ⟨58910, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143457

namespace Row143458
local instance : Fact (Nat.Prime 734347) := ⟨Elkies28.K28Z011.datum495.prime⟩
noncomputable def split : SplitData 734347 where
  t0 := Elkies28.K28Z011.datum495.translatedRoot
  t1 := Elkies28.K28Z011.datum496.translatedRoot
  t2 := Elkies28.K28Z011.datum497.translatedRoot
  exponent := Elkies28.K28Z011.datum495.exponent
  root0 := Elkies28.K28Z011.datum495.root
  root1 := Elkies28.K28Z011.datum496.root
  root2 := Elkies28.K28Z011.datum497.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143458)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58912, by decide⟩ ⟨58913, by decide⟩ ⟨58914, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143458) = [(58912, 2), (58913, 2), (58914, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum495 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum496 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum497 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum495 (mem294 Elkies28.K28Z011.datum495 hm0) ⟨58912, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum496 (mem294 Elkies28.K28Z011.datum496 hm1) ⟨58913, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum497 (mem294 Elkies28.K28Z011.datum497 hm2) ⟨58914, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143458

namespace Row143459
local instance : Fact (Nat.Prime 734411) := ⟨Elkies28.K28Z011.datum500.prime⟩
noncomputable def split : SplitData 734411 where
  t0 := Elkies28.K28Z011.datum500.translatedRoot
  t1 := Elkies28.K28Z011.datum501.translatedRoot
  t2 := Elkies28.K28Z011.datum502.translatedRoot
  exponent := Elkies28.K28Z011.datum500.exponent
  root0 := Elkies28.K28Z011.datum500.root
  root1 := Elkies28.K28Z011.datum501.root
  root2 := Elkies28.K28Z011.datum502.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143459)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58917, by decide⟩ ⟨58918, by decide⟩ ⟨58919, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143459) = [(58917, 2), (58918, 2), (58919, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum500 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum501 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum502 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum500 (mem294 Elkies28.K28Z011.datum500 hm0) ⟨58917, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum501 (mem294 Elkies28.K28Z011.datum501 hm1) ⟨58918, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum502 (mem294 Elkies28.K28Z011.datum502 hm2) ⟨58919, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143459

namespace Row143460
local instance : Fact (Nat.Prime 734737) := ⟨Elkies28.K28Z011.datum519.prime⟩
noncomputable def split : SplitData 734737 where
  t0 := Elkies28.K28Z011.datum519.translatedRoot
  t1 := Elkies28.K28Z011.datum520.translatedRoot
  t2 := Elkies28.K28Z011.datum521.translatedRoot
  exponent := Elkies28.K28Z011.datum519.exponent
  root0 := Elkies28.K28Z011.datum519.root
  root1 := Elkies28.K28Z011.datum520.root
  root2 := Elkies28.K28Z011.datum521.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143460)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58936, by decide⟩ ⟨58937, by decide⟩ ⟨58938, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143460) = [(58936, 2), (58937, 2), (58938, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum519 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum520 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum521 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum519 (mem294 Elkies28.K28Z011.datum519 hm0) ⟨58936, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum520 (mem294 Elkies28.K28Z011.datum520 hm1) ⟨58937, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum521 (mem294 Elkies28.K28Z011.datum521 hm2) ⟨58938, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143460

namespace Row143461
local instance : Fact (Nat.Prime 734803) := ⟨Elkies28.K28Z011.datum524.prime⟩
noncomputable def split : SplitData 734803 where
  t0 := Elkies28.K28Z011.datum524.translatedRoot
  t1 := Elkies28.K28Z011.datum525.translatedRoot
  t2 := Elkies28.K28Z011.datum526.translatedRoot
  exponent := Elkies28.K28Z011.datum524.exponent
  root0 := Elkies28.K28Z011.datum524.root
  root1 := Elkies28.K28Z011.datum525.root
  root2 := Elkies28.K28Z011.datum526.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143461)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58941, by decide⟩ ⟨58942, by decide⟩ ⟨58943, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143461) = [(58941, 2), (58942, 2), (58943, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum524 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum525 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum526 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum524 (mem294 Elkies28.K28Z011.datum524 hm0) ⟨58941, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum525 (mem294 Elkies28.K28Z011.datum525 hm1) ⟨58942, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum526 (mem294 Elkies28.K28Z011.datum526 hm2) ⟨58943, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143461

namespace Row143462
local instance : Fact (Nat.Prime 734897) := ⟨Elkies28.K28Z011.datum532.prime⟩
noncomputable def split : SplitData 734897 where
  t0 := Elkies28.K28Z011.datum532.translatedRoot
  t1 := Elkies28.K28Z011.datum533.translatedRoot
  t2 := Elkies28.K28Z011.datum534.translatedRoot
  exponent := Elkies28.K28Z011.datum532.exponent
  root0 := Elkies28.K28Z011.datum532.root
  root1 := Elkies28.K28Z011.datum533.root
  root2 := Elkies28.K28Z011.datum534.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143462)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58949, by decide⟩ ⟨58950, by decide⟩ ⟨58951, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143462) = [(58949, 2), (58950, 2), (58951, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum532 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum533 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum534 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum532 (mem294 Elkies28.K28Z011.datum532 hm0) ⟨58949, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum533 (mem294 Elkies28.K28Z011.datum533 hm1) ⟨58950, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum534 (mem294 Elkies28.K28Z011.datum534 hm2) ⟨58951, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143462

namespace Row143463
local instance : Fact (Nat.Prime 734971) := ⟨Elkies28.K28Z011.datum537.prime⟩
noncomputable def split : SplitData 734971 where
  t0 := Elkies28.K28Z011.datum537.translatedRoot
  t1 := Elkies28.K28Z011.datum538.translatedRoot
  t2 := Elkies28.K28Z011.datum539.translatedRoot
  exponent := Elkies28.K28Z011.datum537.exponent
  root0 := Elkies28.K28Z011.datum537.root
  root1 := Elkies28.K28Z011.datum538.root
  root2 := Elkies28.K28Z011.datum539.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143463)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58954, by decide⟩ ⟨58955, by decide⟩ ⟨58956, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143463) = [(58954, 2), (58955, 2), (58956, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum537 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum538 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum539 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum537 (mem294 Elkies28.K28Z011.datum537 hm0) ⟨58954, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum538 (mem294 Elkies28.K28Z011.datum538 hm1) ⟨58955, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum539 (mem294 Elkies28.K28Z011.datum539 hm2) ⟨58956, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143463

namespace Row143464
local instance : Fact (Nat.Prime 735169) := ⟨Elkies28.K28Z011.datum546.prime⟩
noncomputable def split : SplitData 735169 where
  t0 := Elkies28.K28Z011.datum546.translatedRoot
  t1 := Elkies28.K28Z011.datum547.translatedRoot
  t2 := Elkies28.K28Z011.datum548.translatedRoot
  exponent := Elkies28.K28Z011.datum546.exponent
  root0 := Elkies28.K28Z011.datum546.root
  root1 := Elkies28.K28Z011.datum547.root
  root2 := Elkies28.K28Z011.datum548.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143464)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58963, by decide⟩ ⟨58964, by decide⟩ ⟨58965, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143464) = [(58963, 2), (58964, 2), (58965, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum546 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum547 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum548 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum546 (mem294 Elkies28.K28Z011.datum546 hm0) ⟨58963, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum547 (mem294 Elkies28.K28Z011.datum547 hm1) ⟨58964, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum548 (mem294 Elkies28.K28Z011.datum548 hm2) ⟨58965, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143464

namespace Row143465
local instance : Fact (Nat.Prime 735211) := ⟨Elkies28.K28Z011.datum552.prime⟩
noncomputable def split : SplitData 735211 where
  t0 := Elkies28.K28Z011.datum552.translatedRoot
  t1 := Elkies28.K28Z011.datum553.translatedRoot
  t2 := Elkies28.K28Z011.datum554.translatedRoot
  exponent := Elkies28.K28Z011.datum552.exponent
  root0 := Elkies28.K28Z011.datum552.root
  root1 := Elkies28.K28Z011.datum553.root
  root2 := Elkies28.K28Z011.datum554.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143465)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58969, by decide⟩ ⟨58970, by decide⟩ ⟨58971, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143465) = [(58969, 2), (58970, 2), (58971, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum552 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum553 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum554 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum552 (mem294 Elkies28.K28Z011.datum552 hm0) ⟨58969, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum553 (mem294 Elkies28.K28Z011.datum553 hm1) ⟨58970, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum554 (mem294 Elkies28.K28Z011.datum554 hm2) ⟨58971, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143465

namespace Row143466
local instance : Fact (Nat.Prime 735271) := ⟨Elkies28.K28Z011.datum556.prime⟩
noncomputable def split : SplitData 735271 where
  t0 := Elkies28.K28Z011.datum556.translatedRoot
  t1 := Elkies28.K28Z011.datum557.translatedRoot
  t2 := Elkies28.K28Z011.datum558.translatedRoot
  exponent := Elkies28.K28Z011.datum556.exponent
  root0 := Elkies28.K28Z011.datum556.root
  root1 := Elkies28.K28Z011.datum557.root
  root2 := Elkies28.K28Z011.datum558.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143466)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58973, by decide⟩ ⟨58974, by decide⟩ ⟨58975, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143466) = [(58973, 2), (58974, 2), (58975, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum556 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum557 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum558 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum556 (mem294 Elkies28.K28Z011.datum556 hm0) ⟨58973, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum557 (mem294 Elkies28.K28Z011.datum557 hm1) ⟨58974, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum558 (mem294 Elkies28.K28Z011.datum558 hm2) ⟨58975, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143466

namespace Row143467
local instance : Fact (Nat.Prime 735283) := ⟨Elkies28.K28Z011.datum559.prime⟩
noncomputable def split : SplitData 735283 where
  t0 := Elkies28.K28Z011.datum559.translatedRoot
  t1 := Elkies28.K28Z011.datum560.translatedRoot
  t2 := Elkies28.K28Z011.datum561.translatedRoot
  exponent := Elkies28.K28Z011.datum559.exponent
  root0 := Elkies28.K28Z011.datum559.root
  root1 := Elkies28.K28Z011.datum560.root
  root2 := Elkies28.K28Z011.datum561.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143467)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58976, by decide⟩ ⟨58977, by decide⟩ ⟨58978, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143467) = [(58976, 2), (58977, 2), (58978, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum559 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum560 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum561 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum559 (mem294 Elkies28.K28Z011.datum559 hm0) ⟨58976, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum560 (mem294 Elkies28.K28Z011.datum560 hm1) ⟨58977, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum561 (mem294 Elkies28.K28Z011.datum561 hm2) ⟨58978, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143467

namespace Row143468
local instance : Fact (Nat.Prime 735421) := ⟨Elkies28.K28Z011.datum569.prime⟩
noncomputable def split : SplitData 735421 where
  t0 := Elkies28.K28Z011.datum569.translatedRoot
  t1 := Elkies28.K28Z011.datum570.translatedRoot
  t2 := Elkies28.K28Z011.datum571.translatedRoot
  exponent := Elkies28.K28Z011.datum569.exponent
  root0 := Elkies28.K28Z011.datum569.root
  root1 := Elkies28.K28Z011.datum570.root
  root2 := Elkies28.K28Z011.datum571.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143468)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58986, by decide⟩ ⟨58987, by decide⟩ ⟨58988, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143468) = [(58986, 2), (58987, 2), (58988, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum569 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum570 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum571 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum569 (mem294 Elkies28.K28Z011.datum569 hm0) ⟨58986, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum570 (mem294 Elkies28.K28Z011.datum570 hm1) ⟨58987, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum571 (mem294 Elkies28.K28Z011.datum571 hm2) ⟨58988, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143468

namespace Row143469
local instance : Fact (Nat.Prime 735431) := ⟨Elkies28.K28Z011.datum572.prime⟩
noncomputable def split : SplitData 735431 where
  t0 := Elkies28.K28Z011.datum572.translatedRoot
  t1 := Elkies28.K28Z011.datum573.translatedRoot
  t2 := Elkies28.K28Z011.datum574.translatedRoot
  exponent := Elkies28.K28Z011.datum572.exponent
  root0 := Elkies28.K28Z011.datum572.root
  root1 := Elkies28.K28Z011.datum573.root
  root2 := Elkies28.K28Z011.datum574.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143469)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58989, by decide⟩ ⟨58990, by decide⟩ ⟨58991, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143469) = [(58989, 2), (58990, 2), (58991, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum572 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum573 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum574 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum572 (mem294 Elkies28.K28Z011.datum572 hm0) ⟨58989, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum573 (mem294 Elkies28.K28Z011.datum573 hm1) ⟨58990, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum574 (mem294 Elkies28.K28Z011.datum574 hm2) ⟨58991, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143469

namespace Row143470
local instance : Fact (Nat.Prime 735491) := ⟨Elkies28.K28Z011.datum578.prime⟩
noncomputable def split : SplitData 735491 where
  t0 := Elkies28.K28Z011.datum578.translatedRoot
  t1 := Elkies28.K28Z011.datum579.translatedRoot
  t2 := Elkies28.K28Z011.datum580.translatedRoot
  exponent := Elkies28.K28Z011.datum578.exponent
  root0 := Elkies28.K28Z011.datum578.root
  root1 := Elkies28.K28Z011.datum579.root
  root2 := Elkies28.K28Z011.datum580.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143470)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58995, by decide⟩ ⟨58996, by decide⟩ ⟨58997, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143470) = [(58995, 2), (58996, 2), (58997, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum578 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum579 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum580 ∈ Elkies28.K28C294.rawData := by simp [Elkies28.K28C294.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum578 (mem294 Elkies28.K28Z011.datum578 hm0) ⟨58995, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum579 (mem294 Elkies28.K28Z011.datum579 hm1) ⟨58996, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum580 (mem294 Elkies28.K28Z011.datum580 hm2) ⟨58997, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143470

namespace Row143471
local instance : Fact (Nat.Prime 735653) := ⟨Elkies28.K28Z011.datum585.prime⟩
noncomputable def split : SplitData 735653 where
  t0 := Elkies28.K28Z011.datum585.translatedRoot
  t1 := Elkies28.K28Z011.datum586.translatedRoot
  t2 := Elkies28.K28Z011.datum587.translatedRoot
  exponent := Elkies28.K28Z011.datum585.exponent
  root0 := Elkies28.K28Z011.datum585.root
  root1 := Elkies28.K28Z011.datum586.root
  root2 := Elkies28.K28Z011.datum587.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143471)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59002, by decide⟩ ⟨59003, by decide⟩ ⟨59004, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143471) = [(59002, 2), (59003, 2), (59004, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum585 ∈ Elkies28.K28C295.rawData := by simp [Elkies28.K28C295.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum586 ∈ Elkies28.K28C295.rawData := by simp [Elkies28.K28C295.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum587 ∈ Elkies28.K28C295.rawData := by simp [Elkies28.K28C295.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum585 (mem295 Elkies28.K28Z011.datum585 hm0) ⟨59002, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum586 (mem295 Elkies28.K28Z011.datum586 hm1) ⟨59003, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum587 (mem295 Elkies28.K28Z011.datum587 hm2) ⟨59004, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143471

namespace Row143472
local instance : Fact (Nat.Prime 735659) := ⟨Elkies28.K28Z011.datum588.prime⟩
noncomputable def split : SplitData 735659 where
  t0 := Elkies28.K28Z011.datum588.translatedRoot
  t1 := Elkies28.K28Z011.datum589.translatedRoot
  t2 := Elkies28.K28Z011.datum590.translatedRoot
  exponent := Elkies28.K28Z011.datum588.exponent
  root0 := Elkies28.K28Z011.datum588.root
  root1 := Elkies28.K28Z011.datum589.root
  root2 := Elkies28.K28Z011.datum590.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143472)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59005, by decide⟩ ⟨59006, by decide⟩ ⟨59007, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143472) = [(59005, 2), (59006, 2), (59007, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum588 ∈ Elkies28.K28C295.rawData := by simp [Elkies28.K28C295.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum589 ∈ Elkies28.K28C295.rawData := by simp [Elkies28.K28C295.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum590 ∈ Elkies28.K28C295.rawData := by simp [Elkies28.K28C295.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum588 (mem295 Elkies28.K28Z011.datum588 hm0) ⟨59005, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum589 (mem295 Elkies28.K28Z011.datum589 hm1) ⟨59006, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum590 (mem295 Elkies28.K28Z011.datum590 hm2) ⟨59007, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143472

namespace Row143473
local instance : Fact (Nat.Prime 735733) := ⟨Elkies28.K28Z011.datum594.prime⟩
noncomputable def split : SplitData 735733 where
  t0 := Elkies28.K28Z011.datum594.translatedRoot
  t1 := Elkies28.K28Z011.datum595.translatedRoot
  t2 := Elkies28.K28Z011.datum596.translatedRoot
  exponent := Elkies28.K28Z011.datum594.exponent
  root0 := Elkies28.K28Z011.datum594.root
  root1 := Elkies28.K28Z011.datum595.root
  root2 := Elkies28.K28Z011.datum596.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143473)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59011, by decide⟩ ⟨59012, by decide⟩ ⟨59013, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143473) = [(59011, 2), (59012, 2), (59013, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum594 ∈ Elkies28.K28C295.rawData := by simp [Elkies28.K28C295.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum595 ∈ Elkies28.K28C295.rawData := by simp [Elkies28.K28C295.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum596 ∈ Elkies28.K28C295.rawData := by simp [Elkies28.K28C295.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum594 (mem295 Elkies28.K28Z011.datum594 hm0) ⟨59011, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum595 (mem295 Elkies28.K28Z011.datum595 hm1) ⟨59012, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum596 (mem295 Elkies28.K28Z011.datum596 hm2) ⟨59013, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143473

namespace Row143474
local instance : Fact (Nat.Prime 735821) := ⟨Elkies28.K28Z011.datum600.prime⟩
noncomputable def split : SplitData 735821 where
  t0 := Elkies28.K28Z011.datum600.translatedRoot
  t1 := Elkies28.K28Z011.datum601.translatedRoot
  t2 := Elkies28.K28Z011.datum602.translatedRoot
  exponent := Elkies28.K28Z011.datum600.exponent
  root0 := Elkies28.K28Z011.datum600.root
  root1 := Elkies28.K28Z011.datum601.root
  root2 := Elkies28.K28Z011.datum602.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143474)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59017, by decide⟩ ⟨59018, by decide⟩ ⟨59019, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143474) = [(59017, 2), (59018, 2), (59019, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum600 ∈ Elkies28.K28C295.rawData := by simp [Elkies28.K28C295.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum601 ∈ Elkies28.K28C295.rawData := by simp [Elkies28.K28C295.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum602 ∈ Elkies28.K28C295.rawData := by simp [Elkies28.K28C295.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum600 (mem295 Elkies28.K28Z011.datum600 hm0) ⟨59017, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum601 (mem295 Elkies28.K28Z011.datum601 hm1) ⟨59018, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum602 (mem295 Elkies28.K28Z011.datum602 hm2) ⟨59019, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143474

namespace Row143475
local instance : Fact (Nat.Prime 735871) := ⟨Elkies28.K28Z011.datum605.prime⟩
noncomputable def split : SplitData 735871 where
  t0 := Elkies28.K28Z011.datum605.translatedRoot
  t1 := Elkies28.K28Z011.datum606.translatedRoot
  t2 := Elkies28.K28Z011.datum607.translatedRoot
  exponent := Elkies28.K28Z011.datum605.exponent
  root0 := Elkies28.K28Z011.datum605.root
  root1 := Elkies28.K28Z011.datum606.root
  root2 := Elkies28.K28Z011.datum607.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143475)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59022, by decide⟩ ⟨59023, by decide⟩ ⟨59024, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143475) = [(59022, 2), (59023, 2), (59024, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum605 ∈ Elkies28.K28C295.rawData := by simp [Elkies28.K28C295.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum606 ∈ Elkies28.K28C295.rawData := by simp [Elkies28.K28C295.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum607 ∈ Elkies28.K28C295.rawData := by simp [Elkies28.K28C295.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum605 (mem295 Elkies28.K28Z011.datum605 hm0) ⟨59022, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum606 (mem295 Elkies28.K28Z011.datum606 hm1) ⟨59023, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum607 (mem295 Elkies28.K28Z011.datum607 hm2) ⟨59024, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143475

namespace Row143476
local instance : Fact (Nat.Prime 735883) := ⟨Elkies28.K28Z011.datum609.prime⟩
noncomputable def split : SplitData 735883 where
  t0 := Elkies28.K28Z011.datum609.translatedRoot
  t1 := Elkies28.K28Z011.datum610.translatedRoot
  t2 := Elkies28.K28Z011.datum611.translatedRoot
  exponent := Elkies28.K28Z011.datum609.exponent
  root0 := Elkies28.K28Z011.datum609.root
  root1 := Elkies28.K28Z011.datum610.root
  root2 := Elkies28.K28Z011.datum611.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143476)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59026, by decide⟩ ⟨59027, by decide⟩ ⟨59028, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143476) = [(59026, 2), (59027, 2), (59028, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum609 ∈ Elkies28.K28C295.rawData := by simp [Elkies28.K28C295.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum610 ∈ Elkies28.K28C295.rawData := by simp [Elkies28.K28C295.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum611 ∈ Elkies28.K28C295.rawData := by simp [Elkies28.K28C295.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum609 (mem295 Elkies28.K28Z011.datum609 hm0) ⟨59026, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum610 (mem295 Elkies28.K28Z011.datum610 hm1) ⟨59027, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum611 (mem295 Elkies28.K28Z011.datum611 hm2) ⟨59028, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143476

namespace Row143477
local instance : Fact (Nat.Prime 735937) := ⟨Elkies28.K28Z011.datum614.prime⟩
noncomputable def split : SplitData 735937 where
  t0 := Elkies28.K28Z011.datum614.translatedRoot
  t1 := Elkies28.K28Z011.datum615.translatedRoot
  t2 := Elkies28.K28Z011.datum616.translatedRoot
  exponent := Elkies28.K28Z011.datum614.exponent
  root0 := Elkies28.K28Z011.datum614.root
  root1 := Elkies28.K28Z011.datum615.root
  root2 := Elkies28.K28Z011.datum616.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143477)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59031, by decide⟩ ⟨59032, by decide⟩ ⟨59033, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143477) = [(59031, 2), (59032, 2), (59033, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum614 ∈ Elkies28.K28C295.rawData := by simp [Elkies28.K28C295.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum615 ∈ Elkies28.K28C295.rawData := by simp [Elkies28.K28C295.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum616 ∈ Elkies28.K28C295.rawData := by simp [Elkies28.K28C295.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum614 (mem295 Elkies28.K28Z011.datum614 hm0) ⟨59031, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum615 (mem295 Elkies28.K28Z011.datum615 hm1) ⟨59032, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum616 (mem295 Elkies28.K28Z011.datum616 hm2) ⟨59033, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143477

namespace Row143478
local instance : Fact (Nat.Prime 736121) := ⟨Elkies28.K28Z011.datum628.prime⟩
noncomputable def split : SplitData 736121 where
  t0 := Elkies28.K28Z011.datum628.translatedRoot
  t1 := Elkies28.K28Z011.datum629.translatedRoot
  t2 := Elkies28.K28Z011.datum630.translatedRoot
  exponent := Elkies28.K28Z011.datum628.exponent
  root0 := Elkies28.K28Z011.datum628.root
  root1 := Elkies28.K28Z011.datum629.root
  root2 := Elkies28.K28Z011.datum630.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143478)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59045, by decide⟩ ⟨59046, by decide⟩ ⟨59047, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143478) = [(59045, 2), (59046, 2), (59047, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum628 ∈ Elkies28.K28C295.rawData := by simp [Elkies28.K28C295.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum629 ∈ Elkies28.K28C295.rawData := by simp [Elkies28.K28C295.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum630 ∈ Elkies28.K28C295.rawData := by simp [Elkies28.K28C295.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum628 (mem295 Elkies28.K28Z011.datum628 hm0) ⟨59045, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum629 (mem295 Elkies28.K28Z011.datum629 hm1) ⟨59046, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum630 (mem295 Elkies28.K28Z011.datum630 hm2) ⟨59047, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143478

namespace Row143479
local instance : Fact (Nat.Prime 736247) := ⟨Elkies28.K28Z011.datum633.prime⟩
noncomputable def split : SplitData 736247 where
  t0 := Elkies28.K28Z011.datum633.translatedRoot
  t1 := Elkies28.K28Z011.datum634.translatedRoot
  t2 := Elkies28.K28Z011.datum635.translatedRoot
  exponent := Elkies28.K28Z011.datum633.exponent
  root0 := Elkies28.K28Z011.datum633.root
  root1 := Elkies28.K28Z011.datum634.root
  root2 := Elkies28.K28Z011.datum635.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143479)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59050, by decide⟩ ⟨59051, by decide⟩ ⟨59052, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143479) = [(59050, 2), (59051, 2), (59052, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum633 ∈ Elkies28.K28C295.rawData := by simp [Elkies28.K28C295.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum634 ∈ Elkies28.K28C295.rawData := by simp [Elkies28.K28C295.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum635 ∈ Elkies28.K28C295.rawData := by simp [Elkies28.K28C295.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum633 (mem295 Elkies28.K28Z011.datum633 hm0) ⟨59050, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum634 (mem295 Elkies28.K28Z011.datum634 hm1) ⟨59051, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum635 (mem295 Elkies28.K28Z011.datum635 hm2) ⟨59052, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143479

namespace Row143480
local instance : Fact (Nat.Prime 736357) := ⟨Elkies28.K28Z011.datum639.prime⟩
noncomputable def split : SplitData 736357 where
  t0 := Elkies28.K28Z011.datum639.translatedRoot
  t1 := Elkies28.K28Z011.datum640.translatedRoot
  t2 := Elkies28.K28Z011.datum641.translatedRoot
  exponent := Elkies28.K28Z011.datum639.exponent
  root0 := Elkies28.K28Z011.datum639.root
  root1 := Elkies28.K28Z011.datum640.root
  root2 := Elkies28.K28Z011.datum641.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143480)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59056, by decide⟩ ⟨59057, by decide⟩ ⟨59058, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143480) = [(59056, 2), (59057, 2), (59058, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum639 ∈ Elkies28.K28C295.rawData := by simp [Elkies28.K28C295.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum640 ∈ Elkies28.K28C295.rawData := by simp [Elkies28.K28C295.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum641 ∈ Elkies28.K28C295.rawData := by simp [Elkies28.K28C295.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum639 (mem295 Elkies28.K28Z011.datum639 hm0) ⟨59056, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum640 (mem295 Elkies28.K28Z011.datum640 hm1) ⟨59057, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum641 (mem295 Elkies28.K28Z011.datum641 hm2) ⟨59058, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143480

namespace Row143481
local instance : Fact (Nat.Prime 736367) := ⟨Elkies28.K28Z011.datum642.prime⟩
noncomputable def split : SplitData 736367 where
  t0 := Elkies28.K28Z011.datum642.translatedRoot
  t1 := Elkies28.K28Z011.datum643.translatedRoot
  t2 := Elkies28.K28Z011.datum644.translatedRoot
  exponent := Elkies28.K28Z011.datum642.exponent
  root0 := Elkies28.K28Z011.datum642.root
  root1 := Elkies28.K28Z011.datum643.root
  root2 := Elkies28.K28Z011.datum644.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143481)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59059, by decide⟩ ⟨59060, by decide⟩ ⟨59061, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143481) = [(59059, 2), (59060, 2), (59061, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum642 ∈ Elkies28.K28C295.rawData := by simp [Elkies28.K28C295.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum643 ∈ Elkies28.K28C295.rawData := by simp [Elkies28.K28C295.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum644 ∈ Elkies28.K28C295.rawData := by simp [Elkies28.K28C295.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum642 (mem295 Elkies28.K28Z011.datum642 hm0) ⟨59059, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum643 (mem295 Elkies28.K28Z011.datum643 hm1) ⟨59060, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum644 (mem295 Elkies28.K28Z011.datum644 hm2) ⟨59061, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143481

namespace Row143482
local instance : Fact (Nat.Prime 736639) := ⟨Elkies28.K28Z011.datum656.prime⟩
noncomputable def split : SplitData 736639 where
  t0 := Elkies28.K28Z011.datum656.translatedRoot
  t1 := Elkies28.K28Z011.datum657.translatedRoot
  t2 := Elkies28.K28Z011.datum658.translatedRoot
  exponent := Elkies28.K28Z011.datum656.exponent
  root0 := Elkies28.K28Z011.datum656.root
  root1 := Elkies28.K28Z011.datum657.root
  root2 := Elkies28.K28Z011.datum658.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143482)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59073, by decide⟩ ⟨59074, by decide⟩ ⟨59075, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143482) = [(59073, 2), (59074, 2), (59075, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum656 ∈ Elkies28.K28C295.rawData := by simp [Elkies28.K28C295.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum657 ∈ Elkies28.K28C295.rawData := by simp [Elkies28.K28C295.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum658 ∈ Elkies28.K28C295.rawData := by simp [Elkies28.K28C295.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum656 (mem295 Elkies28.K28Z011.datum656 hm0) ⟨59073, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum657 (mem295 Elkies28.K28Z011.datum657 hm1) ⟨59074, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum658 (mem295 Elkies28.K28Z011.datum658 hm2) ⟨59075, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143482

namespace Row143483
local instance : Fact (Nat.Prime 736691) := ⟨Elkies28.K28Z011.datum660.prime⟩
noncomputable def split : SplitData 736691 where
  t0 := Elkies28.K28Z011.datum660.translatedRoot
  t1 := Elkies28.K28Z011.datum661.translatedRoot
  t2 := Elkies28.K28Z011.datum662.translatedRoot
  exponent := Elkies28.K28Z011.datum660.exponent
  root0 := Elkies28.K28Z011.datum660.root
  root1 := Elkies28.K28Z011.datum661.root
  root2 := Elkies28.K28Z011.datum662.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143483)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59077, by decide⟩ ⟨59078, by decide⟩ ⟨59079, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143483) = [(59077, 2), (59078, 2), (59079, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum660 ∈ Elkies28.K28C295.rawData := by simp [Elkies28.K28C295.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum661 ∈ Elkies28.K28C295.rawData := by simp [Elkies28.K28C295.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum662 ∈ Elkies28.K28C295.rawData := by simp [Elkies28.K28C295.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum660 (mem295 Elkies28.K28Z011.datum660 hm0) ⟨59077, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum661 (mem295 Elkies28.K28Z011.datum661 hm1) ⟨59078, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum662 (mem295 Elkies28.K28Z011.datum662 hm2) ⟨59079, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143483

namespace Row143484
local instance : Fact (Nat.Prime 736699) := ⟨Elkies28.K28Z011.datum663.prime⟩
noncomputable def split : SplitData 736699 where
  t0 := Elkies28.K28Z011.datum663.translatedRoot
  t1 := Elkies28.K28Z011.datum664.translatedRoot
  t2 := Elkies28.K28Z011.datum665.translatedRoot
  exponent := Elkies28.K28Z011.datum663.exponent
  root0 := Elkies28.K28Z011.datum663.root
  root1 := Elkies28.K28Z011.datum664.root
  root2 := Elkies28.K28Z011.datum665.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143484)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59080, by decide⟩ ⟨59081, by decide⟩ ⟨59082, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143484) = [(59080, 2), (59081, 2), (59082, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum663 ∈ Elkies28.K28C295.rawData := by simp [Elkies28.K28C295.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum664 ∈ Elkies28.K28C295.rawData := by simp [Elkies28.K28C295.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum665 ∈ Elkies28.K28C295.rawData := by simp [Elkies28.K28C295.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum663 (mem295 Elkies28.K28Z011.datum663 hm0) ⟨59080, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum664 (mem295 Elkies28.K28Z011.datum664 hm1) ⟨59081, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum665 (mem295 Elkies28.K28Z011.datum665 hm2) ⟨59082, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143484

namespace Row143485
local instance : Fact (Nat.Prime 736793) := ⟨Elkies28.K28Z011.datum668.prime⟩
noncomputable def split : SplitData 736793 where
  t0 := Elkies28.K28Z011.datum668.translatedRoot
  t1 := Elkies28.K28Z011.datum669.translatedRoot
  t2 := Elkies28.K28Z011.datum670.translatedRoot
  exponent := Elkies28.K28Z011.datum668.exponent
  root0 := Elkies28.K28Z011.datum668.root
  root1 := Elkies28.K28Z011.datum669.root
  root2 := Elkies28.K28Z011.datum670.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143485)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59085, by decide⟩ ⟨59086, by decide⟩ ⟨59087, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143485) = [(59085, 2), (59086, 2), (59087, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum668 ∈ Elkies28.K28C295.rawData := by simp [Elkies28.K28C295.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum669 ∈ Elkies28.K28C295.rawData := by simp [Elkies28.K28C295.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum670 ∈ Elkies28.K28C295.rawData := by simp [Elkies28.K28C295.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum668 (mem295 Elkies28.K28Z011.datum668 hm0) ⟨59085, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum669 (mem295 Elkies28.K28Z011.datum669 hm1) ⟨59086, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum670 (mem295 Elkies28.K28Z011.datum670 hm2) ⟨59087, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143485

namespace Row143486
local instance : Fact (Nat.Prime 736903) := ⟨Elkies28.K28Z011.datum676.prime⟩
noncomputable def split : SplitData 736903 where
  t0 := Elkies28.K28Z011.datum676.translatedRoot
  t1 := Elkies28.K28Z011.datum677.translatedRoot
  t2 := Elkies28.K28Z011.datum678.translatedRoot
  exponent := Elkies28.K28Z011.datum676.exponent
  root0 := Elkies28.K28Z011.datum676.root
  root1 := Elkies28.K28Z011.datum677.root
  root2 := Elkies28.K28Z011.datum678.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143486)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59093, by decide⟩ ⟨59094, by decide⟩ ⟨59095, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143486) = [(59093, 2), (59094, 2), (59095, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum676 ∈ Elkies28.K28C295.rawData := by simp [Elkies28.K28C295.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum677 ∈ Elkies28.K28C295.rawData := by simp [Elkies28.K28C295.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum678 ∈ Elkies28.K28C295.rawData := by simp [Elkies28.K28C295.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum676 (mem295 Elkies28.K28Z011.datum676 hm0) ⟨59093, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum677 (mem295 Elkies28.K28Z011.datum677 hm1) ⟨59094, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum678 (mem295 Elkies28.K28Z011.datum678 hm2) ⟨59095, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143486

namespace Row143487
local instance : Fact (Nat.Prime 736993) := ⟨Elkies28.K28Z011.datum684.prime⟩
noncomputable def split : SplitData 736993 where
  t0 := Elkies28.K28Z011.datum684.translatedRoot
  t1 := Elkies28.K28Z011.datum685.translatedRoot
  t2 := Elkies28.K28Z011.datum686.translatedRoot
  exponent := Elkies28.K28Z011.datum684.exponent
  root0 := Elkies28.K28Z011.datum684.root
  root1 := Elkies28.K28Z011.datum685.root
  root2 := Elkies28.K28Z011.datum686.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143487)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59101, by decide⟩ ⟨59102, by decide⟩ ⟨59103, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143487) = [(59101, 2), (59102, 2), (59103, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum684 ∈ Elkies28.K28C295.rawData := by simp [Elkies28.K28C295.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum685 ∈ Elkies28.K28C295.rawData := by simp [Elkies28.K28C295.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum686 ∈ Elkies28.K28C295.rawData := by simp [Elkies28.K28C295.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum684 (mem295 Elkies28.K28Z011.datum684 hm0) ⟨59101, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum685 (mem295 Elkies28.K28Z011.datum685 hm1) ⟨59102, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum686 (mem295 Elkies28.K28Z011.datum686 hm2) ⟨59103, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143487

namespace Row143488
local instance : Fact (Nat.Prime 737053) := ⟨Elkies28.K28Z011.datum691.prime⟩
noncomputable def split : SplitData 737053 where
  t0 := Elkies28.K28Z011.datum691.translatedRoot
  t1 := Elkies28.K28Z011.datum692.translatedRoot
  t2 := Elkies28.K28Z011.datum693.translatedRoot
  exponent := Elkies28.K28Z011.datum691.exponent
  root0 := Elkies28.K28Z011.datum691.root
  root1 := Elkies28.K28Z011.datum692.root
  root2 := Elkies28.K28Z011.datum693.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143488)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59108, by decide⟩ ⟨59109, by decide⟩ ⟨59110, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143488) = [(59108, 2), (59109, 2), (59110, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum691 ∈ Elkies28.K28C295.rawData := by simp [Elkies28.K28C295.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum692 ∈ Elkies28.K28C295.rawData := by simp [Elkies28.K28C295.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum693 ∈ Elkies28.K28C295.rawData := by simp [Elkies28.K28C295.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum691 (mem295 Elkies28.K28Z011.datum691 hm0) ⟨59108, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum692 (mem295 Elkies28.K28Z011.datum692 hm1) ⟨59109, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum693 (mem295 Elkies28.K28Z011.datum693 hm2) ⟨59110, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143488

namespace Row143489
local instance : Fact (Nat.Prime 737179) := ⟨Elkies28.K28Z011.datum700.prime⟩
noncomputable def split : SplitData 737179 where
  t0 := Elkies28.K28Z011.datum700.translatedRoot
  t1 := Elkies28.K28Z011.datum701.translatedRoot
  t2 := Elkies28.K28Z011.datum702.translatedRoot
  exponent := Elkies28.K28Z011.datum700.exponent
  root0 := Elkies28.K28Z011.datum700.root
  root1 := Elkies28.K28Z011.datum701.root
  root2 := Elkies28.K28Z011.datum702.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143489)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59117, by decide⟩ ⟨59118, by decide⟩ ⟨59119, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143489) = [(59117, 2), (59118, 2), (59119, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum700 ∈ Elkies28.K28C295.rawData := by simp [Elkies28.K28C295.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum701 ∈ Elkies28.K28C295.rawData := by simp [Elkies28.K28C295.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum702 ∈ Elkies28.K28C295.rawData := by simp [Elkies28.K28C295.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum700 (mem295 Elkies28.K28Z011.datum700 hm0) ⟨59117, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum701 (mem295 Elkies28.K28Z011.datum701 hm1) ⟨59118, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum702 (mem295 Elkies28.K28Z011.datum702 hm2) ⟨59119, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143489

namespace Row143490
local instance : Fact (Nat.Prime 737293) := ⟨Elkies28.K28Z011.datum710.prime⟩
noncomputable def split : SplitData 737293 where
  t0 := Elkies28.K28Z011.datum710.translatedRoot
  t1 := Elkies28.K28Z011.datum711.translatedRoot
  t2 := Elkies28.K28Z011.datum712.translatedRoot
  exponent := Elkies28.K28Z011.datum710.exponent
  root0 := Elkies28.K28Z011.datum710.root
  root1 := Elkies28.K28Z011.datum711.root
  root2 := Elkies28.K28Z011.datum712.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143490)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59127, by decide⟩ ⟨59128, by decide⟩ ⟨59129, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143490) = [(59127, 2), (59128, 2), (59129, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum710 ∈ Elkies28.K28C295.rawData := by simp [Elkies28.K28C295.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum711 ∈ Elkies28.K28C295.rawData := by simp [Elkies28.K28C295.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum712 ∈ Elkies28.K28C295.rawData := by simp [Elkies28.K28C295.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum710 (mem295 Elkies28.K28Z011.datum710 hm0) ⟨59127, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum711 (mem295 Elkies28.K28Z011.datum711 hm1) ⟨59128, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum712 (mem295 Elkies28.K28Z011.datum712 hm2) ⟨59129, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143490

namespace Row143491
local instance : Fact (Nat.Prime 737423) := ⟨Elkies28.K28Z011.datum716.prime⟩
noncomputable def split : SplitData 737423 where
  t0 := Elkies28.K28Z011.datum716.translatedRoot
  t1 := Elkies28.K28Z011.datum717.translatedRoot
  t2 := Elkies28.K28Z011.datum718.translatedRoot
  exponent := Elkies28.K28Z011.datum716.exponent
  root0 := Elkies28.K28Z011.datum716.root
  root1 := Elkies28.K28Z011.datum717.root
  root2 := Elkies28.K28Z011.datum718.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143491)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59133, by decide⟩ ⟨59134, by decide⟩ ⟨59135, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143491) = [(59133, 2), (59134, 2), (59135, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum716 ∈ Elkies28.K28C295.rawData := by simp [Elkies28.K28C295.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum717 ∈ Elkies28.K28C295.rawData := by simp [Elkies28.K28C295.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum718 ∈ Elkies28.K28C295.rawData := by simp [Elkies28.K28C295.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum716 (mem295 Elkies28.K28Z011.datum716 hm0) ⟨59133, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum717 (mem295 Elkies28.K28Z011.datum717 hm1) ⟨59134, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum718 (mem295 Elkies28.K28Z011.datum718 hm2) ⟨59135, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143491

namespace Row143492
local instance : Fact (Nat.Prime 737663) := ⟨Elkies28.K28Z011.datum733.prime⟩
noncomputable def split : SplitData 737663 where
  t0 := Elkies28.K28Z011.datum733.translatedRoot
  t1 := Elkies28.K28Z011.datum734.translatedRoot
  t2 := Elkies28.K28Z011.datum735.translatedRoot
  exponent := Elkies28.K28Z011.datum733.exponent
  root0 := Elkies28.K28Z011.datum733.root
  root1 := Elkies28.K28Z011.datum734.root
  root2 := Elkies28.K28Z011.datum735.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143492)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59150, by decide⟩ ⟨59151, by decide⟩ ⟨59152, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143492) = [(59150, 2), (59151, 2), (59152, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum733 ∈ Elkies28.K28C295.rawData := by simp [Elkies28.K28C295.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum734 ∈ Elkies28.K28C295.rawData := by simp [Elkies28.K28C295.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum735 ∈ Elkies28.K28C295.rawData := by simp [Elkies28.K28C295.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum733 (mem295 Elkies28.K28Z011.datum733 hm0) ⟨59150, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum734 (mem295 Elkies28.K28Z011.datum734 hm1) ⟨59151, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum735 (mem295 Elkies28.K28Z011.datum735 hm2) ⟨59152, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143492

namespace Row143493
local instance : Fact (Nat.Prime 737753) := ⟨Elkies28.K28Z011.datum740.prime⟩
noncomputable def split : SplitData 737753 where
  t0 := Elkies28.K28Z011.datum740.translatedRoot
  t1 := Elkies28.K28Z011.datum741.translatedRoot
  t2 := Elkies28.K28Z011.datum742.translatedRoot
  exponent := Elkies28.K28Z011.datum740.exponent
  root0 := Elkies28.K28Z011.datum740.root
  root1 := Elkies28.K28Z011.datum741.root
  root2 := Elkies28.K28Z011.datum742.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143493)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59157, by decide⟩ ⟨59158, by decide⟩ ⟨59159, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143493) = [(59157, 2), (59158, 2), (59159, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum740 ∈ Elkies28.K28C295.rawData := by simp [Elkies28.K28C295.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum741 ∈ Elkies28.K28C295.rawData := by simp [Elkies28.K28C295.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum742 ∈ Elkies28.K28C295.rawData := by simp [Elkies28.K28C295.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum740 (mem295 Elkies28.K28Z011.datum740 hm0) ⟨59157, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum741 (mem295 Elkies28.K28Z011.datum741 hm1) ⟨59158, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum742 (mem295 Elkies28.K28Z011.datum742 hm2) ⟨59159, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143493

namespace Row143494
local instance : Fact (Nat.Prime 738053) := ⟨Elkies28.K28Z011.datum760.prime⟩
noncomputable def split : SplitData 738053 where
  t0 := Elkies28.K28Z011.datum760.translatedRoot
  t1 := Elkies28.K28Z011.datum761.translatedRoot
  t2 := Elkies28.K28Z011.datum762.translatedRoot
  exponent := Elkies28.K28Z011.datum760.exponent
  root0 := Elkies28.K28Z011.datum760.root
  root1 := Elkies28.K28Z011.datum761.root
  root2 := Elkies28.K28Z011.datum762.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143494)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59177, by decide⟩ ⟨59178, by decide⟩ ⟨59179, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143494) = [(59177, 2), (59178, 2), (59179, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum760 ∈ Elkies28.K28C295.rawData := by simp [Elkies28.K28C295.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum761 ∈ Elkies28.K28C295.rawData := by simp [Elkies28.K28C295.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum762 ∈ Elkies28.K28C295.rawData := by simp [Elkies28.K28C295.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum760 (mem295 Elkies28.K28Z011.datum760 hm0) ⟨59177, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum761 (mem295 Elkies28.K28Z011.datum761 hm1) ⟨59178, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum762 (mem295 Elkies28.K28Z011.datum762 hm2) ⟨59179, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143494

namespace Row143495
local instance : Fact (Nat.Prime 738151) := ⟨Elkies28.K28Z011.datum765.prime⟩
noncomputable def split : SplitData 738151 where
  t0 := Elkies28.K28Z011.datum765.translatedRoot
  t1 := Elkies28.K28Z011.datum766.translatedRoot
  t2 := Elkies28.K28Z011.datum767.translatedRoot
  exponent := Elkies28.K28Z011.datum765.exponent
  root0 := Elkies28.K28Z011.datum765.root
  root1 := Elkies28.K28Z011.datum766.root
  root2 := Elkies28.K28Z011.datum767.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143495)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59182, by decide⟩ ⟨59183, by decide⟩ ⟨59184, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143495) = [(59182, 2), (59183, 2), (59184, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum765 ∈ Elkies28.K28C295.rawData := by simp [Elkies28.K28C295.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum766 ∈ Elkies28.K28C295.rawData := by simp [Elkies28.K28C295.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum767 ∈ Elkies28.K28C295.rawData := by simp [Elkies28.K28C295.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum765 (mem295 Elkies28.K28Z011.datum765 hm0) ⟨59182, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum766 (mem295 Elkies28.K28Z011.datum766 hm1) ⟨59183, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum767 (mem295 Elkies28.K28Z011.datum767 hm2) ⟨59184, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143495

namespace Row143496
local instance : Fact (Nat.Prime 738217) := ⟨Elkies28.K28Z011.datum769.prime⟩
noncomputable def split : SplitData 738217 where
  t0 := Elkies28.K28Z011.datum769.translatedRoot
  t1 := Elkies28.K28Z011.datum770.translatedRoot
  t2 := Elkies28.K28Z011.datum771.translatedRoot
  exponent := Elkies28.K28Z011.datum769.exponent
  root0 := Elkies28.K28Z011.datum769.root
  root1 := Elkies28.K28Z011.datum770.root
  root2 := Elkies28.K28Z011.datum771.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143496)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59186, by decide⟩ ⟨59187, by decide⟩ ⟨59188, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143496) = [(59186, 2), (59187, 2), (59188, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum769 ∈ Elkies28.K28C295.rawData := by simp [Elkies28.K28C295.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum770 ∈ Elkies28.K28C295.rawData := by simp [Elkies28.K28C295.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum771 ∈ Elkies28.K28C295.rawData := by simp [Elkies28.K28C295.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum769 (mem295 Elkies28.K28Z011.datum769 hm0) ⟨59186, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum770 (mem295 Elkies28.K28Z011.datum770 hm1) ⟨59187, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum771 (mem295 Elkies28.K28Z011.datum771 hm2) ⟨59188, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143496

namespace Row143497
local instance : Fact (Nat.Prime 738301) := ⟨Elkies28.K28Z011.datum774.prime⟩
noncomputable def split : SplitData 738301 where
  t0 := Elkies28.K28Z011.datum774.translatedRoot
  t1 := Elkies28.K28Z011.datum775.translatedRoot
  t2 := Elkies28.K28Z011.datum776.translatedRoot
  exponent := Elkies28.K28Z011.datum774.exponent
  root0 := Elkies28.K28Z011.datum774.root
  root1 := Elkies28.K28Z011.datum775.root
  root2 := Elkies28.K28Z011.datum776.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143497)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59191, by decide⟩ ⟨59192, by decide⟩ ⟨59193, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143497) = [(59191, 2), (59192, 2), (59193, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum774 ∈ Elkies28.K28C295.rawData := by simp [Elkies28.K28C295.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum775 ∈ Elkies28.K28C295.rawData := by simp [Elkies28.K28C295.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum776 ∈ Elkies28.K28C295.rawData := by simp [Elkies28.K28C295.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum774 (mem295 Elkies28.K28Z011.datum774 hm0) ⟨59191, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum775 (mem295 Elkies28.K28Z011.datum775 hm1) ⟨59192, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum776 (mem295 Elkies28.K28Z011.datum776 hm2) ⟨59193, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143497

namespace Row143498
local instance : Fact (Nat.Prime 738341) := ⟨Elkies28.K28Z011.datum779.prime⟩
noncomputable def split : SplitData 738341 where
  t0 := Elkies28.K28Z011.datum779.translatedRoot
  t1 := Elkies28.K28Z011.datum780.translatedRoot
  t2 := Elkies28.K28Z011.datum781.translatedRoot
  exponent := Elkies28.K28Z011.datum779.exponent
  root0 := Elkies28.K28Z011.datum779.root
  root1 := Elkies28.K28Z011.datum780.root
  root2 := Elkies28.K28Z011.datum781.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143498)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59196, by decide⟩ ⟨59197, by decide⟩ ⟨59198, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143498) = [(59196, 2), (59197, 2), (59198, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum779 ∈ Elkies28.K28C295.rawData := by simp [Elkies28.K28C295.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum780 ∈ Elkies28.K28C295.rawData := by simp [Elkies28.K28C295.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum781 ∈ Elkies28.K28C295.rawData := by simp [Elkies28.K28C295.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum779 (mem295 Elkies28.K28Z011.datum779 hm0) ⟨59196, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum780 (mem295 Elkies28.K28Z011.datum780 hm1) ⟨59197, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum781 (mem295 Elkies28.K28Z011.datum781 hm2) ⟨59198, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143498

namespace Row143499
local instance : Fact (Nat.Prime 738383) := ⟨Elkies28.K28Z011.datum784.prime⟩
noncomputable def split : SplitData 738383 where
  t0 := Elkies28.K28Z011.datum784.translatedRoot
  t1 := Elkies28.K28Z011.datum785.translatedRoot
  t2 := Elkies28.K28Z011.datum786.translatedRoot
  exponent := Elkies28.K28Z011.datum784.exponent
  root0 := Elkies28.K28Z011.datum784.root
  root1 := Elkies28.K28Z011.datum785.root
  root2 := Elkies28.K28Z011.datum786.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143499)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59201, by decide⟩ ⟨59202, by decide⟩ ⟨59203, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143499) = [(59201, 2), (59202, 2), (59203, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum784 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum785 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum786 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum784 (mem296 Elkies28.K28Z011.datum784 hm0) ⟨59201, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum785 (mem296 Elkies28.K28Z011.datum785 hm1) ⟨59202, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum786 (mem296 Elkies28.K28Z011.datum786 hm2) ⟨59203, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143499

namespace Row143500
local instance : Fact (Nat.Prime 738391) := ⟨Elkies28.K28Z011.datum787.prime⟩
noncomputable def split : SplitData 738391 where
  t0 := Elkies28.K28Z011.datum787.translatedRoot
  t1 := Elkies28.K28Z011.datum788.translatedRoot
  t2 := Elkies28.K28Z011.datum789.translatedRoot
  exponent := Elkies28.K28Z011.datum787.exponent
  root0 := Elkies28.K28Z011.datum787.root
  root1 := Elkies28.K28Z011.datum788.root
  root2 := Elkies28.K28Z011.datum789.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143500)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59204, by decide⟩ ⟨59205, by decide⟩ ⟨59206, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143500) = [(59204, 2), (59205, 2), (59206, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum787 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum788 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum789 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum787 (mem296 Elkies28.K28Z011.datum787 hm0) ⟨59204, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum788 (mem296 Elkies28.K28Z011.datum788 hm1) ⟨59205, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum789 (mem296 Elkies28.K28Z011.datum789 hm2) ⟨59206, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143500

namespace Row143501
local instance : Fact (Nat.Prime 738523) := ⟨Elkies28.K28Z011.datum795.prime⟩
noncomputable def split : SplitData 738523 where
  t0 := Elkies28.K28Z011.datum795.translatedRoot
  t1 := Elkies28.K28Z011.datum796.translatedRoot
  t2 := Elkies28.K28Z011.datum797.translatedRoot
  exponent := Elkies28.K28Z011.datum795.exponent
  root0 := Elkies28.K28Z011.datum795.root
  root1 := Elkies28.K28Z011.datum796.root
  root2 := Elkies28.K28Z011.datum797.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143501)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59212, by decide⟩ ⟨59213, by decide⟩ ⟨59214, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143501) = [(59212, 2), (59213, 2), (59214, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum795 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum796 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum797 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum795 (mem296 Elkies28.K28Z011.datum795 hm0) ⟨59212, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum796 (mem296 Elkies28.K28Z011.datum796 hm1) ⟨59213, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum797 (mem296 Elkies28.K28Z011.datum797 hm2) ⟨59214, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143501

namespace Row143502
local instance : Fact (Nat.Prime 738713) := ⟨Elkies28.K28Z011.datum803.prime⟩
noncomputable def split : SplitData 738713 where
  t0 := Elkies28.K28Z011.datum803.translatedRoot
  t1 := Elkies28.K28Z011.datum804.translatedRoot
  t2 := Elkies28.K28Z011.datum805.translatedRoot
  exponent := Elkies28.K28Z011.datum803.exponent
  root0 := Elkies28.K28Z011.datum803.root
  root1 := Elkies28.K28Z011.datum804.root
  root2 := Elkies28.K28Z011.datum805.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143502)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59220, by decide⟩ ⟨59221, by decide⟩ ⟨59222, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143502) = [(59220, 2), (59221, 2), (59222, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum803 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum804 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum805 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum803 (mem296 Elkies28.K28Z011.datum803 hm0) ⟨59220, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum804 (mem296 Elkies28.K28Z011.datum804 hm1) ⟨59221, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum805 (mem296 Elkies28.K28Z011.datum805 hm2) ⟨59222, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143502

namespace Row143503
local instance : Fact (Nat.Prime 738863) := ⟨Elkies28.K28Z011.datum812.prime⟩
noncomputable def split : SplitData 738863 where
  t0 := Elkies28.K28Z011.datum812.translatedRoot
  t1 := Elkies28.K28Z011.datum813.translatedRoot
  t2 := Elkies28.K28Z011.datum814.translatedRoot
  exponent := Elkies28.K28Z011.datum812.exponent
  root0 := Elkies28.K28Z011.datum812.root
  root1 := Elkies28.K28Z011.datum813.root
  root2 := Elkies28.K28Z011.datum814.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143503)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59229, by decide⟩ ⟨59230, by decide⟩ ⟨59231, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143503) = [(59229, 2), (59230, 2), (59231, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum812 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum813 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum814 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum812 (mem296 Elkies28.K28Z011.datum812 hm0) ⟨59229, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum813 (mem296 Elkies28.K28Z011.datum813 hm1) ⟨59230, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum814 (mem296 Elkies28.K28Z011.datum814 hm2) ⟨59231, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143503

namespace Row143504
local instance : Fact (Nat.Prime 738977) := ⟨Elkies28.K28Z011.datum820.prime⟩
noncomputable def split : SplitData 738977 where
  t0 := Elkies28.K28Z011.datum820.translatedRoot
  t1 := Elkies28.K28Z011.datum821.translatedRoot
  t2 := Elkies28.K28Z011.datum822.translatedRoot
  exponent := Elkies28.K28Z011.datum820.exponent
  root0 := Elkies28.K28Z011.datum820.root
  root1 := Elkies28.K28Z011.datum821.root
  root2 := Elkies28.K28Z011.datum822.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143504)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59237, by decide⟩ ⟨59238, by decide⟩ ⟨59239, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143504) = [(59237, 2), (59238, 2), (59239, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum820 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum821 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum822 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum820 (mem296 Elkies28.K28Z011.datum820 hm0) ⟨59237, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum821 (mem296 Elkies28.K28Z011.datum821 hm1) ⟨59238, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum822 (mem296 Elkies28.K28Z011.datum822 hm2) ⟨59239, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143504

namespace Row143505
local instance : Fact (Nat.Prime 739051) := ⟨Elkies28.K28Z011.datum824.prime⟩
noncomputable def split : SplitData 739051 where
  t0 := Elkies28.K28Z011.datum824.translatedRoot
  t1 := Elkies28.K28Z011.datum825.translatedRoot
  t2 := Elkies28.K28Z011.datum826.translatedRoot
  exponent := Elkies28.K28Z011.datum824.exponent
  root0 := Elkies28.K28Z011.datum824.root
  root1 := Elkies28.K28Z011.datum825.root
  root2 := Elkies28.K28Z011.datum826.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143505)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59241, by decide⟩ ⟨59242, by decide⟩ ⟨59243, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143505) = [(59241, 2), (59242, 2), (59243, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum824 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum825 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum826 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum824 (mem296 Elkies28.K28Z011.datum824 hm0) ⟨59241, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum825 (mem296 Elkies28.K28Z011.datum825 hm1) ⟨59242, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum826 (mem296 Elkies28.K28Z011.datum826 hm2) ⟨59243, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143505

namespace Row143506
local instance : Fact (Nat.Prime 739061) := ⟨Elkies28.K28Z011.datum827.prime⟩
noncomputable def split : SplitData 739061 where
  t0 := Elkies28.K28Z011.datum827.translatedRoot
  t1 := Elkies28.K28Z011.datum828.translatedRoot
  t2 := Elkies28.K28Z011.datum829.translatedRoot
  exponent := Elkies28.K28Z011.datum827.exponent
  root0 := Elkies28.K28Z011.datum827.root
  root1 := Elkies28.K28Z011.datum828.root
  root2 := Elkies28.K28Z011.datum829.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143506)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59244, by decide⟩ ⟨59245, by decide⟩ ⟨59246, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143506) = [(59244, 2), (59245, 2), (59246, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum827 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum828 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum829 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum827 (mem296 Elkies28.K28Z011.datum827 hm0) ⟨59244, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum828 (mem296 Elkies28.K28Z011.datum828 hm1) ⟨59245, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum829 (mem296 Elkies28.K28Z011.datum829 hm2) ⟨59246, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143506

namespace Row143507
local instance : Fact (Nat.Prime 739153) := ⟨Elkies28.K28Z011.datum834.prime⟩
noncomputable def split : SplitData 739153 where
  t0 := Elkies28.K28Z011.datum834.translatedRoot
  t1 := Elkies28.K28Z011.datum835.translatedRoot
  t2 := Elkies28.K28Z011.datum836.translatedRoot
  exponent := Elkies28.K28Z011.datum834.exponent
  root0 := Elkies28.K28Z011.datum834.root
  root1 := Elkies28.K28Z011.datum835.root
  root2 := Elkies28.K28Z011.datum836.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143507)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59251, by decide⟩ ⟨59252, by decide⟩ ⟨59253, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143507) = [(59251, 2), (59252, 2), (59253, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum834 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum835 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum836 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum834 (mem296 Elkies28.K28Z011.datum834 hm0) ⟨59251, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum835 (mem296 Elkies28.K28Z011.datum835 hm1) ⟨59252, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum836 (mem296 Elkies28.K28Z011.datum836 hm2) ⟨59253, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143507

namespace Row143508
local instance : Fact (Nat.Prime 739217) := ⟨Elkies28.K28Z011.datum838.prime⟩
noncomputable def split : SplitData 739217 where
  t0 := Elkies28.K28Z011.datum838.translatedRoot
  t1 := Elkies28.K28Z011.datum839.translatedRoot
  t2 := Elkies28.K28Z011.datum840.translatedRoot
  exponent := Elkies28.K28Z011.datum838.exponent
  root0 := Elkies28.K28Z011.datum838.root
  root1 := Elkies28.K28Z011.datum839.root
  root2 := Elkies28.K28Z011.datum840.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143508)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59255, by decide⟩ ⟨59256, by decide⟩ ⟨59257, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143508) = [(59255, 2), (59256, 2), (59257, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum838 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum839 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum840 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum838 (mem296 Elkies28.K28Z011.datum838 hm0) ⟨59255, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum839 (mem296 Elkies28.K28Z011.datum839 hm1) ⟨59256, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum840 (mem296 Elkies28.K28Z011.datum840 hm2) ⟨59257, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143508

namespace Row143509
local instance : Fact (Nat.Prime 739241) := ⟨Elkies28.K28Z011.datum841.prime⟩
noncomputable def split : SplitData 739241 where
  t0 := Elkies28.K28Z011.datum841.translatedRoot
  t1 := Elkies28.K28Z011.datum842.translatedRoot
  t2 := Elkies28.K28Z011.datum843.translatedRoot
  exponent := Elkies28.K28Z011.datum841.exponent
  root0 := Elkies28.K28Z011.datum841.root
  root1 := Elkies28.K28Z011.datum842.root
  root2 := Elkies28.K28Z011.datum843.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143509)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59258, by decide⟩ ⟨59259, by decide⟩ ⟨59260, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143509) = [(59258, 2), (59259, 2), (59260, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum841 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum842 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum843 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum841 (mem296 Elkies28.K28Z011.datum841 hm0) ⟨59258, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum842 (mem296 Elkies28.K28Z011.datum842 hm1) ⟨59259, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum843 (mem296 Elkies28.K28Z011.datum843 hm2) ⟨59260, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143509

namespace Row143510
local instance : Fact (Nat.Prime 739253) := ⟨Elkies28.K28Z011.datum844.prime⟩
noncomputable def split : SplitData 739253 where
  t0 := Elkies28.K28Z011.datum844.translatedRoot
  t1 := Elkies28.K28Z011.datum845.translatedRoot
  t2 := Elkies28.K28Z011.datum846.translatedRoot
  exponent := Elkies28.K28Z011.datum844.exponent
  root0 := Elkies28.K28Z011.datum844.root
  root1 := Elkies28.K28Z011.datum845.root
  root2 := Elkies28.K28Z011.datum846.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143510)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59261, by decide⟩ ⟨59262, by decide⟩ ⟨59263, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143510) = [(59261, 2), (59262, 2), (59263, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum844 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum845 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum846 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum844 (mem296 Elkies28.K28Z011.datum844 hm0) ⟨59261, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum845 (mem296 Elkies28.K28Z011.datum845 hm1) ⟨59262, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum846 (mem296 Elkies28.K28Z011.datum846 hm2) ⟨59263, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143510

namespace Row143511
local instance : Fact (Nat.Prime 739273) := ⟨Elkies28.K28Z011.datum847.prime⟩
noncomputable def split : SplitData 739273 where
  t0 := Elkies28.K28Z011.datum847.translatedRoot
  t1 := Elkies28.K28Z011.datum848.translatedRoot
  t2 := Elkies28.K28Z011.datum849.translatedRoot
  exponent := Elkies28.K28Z011.datum847.exponent
  root0 := Elkies28.K28Z011.datum847.root
  root1 := Elkies28.K28Z011.datum848.root
  root2 := Elkies28.K28Z011.datum849.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143511)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59264, by decide⟩ ⟨59265, by decide⟩ ⟨59266, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143511) = [(59264, 2), (59265, 2), (59266, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum847 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum848 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum849 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum847 (mem296 Elkies28.K28Z011.datum847 hm0) ⟨59264, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum848 (mem296 Elkies28.K28Z011.datum848 hm1) ⟨59265, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum849 (mem296 Elkies28.K28Z011.datum849 hm2) ⟨59266, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143511

namespace Row143512
local instance : Fact (Nat.Prime 739303) := ⟨Elkies28.K28Z011.datum851.prime⟩
noncomputable def split : SplitData 739303 where
  t0 := Elkies28.K28Z011.datum851.translatedRoot
  t1 := Elkies28.K28Z011.datum852.translatedRoot
  t2 := Elkies28.K28Z011.datum853.translatedRoot
  exponent := Elkies28.K28Z011.datum851.exponent
  root0 := Elkies28.K28Z011.datum851.root
  root1 := Elkies28.K28Z011.datum852.root
  root2 := Elkies28.K28Z011.datum853.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143512)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59268, by decide⟩ ⟨59269, by decide⟩ ⟨59270, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143512) = [(59268, 2), (59269, 2), (59270, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum851 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum852 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum853 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum851 (mem296 Elkies28.K28Z011.datum851 hm0) ⟨59268, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum852 (mem296 Elkies28.K28Z011.datum852 hm1) ⟨59269, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum853 (mem296 Elkies28.K28Z011.datum853 hm2) ⟨59270, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143512

namespace Row143513
local instance : Fact (Nat.Prime 739307) := ⟨Elkies28.K28Z011.datum854.prime⟩
noncomputable def split : SplitData 739307 where
  t0 := Elkies28.K28Z011.datum854.translatedRoot
  t1 := Elkies28.K28Z011.datum855.translatedRoot
  t2 := Elkies28.K28Z011.datum856.translatedRoot
  exponent := Elkies28.K28Z011.datum854.exponent
  root0 := Elkies28.K28Z011.datum854.root
  root1 := Elkies28.K28Z011.datum855.root
  root2 := Elkies28.K28Z011.datum856.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143513)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59271, by decide⟩ ⟨59272, by decide⟩ ⟨59273, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143513) = [(59271, 2), (59272, 2), (59273, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum854 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum855 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum856 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum854 (mem296 Elkies28.K28Z011.datum854 hm0) ⟨59271, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum855 (mem296 Elkies28.K28Z011.datum855 hm1) ⟨59272, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum856 (mem296 Elkies28.K28Z011.datum856 hm2) ⟨59273, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143513

namespace Row143514
local instance : Fact (Nat.Prime 739433) := ⟨Elkies28.K28Z011.datum865.prime⟩
noncomputable def split : SplitData 739433 where
  t0 := Elkies28.K28Z011.datum865.translatedRoot
  t1 := Elkies28.K28Z011.datum866.translatedRoot
  t2 := Elkies28.K28Z011.datum867.translatedRoot
  exponent := Elkies28.K28Z011.datum865.exponent
  root0 := Elkies28.K28Z011.datum865.root
  root1 := Elkies28.K28Z011.datum866.root
  root2 := Elkies28.K28Z011.datum867.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143514)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59282, by decide⟩ ⟨59283, by decide⟩ ⟨59284, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143514) = [(59282, 2), (59283, 2), (59284, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum865 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum866 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum867 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum865 (mem296 Elkies28.K28Z011.datum865 hm0) ⟨59282, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum866 (mem296 Elkies28.K28Z011.datum866 hm1) ⟨59283, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum867 (mem296 Elkies28.K28Z011.datum867 hm2) ⟨59284, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143514

namespace Row143515
local instance : Fact (Nat.Prime 739493) := ⟨Elkies28.K28Z011.datum869.prime⟩
noncomputable def split : SplitData 739493 where
  t0 := Elkies28.K28Z011.datum869.translatedRoot
  t1 := Elkies28.K28Z011.datum870.translatedRoot
  t2 := Elkies28.K28Z011.datum871.translatedRoot
  exponent := Elkies28.K28Z011.datum869.exponent
  root0 := Elkies28.K28Z011.datum869.root
  root1 := Elkies28.K28Z011.datum870.root
  root2 := Elkies28.K28Z011.datum871.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143515)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59286, by decide⟩ ⟨59287, by decide⟩ ⟨59288, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143515) = [(59286, 2), (59287, 2), (59288, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum869 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum870 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum871 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum869 (mem296 Elkies28.K28Z011.datum869 hm0) ⟨59286, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum870 (mem296 Elkies28.K28Z011.datum870 hm1) ⟨59287, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum871 (mem296 Elkies28.K28Z011.datum871 hm2) ⟨59288, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143515

namespace Row143516
local instance : Fact (Nat.Prime 739507) := ⟨Elkies28.K28Z011.datum872.prime⟩
noncomputable def split : SplitData 739507 where
  t0 := Elkies28.K28Z011.datum872.translatedRoot
  t1 := Elkies28.K28Z011.datum873.translatedRoot
  t2 := Elkies28.K28Z011.datum874.translatedRoot
  exponent := Elkies28.K28Z011.datum872.exponent
  root0 := Elkies28.K28Z011.datum872.root
  root1 := Elkies28.K28Z011.datum873.root
  root2 := Elkies28.K28Z011.datum874.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143516)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59289, by decide⟩ ⟨59290, by decide⟩ ⟨59291, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143516) = [(59289, 2), (59290, 2), (59291, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum872 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum873 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum874 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum872 (mem296 Elkies28.K28Z011.datum872 hm0) ⟨59289, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum873 (mem296 Elkies28.K28Z011.datum873 hm1) ⟨59290, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum874 (mem296 Elkies28.K28Z011.datum874 hm2) ⟨59291, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143516

namespace Row143517
local instance : Fact (Nat.Prime 739513) := ⟨Elkies28.K28Z011.datum876.prime⟩
noncomputable def split : SplitData 739513 where
  t0 := Elkies28.K28Z011.datum876.translatedRoot
  t1 := Elkies28.K28Z011.datum877.translatedRoot
  t2 := Elkies28.K28Z011.datum878.translatedRoot
  exponent := Elkies28.K28Z011.datum876.exponent
  root0 := Elkies28.K28Z011.datum876.root
  root1 := Elkies28.K28Z011.datum877.root
  root2 := Elkies28.K28Z011.datum878.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143517)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59293, by decide⟩ ⟨59294, by decide⟩ ⟨59295, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143517) = [(59293, 2), (59294, 2), (59295, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum876 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum877 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum878 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum876 (mem296 Elkies28.K28Z011.datum876 hm0) ⟨59293, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum877 (mem296 Elkies28.K28Z011.datum877 hm1) ⟨59294, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum878 (mem296 Elkies28.K28Z011.datum878 hm2) ⟨59295, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143517

namespace Row143518
local instance : Fact (Nat.Prime 739553) := ⟨Elkies28.K28Z011.datum880.prime⟩
noncomputable def split : SplitData 739553 where
  t0 := Elkies28.K28Z011.datum880.translatedRoot
  t1 := Elkies28.K28Z011.datum881.translatedRoot
  t2 := Elkies28.K28Z011.datum882.translatedRoot
  exponent := Elkies28.K28Z011.datum880.exponent
  root0 := Elkies28.K28Z011.datum880.root
  root1 := Elkies28.K28Z011.datum881.root
  root2 := Elkies28.K28Z011.datum882.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143518)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59297, by decide⟩ ⟨59298, by decide⟩ ⟨59299, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143518) = [(59297, 2), (59298, 2), (59299, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum880 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum881 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum882 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum880 (mem296 Elkies28.K28Z011.datum880 hm0) ⟨59297, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum881 (mem296 Elkies28.K28Z011.datum881 hm1) ⟨59298, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum882 (mem296 Elkies28.K28Z011.datum882 hm2) ⟨59299, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143518

namespace Row143519
local instance : Fact (Nat.Prime 739723) := ⟨Elkies28.K28Z011.datum888.prime⟩
noncomputable def split : SplitData 739723 where
  t0 := Elkies28.K28Z011.datum888.translatedRoot
  t1 := Elkies28.K28Z011.datum889.translatedRoot
  t2 := Elkies28.K28Z011.datum890.translatedRoot
  exponent := Elkies28.K28Z011.datum888.exponent
  root0 := Elkies28.K28Z011.datum888.root
  root1 := Elkies28.K28Z011.datum889.root
  root2 := Elkies28.K28Z011.datum890.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143519)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59305, by decide⟩ ⟨59306, by decide⟩ ⟨59307, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143519) = [(59305, 2), (59306, 2), (59307, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum888 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum889 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum890 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum888 (mem296 Elkies28.K28Z011.datum888 hm0) ⟨59305, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum889 (mem296 Elkies28.K28Z011.datum889 hm1) ⟨59306, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum890 (mem296 Elkies28.K28Z011.datum890 hm2) ⟨59307, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143519

namespace Row143520
local instance : Fact (Nat.Prime 739957) := ⟨Elkies28.K28Z011.datum899.prime⟩
noncomputable def split : SplitData 739957 where
  t0 := Elkies28.K28Z011.datum899.translatedRoot
  t1 := Elkies28.K28Z011.datum900.translatedRoot
  t2 := Elkies28.K28Z011.datum901.translatedRoot
  exponent := Elkies28.K28Z011.datum899.exponent
  root0 := Elkies28.K28Z011.datum899.root
  root1 := Elkies28.K28Z011.datum900.root
  root2 := Elkies28.K28Z011.datum901.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143520)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59316, by decide⟩ ⟨59317, by decide⟩ ⟨59318, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143520) = [(59316, 2), (59317, 2), (59318, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum899 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum900 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum901 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum899 (mem296 Elkies28.K28Z011.datum899 hm0) ⟨59316, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum900 (mem296 Elkies28.K28Z011.datum900 hm1) ⟨59317, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum901 (mem296 Elkies28.K28Z011.datum901 hm2) ⟨59318, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143520

namespace Row143521
local instance : Fact (Nat.Prime 740099) := ⟨Elkies28.K28Z011.datum906.prime⟩
noncomputable def split : SplitData 740099 where
  t0 := Elkies28.K28Z011.datum906.translatedRoot
  t1 := Elkies28.K28Z011.datum907.translatedRoot
  t2 := Elkies28.K28Z011.datum908.translatedRoot
  exponent := Elkies28.K28Z011.datum906.exponent
  root0 := Elkies28.K28Z011.datum906.root
  root1 := Elkies28.K28Z011.datum907.root
  root2 := Elkies28.K28Z011.datum908.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143521)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59323, by decide⟩ ⟨59324, by decide⟩ ⟨59325, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143521) = [(59323, 2), (59324, 2), (59325, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum906 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum907 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum908 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum906 (mem296 Elkies28.K28Z011.datum906 hm0) ⟨59323, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum907 (mem296 Elkies28.K28Z011.datum907 hm1) ⟨59324, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum908 (mem296 Elkies28.K28Z011.datum908 hm2) ⟨59325, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143521

namespace Row143522
local instance : Fact (Nat.Prime 740171) := ⟨Elkies28.K28Z011.datum913.prime⟩
noncomputable def split : SplitData 740171 where
  t0 := Elkies28.K28Z011.datum913.translatedRoot
  t1 := Elkies28.K28Z011.datum914.translatedRoot
  t2 := Elkies28.K28Z011.datum915.translatedRoot
  exponent := Elkies28.K28Z011.datum913.exponent
  root0 := Elkies28.K28Z011.datum913.root
  root1 := Elkies28.K28Z011.datum914.root
  root2 := Elkies28.K28Z011.datum915.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143522)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59330, by decide⟩ ⟨59331, by decide⟩ ⟨59332, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143522) = [(59330, 2), (59331, 2), (59332, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum913 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum914 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum915 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum913 (mem296 Elkies28.K28Z011.datum913 hm0) ⟨59330, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum914 (mem296 Elkies28.K28Z011.datum914 hm1) ⟨59331, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum915 (mem296 Elkies28.K28Z011.datum915 hm2) ⟨59332, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143522

namespace Row143523
local instance : Fact (Nat.Prime 740303) := ⟨Elkies28.K28Z011.datum922.prime⟩
noncomputable def split : SplitData 740303 where
  t0 := Elkies28.K28Z011.datum922.translatedRoot
  t1 := Elkies28.K28Z011.datum923.translatedRoot
  t2 := Elkies28.K28Z011.datum924.translatedRoot
  exponent := Elkies28.K28Z011.datum922.exponent
  root0 := Elkies28.K28Z011.datum922.root
  root1 := Elkies28.K28Z011.datum923.root
  root2 := Elkies28.K28Z011.datum924.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143523)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59339, by decide⟩ ⟨59340, by decide⟩ ⟨59341, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143523) = [(59339, 2), (59340, 2), (59341, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum922 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum923 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum924 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum922 (mem296 Elkies28.K28Z011.datum922 hm0) ⟨59339, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum923 (mem296 Elkies28.K28Z011.datum923 hm1) ⟨59340, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum924 (mem296 Elkies28.K28Z011.datum924 hm2) ⟨59341, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143523

namespace Row143524
local instance : Fact (Nat.Prime 740351) := ⟨Elkies28.K28Z011.datum928.prime⟩
noncomputable def split : SplitData 740351 where
  t0 := Elkies28.K28Z011.datum928.translatedRoot
  t1 := Elkies28.K28Z011.datum929.translatedRoot
  t2 := Elkies28.K28Z011.datum930.translatedRoot
  exponent := Elkies28.K28Z011.datum928.exponent
  root0 := Elkies28.K28Z011.datum928.root
  root1 := Elkies28.K28Z011.datum929.root
  root2 := Elkies28.K28Z011.datum930.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143524)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59345, by decide⟩ ⟨59346, by decide⟩ ⟨59347, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143524) = [(59345, 2), (59346, 2), (59347, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum928 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum929 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum930 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum928 (mem296 Elkies28.K28Z011.datum928 hm0) ⟨59345, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum929 (mem296 Elkies28.K28Z011.datum929 hm1) ⟨59346, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum930 (mem296 Elkies28.K28Z011.datum930 hm2) ⟨59347, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143524

namespace Row143525
local instance : Fact (Nat.Prime 740561) := ⟨Elkies28.K28Z011.datum939.prime⟩
noncomputable def split : SplitData 740561 where
  t0 := Elkies28.K28Z011.datum939.translatedRoot
  t1 := Elkies28.K28Z011.datum940.translatedRoot
  t2 := Elkies28.K28Z011.datum941.translatedRoot
  exponent := Elkies28.K28Z011.datum939.exponent
  root0 := Elkies28.K28Z011.datum939.root
  root1 := Elkies28.K28Z011.datum940.root
  root2 := Elkies28.K28Z011.datum941.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143525)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59356, by decide⟩ ⟨59357, by decide⟩ ⟨59358, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143525) = [(59356, 2), (59357, 2), (59358, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum939 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum940 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum941 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum939 (mem296 Elkies28.K28Z011.datum939 hm0) ⟨59356, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum940 (mem296 Elkies28.K28Z011.datum940 hm1) ⟨59357, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum941 (mem296 Elkies28.K28Z011.datum941 hm2) ⟨59358, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143525

namespace Row143526
local instance : Fact (Nat.Prime 740581) := ⟨Elkies28.K28Z011.datum942.prime⟩
noncomputable def split : SplitData 740581 where
  t0 := Elkies28.K28Z011.datum942.translatedRoot
  t1 := Elkies28.K28Z011.datum943.translatedRoot
  t2 := Elkies28.K28Z011.datum944.translatedRoot
  exponent := Elkies28.K28Z011.datum942.exponent
  root0 := Elkies28.K28Z011.datum942.root
  root1 := Elkies28.K28Z011.datum943.root
  root2 := Elkies28.K28Z011.datum944.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143526)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59359, by decide⟩ ⟨59360, by decide⟩ ⟨59361, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143526) = [(59359, 2), (59360, 2), (59361, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum942 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum943 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum944 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum942 (mem296 Elkies28.K28Z011.datum942 hm0) ⟨59359, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum943 (mem296 Elkies28.K28Z011.datum943 hm1) ⟨59360, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum944 (mem296 Elkies28.K28Z011.datum944 hm2) ⟨59361, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143526

namespace Row143527
local instance : Fact (Nat.Prime 740651) := ⟨Elkies28.K28Z011.datum946.prime⟩
noncomputable def split : SplitData 740651 where
  t0 := Elkies28.K28Z011.datum946.translatedRoot
  t1 := Elkies28.K28Z011.datum947.translatedRoot
  t2 := Elkies28.K28Z011.datum948.translatedRoot
  exponent := Elkies28.K28Z011.datum946.exponent
  root0 := Elkies28.K28Z011.datum946.root
  root1 := Elkies28.K28Z011.datum947.root
  root2 := Elkies28.K28Z011.datum948.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143527)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59363, by decide⟩ ⟨59364, by decide⟩ ⟨59365, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143527) = [(59363, 2), (59364, 2), (59365, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum946 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum947 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum948 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum946 (mem296 Elkies28.K28Z011.datum946 hm0) ⟨59363, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum947 (mem296 Elkies28.K28Z011.datum947 hm1) ⟨59364, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum948 (mem296 Elkies28.K28Z011.datum948 hm2) ⟨59365, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143527

namespace Row143528
local instance : Fact (Nat.Prime 740737) := ⟨Elkies28.K28Z011.datum952.prime⟩
noncomputable def split : SplitData 740737 where
  t0 := Elkies28.K28Z011.datum952.translatedRoot
  t1 := Elkies28.K28Z011.datum953.translatedRoot
  t2 := Elkies28.K28Z011.datum954.translatedRoot
  exponent := Elkies28.K28Z011.datum952.exponent
  root0 := Elkies28.K28Z011.datum952.root
  root1 := Elkies28.K28Z011.datum953.root
  root2 := Elkies28.K28Z011.datum954.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143528)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59369, by decide⟩ ⟨59370, by decide⟩ ⟨59371, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143528) = [(59369, 2), (59370, 2), (59371, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum952 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum953 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum954 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum952 (mem296 Elkies28.K28Z011.datum952 hm0) ⟨59369, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum953 (mem296 Elkies28.K28Z011.datum953 hm1) ⟨59370, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum954 (mem296 Elkies28.K28Z011.datum954 hm2) ⟨59371, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143528

namespace Row143529
local instance : Fact (Nat.Prime 740897) := ⟨Elkies28.K28Z011.datum959.prime⟩
noncomputable def split : SplitData 740897 where
  t0 := Elkies28.K28Z011.datum959.translatedRoot
  t1 := Elkies28.K28Z011.datum960.translatedRoot
  t2 := Elkies28.K28Z011.datum961.translatedRoot
  exponent := Elkies28.K28Z011.datum959.exponent
  root0 := Elkies28.K28Z011.datum959.root
  root1 := Elkies28.K28Z011.datum960.root
  root2 := Elkies28.K28Z011.datum961.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143529)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59376, by decide⟩ ⟨59377, by decide⟩ ⟨59378, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143529) = [(59376, 2), (59377, 2), (59378, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum959 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum960 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum961 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum959 (mem296 Elkies28.K28Z011.datum959 hm0) ⟨59376, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum960 (mem296 Elkies28.K28Z011.datum960 hm1) ⟨59377, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum961 (mem296 Elkies28.K28Z011.datum961 hm2) ⟨59378, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143529

namespace Row143530
local instance : Fact (Nat.Prime 741031) := ⟨Elkies28.K28Z011.datum969.prime⟩
noncomputable def split : SplitData 741031 where
  t0 := Elkies28.K28Z011.datum969.translatedRoot
  t1 := Elkies28.K28Z011.datum970.translatedRoot
  t2 := Elkies28.K28Z011.datum971.translatedRoot
  exponent := Elkies28.K28Z011.datum969.exponent
  root0 := Elkies28.K28Z011.datum969.root
  root1 := Elkies28.K28Z011.datum970.root
  root2 := Elkies28.K28Z011.datum971.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143530)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59386, by decide⟩ ⟨59387, by decide⟩ ⟨59388, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143530) = [(59386, 2), (59387, 2), (59388, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum969 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum970 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum971 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum969 (mem296 Elkies28.K28Z011.datum969 hm0) ⟨59386, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum970 (mem296 Elkies28.K28Z011.datum970 hm1) ⟨59387, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum971 (mem296 Elkies28.K28Z011.datum971 hm2) ⟨59388, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143530

namespace Row143531
local instance : Fact (Nat.Prime 741101) := ⟨Elkies28.K28Z011.datum975.prime⟩
noncomputable def split : SplitData 741101 where
  t0 := Elkies28.K28Z011.datum975.translatedRoot
  t1 := Elkies28.K28Z011.datum976.translatedRoot
  t2 := Elkies28.K28Z011.datum977.translatedRoot
  exponent := Elkies28.K28Z011.datum975.exponent
  root0 := Elkies28.K28Z011.datum975.root
  root1 := Elkies28.K28Z011.datum976.root
  root2 := Elkies28.K28Z011.datum977.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143531)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59392, by decide⟩ ⟨59393, by decide⟩ ⟨59394, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143531) = [(59392, 2), (59393, 2), (59394, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum975 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum976 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum977 ∈ Elkies28.K28C296.rawData := by simp [Elkies28.K28C296.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum975 (mem296 Elkies28.K28Z011.datum975 hm0) ⟨59392, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum976 (mem296 Elkies28.K28Z011.datum976 hm1) ⟨59393, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum977 (mem296 Elkies28.K28Z011.datum977 hm2) ⟨59394, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143531

namespace Row143532
local instance : Fact (Nat.Prime 741229) := ⟨Elkies28.K28Z011.datum984.prime⟩
noncomputable def split : SplitData 741229 where
  t0 := Elkies28.K28Z011.datum984.translatedRoot
  t1 := Elkies28.K28Z011.datum985.translatedRoot
  t2 := Elkies28.K28Z011.datum986.translatedRoot
  exponent := Elkies28.K28Z011.datum984.exponent
  root0 := Elkies28.K28Z011.datum984.root
  root1 := Elkies28.K28Z011.datum985.root
  root2 := Elkies28.K28Z011.datum986.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143532)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59401, by decide⟩ ⟨59402, by decide⟩ ⟨59403, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143532) = [(59401, 2), (59402, 2), (59403, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum984 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum985 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum986 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum984 (mem297 Elkies28.K28Z011.datum984 hm0) ⟨59401, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum985 (mem297 Elkies28.K28Z011.datum985 hm1) ⟨59402, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum986 (mem297 Elkies28.K28Z011.datum986 hm2) ⟨59403, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143532

namespace Row143533
local instance : Fact (Nat.Prime 741337) := ⟨Elkies28.K28Z011.datum989.prime⟩
noncomputable def split : SplitData 741337 where
  t0 := Elkies28.K28Z011.datum989.translatedRoot
  t1 := Elkies28.K28Z011.datum990.translatedRoot
  t2 := Elkies28.K28Z011.datum991.translatedRoot
  exponent := Elkies28.K28Z011.datum989.exponent
  root0 := Elkies28.K28Z011.datum989.root
  root1 := Elkies28.K28Z011.datum990.root
  root2 := Elkies28.K28Z011.datum991.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143533)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59406, by decide⟩ ⟨59407, by decide⟩ ⟨59408, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143533) = [(59406, 2), (59407, 2), (59408, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum989 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum990 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum991 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum989 (mem297 Elkies28.K28Z011.datum989 hm0) ⟨59406, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum990 (mem297 Elkies28.K28Z011.datum990 hm1) ⟨59407, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum991 (mem297 Elkies28.K28Z011.datum991 hm2) ⟨59408, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143533

namespace Row143534
local instance : Fact (Nat.Prime 741457) := ⟨Elkies28.K28Z011.datum998.prime⟩
noncomputable def split : SplitData 741457 where
  t0 := Elkies28.K28Z011.datum998.translatedRoot
  t1 := Elkies28.K28Z011.datum999.translatedRoot
  t2 := Elkies28.K28Z012.datum000.translatedRoot
  exponent := Elkies28.K28Z011.datum998.exponent
  root0 := Elkies28.K28Z011.datum998.root
  root1 := Elkies28.K28Z011.datum999.root
  root2 := Elkies28.K28Z012.datum000.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143534)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59415, by decide⟩ ⟨59416, by decide⟩ ⟨59417, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143534) = [(59415, 2), (59416, 2), (59417, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum998 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum999 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum000 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z011.datum998 (mem297 Elkies28.K28Z011.datum998 hm0) ⟨59415, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z011.datum999 (mem297 Elkies28.K28Z011.datum999 hm1) ⟨59416, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum000 (mem297 Elkies28.K28Z012.datum000 hm2) ⟨59417, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143534

namespace Row143535
local instance : Fact (Nat.Prime 741467) := ⟨Elkies28.K28Z012.datum001.prime⟩
noncomputable def split : SplitData 741467 where
  t0 := Elkies28.K28Z012.datum001.translatedRoot
  t1 := Elkies28.K28Z012.datum002.translatedRoot
  t2 := Elkies28.K28Z012.datum003.translatedRoot
  exponent := Elkies28.K28Z012.datum001.exponent
  root0 := Elkies28.K28Z012.datum001.root
  root1 := Elkies28.K28Z012.datum002.root
  root2 := Elkies28.K28Z012.datum003.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143535)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59418, by decide⟩ ⟨59419, by decide⟩ ⟨59420, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143535) = [(59418, 2), (59419, 2), (59420, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum001 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum002 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum003 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum001 (mem297 Elkies28.K28Z012.datum001 hm0) ⟨59418, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum002 (mem297 Elkies28.K28Z012.datum002 hm1) ⟨59419, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum003 (mem297 Elkies28.K28Z012.datum003 hm2) ⟨59420, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143535

namespace Row143536
local instance : Fact (Nat.Prime 741509) := ⟨Elkies28.K28Z012.datum007.prime⟩
noncomputable def split : SplitData 741509 where
  t0 := Elkies28.K28Z012.datum007.translatedRoot
  t1 := Elkies28.K28Z012.datum008.translatedRoot
  t2 := Elkies28.K28Z012.datum009.translatedRoot
  exponent := Elkies28.K28Z012.datum007.exponent
  root0 := Elkies28.K28Z012.datum007.root
  root1 := Elkies28.K28Z012.datum008.root
  root2 := Elkies28.K28Z012.datum009.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143536)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59424, by decide⟩ ⟨59425, by decide⟩ ⟨59426, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143536) = [(59424, 2), (59425, 2), (59426, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum007 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum008 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum009 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum007 (mem297 Elkies28.K28Z012.datum007 hm0) ⟨59424, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum008 (mem297 Elkies28.K28Z012.datum008 hm1) ⟨59425, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum009 (mem297 Elkies28.K28Z012.datum009 hm2) ⟨59426, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143536

namespace Row143537
local instance : Fact (Nat.Prime 741569) := ⟨Elkies28.K28Z012.datum010.prime⟩
noncomputable def split : SplitData 741569 where
  t0 := Elkies28.K28Z012.datum010.translatedRoot
  t1 := Elkies28.K28Z012.datum011.translatedRoot
  t2 := Elkies28.K28Z012.datum012.translatedRoot
  exponent := Elkies28.K28Z012.datum010.exponent
  root0 := Elkies28.K28Z012.datum010.root
  root1 := Elkies28.K28Z012.datum011.root
  root2 := Elkies28.K28Z012.datum012.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143537)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59427, by decide⟩ ⟨59428, by decide⟩ ⟨59429, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143537) = [(59427, 2), (59428, 2), (59429, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum010 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum011 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum012 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum010 (mem297 Elkies28.K28Z012.datum010 hm0) ⟨59427, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum011 (mem297 Elkies28.K28Z012.datum011 hm1) ⟨59428, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum012 (mem297 Elkies28.K28Z012.datum012 hm2) ⟨59429, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143537

namespace Row143538
local instance : Fact (Nat.Prime 741599) := ⟨Elkies28.K28Z012.datum013.prime⟩
noncomputable def split : SplitData 741599 where
  t0 := Elkies28.K28Z012.datum013.translatedRoot
  t1 := Elkies28.K28Z012.datum014.translatedRoot
  t2 := Elkies28.K28Z012.datum015.translatedRoot
  exponent := Elkies28.K28Z012.datum013.exponent
  root0 := Elkies28.K28Z012.datum013.root
  root1 := Elkies28.K28Z012.datum014.root
  root2 := Elkies28.K28Z012.datum015.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143538)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59430, by decide⟩ ⟨59431, by decide⟩ ⟨59432, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143538) = [(59430, 2), (59431, 2), (59432, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum013 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum014 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum015 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum013 (mem297 Elkies28.K28Z012.datum013 hm0) ⟨59430, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum014 (mem297 Elkies28.K28Z012.datum014 hm1) ⟨59431, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum015 (mem297 Elkies28.K28Z012.datum015 hm2) ⟨59432, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143538

namespace Row143539
local instance : Fact (Nat.Prime 741683) := ⟨Elkies28.K28Z012.datum019.prime⟩
noncomputable def split : SplitData 741683 where
  t0 := Elkies28.K28Z012.datum019.translatedRoot
  t1 := Elkies28.K28Z012.datum020.translatedRoot
  t2 := Elkies28.K28Z012.datum021.translatedRoot
  exponent := Elkies28.K28Z012.datum019.exponent
  root0 := Elkies28.K28Z012.datum019.root
  root1 := Elkies28.K28Z012.datum020.root
  root2 := Elkies28.K28Z012.datum021.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143539)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59436, by decide⟩ ⟨59437, by decide⟩ ⟨59438, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143539) = [(59436, 2), (59437, 2), (59438, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum019 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum020 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum021 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum019 (mem297 Elkies28.K28Z012.datum019 hm0) ⟨59436, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum020 (mem297 Elkies28.K28Z012.datum020 hm1) ⟨59437, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum021 (mem297 Elkies28.K28Z012.datum021 hm2) ⟨59438, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143539

namespace Row143540
local instance : Fact (Nat.Prime 741721) := ⟨Elkies28.K28Z012.datum024.prime⟩
noncomputable def split : SplitData 741721 where
  t0 := Elkies28.K28Z012.datum024.translatedRoot
  t1 := Elkies28.K28Z012.datum025.translatedRoot
  t2 := Elkies28.K28Z012.datum026.translatedRoot
  exponent := Elkies28.K28Z012.datum024.exponent
  root0 := Elkies28.K28Z012.datum024.root
  root1 := Elkies28.K28Z012.datum025.root
  root2 := Elkies28.K28Z012.datum026.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143540)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59441, by decide⟩ ⟨59442, by decide⟩ ⟨59443, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143540) = [(59441, 2), (59442, 2), (59443, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum024 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum025 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum026 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum024 (mem297 Elkies28.K28Z012.datum024 hm0) ⟨59441, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum025 (mem297 Elkies28.K28Z012.datum025 hm1) ⟨59442, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum026 (mem297 Elkies28.K28Z012.datum026 hm2) ⟨59443, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143540

namespace Row143541
local instance : Fact (Nat.Prime 741827) := ⟨Elkies28.K28Z012.datum029.prime⟩
noncomputable def split : SplitData 741827 where
  t0 := Elkies28.K28Z012.datum029.translatedRoot
  t1 := Elkies28.K28Z012.datum030.translatedRoot
  t2 := Elkies28.K28Z012.datum031.translatedRoot
  exponent := Elkies28.K28Z012.datum029.exponent
  root0 := Elkies28.K28Z012.datum029.root
  root1 := Elkies28.K28Z012.datum030.root
  root2 := Elkies28.K28Z012.datum031.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143541)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59446, by decide⟩ ⟨59447, by decide⟩ ⟨59448, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143541) = [(59446, 2), (59447, 2), (59448, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum029 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum030 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum031 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum029 (mem297 Elkies28.K28Z012.datum029 hm0) ⟨59446, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum030 (mem297 Elkies28.K28Z012.datum030 hm1) ⟨59447, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum031 (mem297 Elkies28.K28Z012.datum031 hm2) ⟨59448, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143541

namespace Row143542
local instance : Fact (Nat.Prime 741857) := ⟨Elkies28.K28Z012.datum033.prime⟩
noncomputable def split : SplitData 741857 where
  t0 := Elkies28.K28Z012.datum033.translatedRoot
  t1 := Elkies28.K28Z012.datum034.translatedRoot
  t2 := Elkies28.K28Z012.datum035.translatedRoot
  exponent := Elkies28.K28Z012.datum033.exponent
  root0 := Elkies28.K28Z012.datum033.root
  root1 := Elkies28.K28Z012.datum034.root
  root2 := Elkies28.K28Z012.datum035.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143542)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59450, by decide⟩ ⟨59451, by decide⟩ ⟨59452, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143542) = [(59450, 2), (59451, 2), (59452, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum033 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum034 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum035 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum033 (mem297 Elkies28.K28Z012.datum033 hm0) ⟨59450, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum034 (mem297 Elkies28.K28Z012.datum034 hm1) ⟨59451, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum035 (mem297 Elkies28.K28Z012.datum035 hm2) ⟨59452, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143542

namespace Row143543
local instance : Fact (Nat.Prime 741869) := ⟨Elkies28.K28Z012.datum037.prime⟩
noncomputable def split : SplitData 741869 where
  t0 := Elkies28.K28Z012.datum037.translatedRoot
  t1 := Elkies28.K28Z012.datum038.translatedRoot
  t2 := Elkies28.K28Z012.datum039.translatedRoot
  exponent := Elkies28.K28Z012.datum037.exponent
  root0 := Elkies28.K28Z012.datum037.root
  root1 := Elkies28.K28Z012.datum038.root
  root2 := Elkies28.K28Z012.datum039.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143543)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59454, by decide⟩ ⟨59455, by decide⟩ ⟨59456, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143543) = [(59454, 2), (59455, 2), (59456, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum037 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum038 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum039 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum037 (mem297 Elkies28.K28Z012.datum037 hm0) ⟨59454, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum038 (mem297 Elkies28.K28Z012.datum038 hm1) ⟨59455, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum039 (mem297 Elkies28.K28Z012.datum039 hm2) ⟨59456, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143543

namespace Row143544
local instance : Fact (Nat.Prime 741929) := ⟨Elkies28.K28Z012.datum041.prime⟩
noncomputable def split : SplitData 741929 where
  t0 := Elkies28.K28Z012.datum041.translatedRoot
  t1 := Elkies28.K28Z012.datum042.translatedRoot
  t2 := Elkies28.K28Z012.datum043.translatedRoot
  exponent := Elkies28.K28Z012.datum041.exponent
  root0 := Elkies28.K28Z012.datum041.root
  root1 := Elkies28.K28Z012.datum042.root
  root2 := Elkies28.K28Z012.datum043.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143544)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59458, by decide⟩ ⟨59459, by decide⟩ ⟨59460, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143544) = [(59458, 2), (59459, 2), (59460, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum041 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum042 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum043 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum041 (mem297 Elkies28.K28Z012.datum041 hm0) ⟨59458, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum042 (mem297 Elkies28.K28Z012.datum042 hm1) ⟨59459, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum043 (mem297 Elkies28.K28Z012.datum043 hm2) ⟨59460, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143544

namespace Row143545
local instance : Fact (Nat.Prime 742117) := ⟨Elkies28.K28Z012.datum051.prime⟩
noncomputable def split : SplitData 742117 where
  t0 := Elkies28.K28Z012.datum051.translatedRoot
  t1 := Elkies28.K28Z012.datum052.translatedRoot
  t2 := Elkies28.K28Z012.datum053.translatedRoot
  exponent := Elkies28.K28Z012.datum051.exponent
  root0 := Elkies28.K28Z012.datum051.root
  root1 := Elkies28.K28Z012.datum052.root
  root2 := Elkies28.K28Z012.datum053.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143545)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59468, by decide⟩ ⟨59469, by decide⟩ ⟨59470, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143545) = [(59468, 2), (59469, 2), (59470, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum051 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum052 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum053 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum051 (mem297 Elkies28.K28Z012.datum051 hm0) ⟨59468, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum052 (mem297 Elkies28.K28Z012.datum052 hm1) ⟨59469, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum053 (mem297 Elkies28.K28Z012.datum053 hm2) ⟨59470, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143545

namespace Row143546
local instance : Fact (Nat.Prime 742201) := ⟨Elkies28.K28Z012.datum058.prime⟩
noncomputable def split : SplitData 742201 where
  t0 := Elkies28.K28Z012.datum058.translatedRoot
  t1 := Elkies28.K28Z012.datum059.translatedRoot
  t2 := Elkies28.K28Z012.datum060.translatedRoot
  exponent := Elkies28.K28Z012.datum058.exponent
  root0 := Elkies28.K28Z012.datum058.root
  root1 := Elkies28.K28Z012.datum059.root
  root2 := Elkies28.K28Z012.datum060.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143546)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59475, by decide⟩ ⟨59476, by decide⟩ ⟨59477, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143546) = [(59475, 2), (59476, 2), (59477, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum058 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum059 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum060 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum058 (mem297 Elkies28.K28Z012.datum058 hm0) ⟨59475, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum059 (mem297 Elkies28.K28Z012.datum059 hm1) ⟨59476, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum060 (mem297 Elkies28.K28Z012.datum060 hm2) ⟨59477, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143546

namespace Row143547
local instance : Fact (Nat.Prime 742369) := ⟨Elkies28.K28Z012.datum070.prime⟩
noncomputable def split : SplitData 742369 where
  t0 := Elkies28.K28Z012.datum070.translatedRoot
  t1 := Elkies28.K28Z012.datum071.translatedRoot
  t2 := Elkies28.K28Z012.datum072.translatedRoot
  exponent := Elkies28.K28Z012.datum070.exponent
  root0 := Elkies28.K28Z012.datum070.root
  root1 := Elkies28.K28Z012.datum071.root
  root2 := Elkies28.K28Z012.datum072.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143547)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨59487, by decide⟩ ⟨59488, by decide⟩ ⟨59489, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143547) = [(59487, 2), (59488, 2), (59489, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum070 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum071 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum072 ∈ Elkies28.K28C297.rawData := by simp [Elkies28.K28C297.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z012.datum070 (mem297 Elkies28.K28Z012.datum070 hm0) ⟨59487, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum071 (mem297 Elkies28.K28Z012.datum071 hm1) ⟨59488, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z012.datum072 (mem297 Elkies28.K28Z012.datum072 hm2) ⟨59489, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143547

def part000 : List (Fin 149155) := [rowFin 143448, rowFin 143449, rowFin 143450, rowFin 143451, rowFin 143452, rowFin 143453, rowFin 143454, rowFin 143455, rowFin 143456, rowFin 143457]

def part001 : List (Fin 149155) := [rowFin 143458, rowFin 143459, rowFin 143460, rowFin 143461, rowFin 143462, rowFin 143463, rowFin 143464, rowFin 143465, rowFin 143466, rowFin 143467]

def part002 : List (Fin 149155) := [rowFin 143468, rowFin 143469, rowFin 143470, rowFin 143471, rowFin 143472, rowFin 143473, rowFin 143474, rowFin 143475, rowFin 143476, rowFin 143477]

def part003 : List (Fin 149155) := [rowFin 143478, rowFin 143479, rowFin 143480, rowFin 143481, rowFin 143482, rowFin 143483, rowFin 143484, rowFin 143485, rowFin 143486, rowFin 143487]

def part004 : List (Fin 149155) := [rowFin 143488, rowFin 143489, rowFin 143490, rowFin 143491, rowFin 143492, rowFin 143493, rowFin 143494, rowFin 143495, rowFin 143496, rowFin 143497]

def part005 : List (Fin 149155) := [rowFin 143498, rowFin 143499, rowFin 143500, rowFin 143501, rowFin 143502, rowFin 143503, rowFin 143504, rowFin 143505, rowFin 143506, rowFin 143507]

def part006 : List (Fin 149155) := [rowFin 143508, rowFin 143509, rowFin 143510, rowFin 143511, rowFin 143512, rowFin 143513, rowFin 143514, rowFin 143515, rowFin 143516, rowFin 143517]

def part007 : List (Fin 149155) := [rowFin 143518, rowFin 143519, rowFin 143520, rowFin 143521, rowFin 143522, rowFin 143523, rowFin 143524, rowFin 143525, rowFin 143526, rowFin 143527]

def part008 : List (Fin 149155) := [rowFin 143528, rowFin 143529, rowFin 143530, rowFin 143531, rowFin 143532, rowFin 143533, rowFin 143534, rowFin 143535, rowFin 143536, rowFin 143537]

def part009 : List (Fin 149155) := [rowFin 143538, rowFin 143539, rowFin 143540, rowFin 143541, rowFin 143542, rowFin 143543, rowFin 143544, rowFin 143545, rowFin 143546, rowFin 143547]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143448.done (And.intro Row143449.done (And.intro Row143450.done (And.intro Row143451.done (And.intro Row143452.done (And.intro Row143453.done (And.intro Row143454.done (And.intro Row143455.done (And.intro Row143456.done (Row143457.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143458.done (And.intro Row143459.done (And.intro Row143460.done (And.intro Row143461.done (And.intro Row143462.done (And.intro Row143463.done (And.intro Row143464.done (And.intro Row143465.done (And.intro Row143466.done (Row143467.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143468.done (And.intro Row143469.done (And.intro Row143470.done (And.intro Row143471.done (And.intro Row143472.done (And.intro Row143473.done (And.intro Row143474.done (And.intro Row143475.done (And.intro Row143476.done (Row143477.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143478.done (And.intro Row143479.done (And.intro Row143480.done (And.intro Row143481.done (And.intro Row143482.done (And.intro Row143483.done (And.intro Row143484.done (And.intro Row143485.done (And.intro Row143486.done (Row143487.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143488.done (And.intro Row143489.done (And.intro Row143490.done (And.intro Row143491.done (And.intro Row143492.done (And.intro Row143493.done (And.intro Row143494.done (And.intro Row143495.done (And.intro Row143496.done (Row143497.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143498.done (And.intro Row143499.done (And.intro Row143500.done (And.intro Row143501.done (And.intro Row143502.done (And.intro Row143503.done (And.intro Row143504.done (And.intro Row143505.done (And.intro Row143506.done (Row143507.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143508.done (And.intro Row143509.done (And.intro Row143510.done (And.intro Row143511.done (And.intro Row143512.done (And.intro Row143513.done (And.intro Row143514.done (And.intro Row143515.done (And.intro Row143516.done (Row143517.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143518.done (And.intro Row143519.done (And.intro Row143520.done (And.intro Row143521.done (And.intro Row143522.done (And.intro Row143523.done (And.intro Row143524.done (And.intro Row143525.done (And.intro Row143526.done (Row143527.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143528.done (And.intro Row143529.done (And.intro Row143530.done (And.intro Row143531.done (And.intro Row143532.done (And.intro Row143533.done (And.intro Row143534.done (And.intro Row143535.done (And.intro Row143536.done (Row143537.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143538.done (And.intro Row143539.done (And.intro Row143540.done (And.intro Row143541.done (And.intro Row143542.done (And.intro Row143543.done (And.intro Row143544.done (And.intro Row143545.done (And.intro Row143546.done (Row143547.done)))))))))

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
end Elkies28.ScalarShards.G099
