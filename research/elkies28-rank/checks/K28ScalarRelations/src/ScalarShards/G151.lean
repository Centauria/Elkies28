import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Z042
import roots.K28Z043

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G151
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem449 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C449.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N007.rawData,
    Elkies28.K28T00N056.rawData, List.mem_append]
  exact (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))

private lemma mem450 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C450.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N007.rawData,
    Elkies28.K28T00N056.rawData, List.mem_append]
  exact (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))

private lemma mem451 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C451.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N007.rawData,
    Elkies28.K28T00N056.rawData, List.mem_append]
  exact (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))

private lemma mem452 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C452.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N007.rawData,
    Elkies28.K28T00N056.rawData, List.mem_append]
  exact (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))

namespace Row148648
local instance : Fact (Nat.Prime 1159027) := ⟨Elkies28.K28Z042.datum445.prime⟩
noncomputable def split : SplitData 1159027 where
  t0 := Elkies28.K28Z042.datum445.translatedRoot
  t1 := Elkies28.K28Z042.datum446.translatedRoot
  t2 := Elkies28.K28Z042.datum447.translatedRoot
  exponent := Elkies28.K28Z042.datum445.exponent
  root0 := Elkies28.K28Z042.datum445.root
  root1 := Elkies28.K28Z042.datum446.root
  root2 := Elkies28.K28Z042.datum447.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148648)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89862, by decide⟩ ⟨89863, by decide⟩ ⟨89864, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148648) = [(89862, 2), (89863, 2), (89864, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum445 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum446 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum447 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum445 (mem449 Elkies28.K28Z042.datum445 hm0) ⟨89862, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum446 (mem449 Elkies28.K28Z042.datum446 hm1) ⟨89863, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum447 (mem449 Elkies28.K28Z042.datum447 hm2) ⟨89864, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148648

namespace Row148649
local instance : Fact (Nat.Prime 1159087) := ⟨Elkies28.K28Z042.datum451.prime⟩
noncomputable def split : SplitData 1159087 where
  t0 := Elkies28.K28Z042.datum451.translatedRoot
  t1 := Elkies28.K28Z042.datum452.translatedRoot
  t2 := Elkies28.K28Z042.datum453.translatedRoot
  exponent := Elkies28.K28Z042.datum451.exponent
  root0 := Elkies28.K28Z042.datum451.root
  root1 := Elkies28.K28Z042.datum452.root
  root2 := Elkies28.K28Z042.datum453.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148649)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89868, by decide⟩ ⟨89869, by decide⟩ ⟨89870, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148649) = [(89868, 2), (89869, 2), (89870, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum451 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum452 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum453 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum451 (mem449 Elkies28.K28Z042.datum451 hm0) ⟨89868, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum452 (mem449 Elkies28.K28Z042.datum452 hm1) ⟨89869, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum453 (mem449 Elkies28.K28Z042.datum453 hm2) ⟨89870, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148649

namespace Row148650
local instance : Fact (Nat.Prime 1159153) := ⟨Elkies28.K28Z042.datum456.prime⟩
noncomputable def split : SplitData 1159153 where
  t0 := Elkies28.K28Z042.datum456.translatedRoot
  t1 := Elkies28.K28Z042.datum457.translatedRoot
  t2 := Elkies28.K28Z042.datum458.translatedRoot
  exponent := Elkies28.K28Z042.datum456.exponent
  root0 := Elkies28.K28Z042.datum456.root
  root1 := Elkies28.K28Z042.datum457.root
  root2 := Elkies28.K28Z042.datum458.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148650)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89873, by decide⟩ ⟨89874, by decide⟩ ⟨89875, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148650) = [(89873, 2), (89874, 2), (89875, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum456 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum457 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum458 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum456 (mem449 Elkies28.K28Z042.datum456 hm0) ⟨89873, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum457 (mem449 Elkies28.K28Z042.datum457 hm1) ⟨89874, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum458 (mem449 Elkies28.K28Z042.datum458 hm2) ⟨89875, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148650

namespace Row148651
local instance : Fact (Nat.Prime 1159201) := ⟨Elkies28.K28Z042.datum462.prime⟩
noncomputable def split : SplitData 1159201 where
  t0 := Elkies28.K28Z042.datum462.translatedRoot
  t1 := Elkies28.K28Z042.datum463.translatedRoot
  t2 := Elkies28.K28Z042.datum464.translatedRoot
  exponent := Elkies28.K28Z042.datum462.exponent
  root0 := Elkies28.K28Z042.datum462.root
  root1 := Elkies28.K28Z042.datum463.root
  root2 := Elkies28.K28Z042.datum464.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148651)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89879, by decide⟩ ⟨89880, by decide⟩ ⟨89881, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148651) = [(89879, 2), (89880, 2), (89881, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum462 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum463 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum464 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum462 (mem449 Elkies28.K28Z042.datum462 hm0) ⟨89879, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum463 (mem449 Elkies28.K28Z042.datum463 hm1) ⟨89880, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum464 (mem449 Elkies28.K28Z042.datum464 hm2) ⟨89881, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148651

namespace Row148652
local instance : Fact (Nat.Prime 1159303) := ⟨Elkies28.K28Z042.datum469.prime⟩
noncomputable def split : SplitData 1159303 where
  t0 := Elkies28.K28Z042.datum469.translatedRoot
  t1 := Elkies28.K28Z042.datum470.translatedRoot
  t2 := Elkies28.K28Z042.datum471.translatedRoot
  exponent := Elkies28.K28Z042.datum469.exponent
  root0 := Elkies28.K28Z042.datum469.root
  root1 := Elkies28.K28Z042.datum470.root
  root2 := Elkies28.K28Z042.datum471.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148652)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89886, by decide⟩ ⟨89887, by decide⟩ ⟨89888, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148652) = [(89886, 2), (89887, 2), (89888, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum469 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum470 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum471 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum469 (mem449 Elkies28.K28Z042.datum469 hm0) ⟨89886, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum470 (mem449 Elkies28.K28Z042.datum470 hm1) ⟨89887, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum471 (mem449 Elkies28.K28Z042.datum471 hm2) ⟨89888, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148652

namespace Row148653
local instance : Fact (Nat.Prime 1159337) := ⟨Elkies28.K28Z042.datum472.prime⟩
noncomputable def split : SplitData 1159337 where
  t0 := Elkies28.K28Z042.datum472.translatedRoot
  t1 := Elkies28.K28Z042.datum473.translatedRoot
  t2 := Elkies28.K28Z042.datum474.translatedRoot
  exponent := Elkies28.K28Z042.datum472.exponent
  root0 := Elkies28.K28Z042.datum472.root
  root1 := Elkies28.K28Z042.datum473.root
  root2 := Elkies28.K28Z042.datum474.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148653)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89889, by decide⟩ ⟨89890, by decide⟩ ⟨89891, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148653) = [(89889, 2), (89890, 2), (89891, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum472 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum473 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum474 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum472 (mem449 Elkies28.K28Z042.datum472 hm0) ⟨89889, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum473 (mem449 Elkies28.K28Z042.datum473 hm1) ⟨89890, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum474 (mem449 Elkies28.K28Z042.datum474 hm2) ⟨89891, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148653

namespace Row148654
local instance : Fact (Nat.Prime 1159397) := ⟨Elkies28.K28Z042.datum478.prime⟩
noncomputable def split : SplitData 1159397 where
  t0 := Elkies28.K28Z042.datum478.translatedRoot
  t1 := Elkies28.K28Z042.datum479.translatedRoot
  t2 := Elkies28.K28Z042.datum480.translatedRoot
  exponent := Elkies28.K28Z042.datum478.exponent
  root0 := Elkies28.K28Z042.datum478.root
  root1 := Elkies28.K28Z042.datum479.root
  root2 := Elkies28.K28Z042.datum480.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148654)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89895, by decide⟩ ⟨89896, by decide⟩ ⟨89897, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148654) = [(89895, 2), (89896, 2), (89897, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum478 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum479 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum480 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum478 (mem449 Elkies28.K28Z042.datum478 hm0) ⟨89895, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum479 (mem449 Elkies28.K28Z042.datum479 hm1) ⟨89896, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum480 (mem449 Elkies28.K28Z042.datum480 hm2) ⟨89897, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148654

namespace Row148655
local instance : Fact (Nat.Prime 1159447) := ⟨Elkies28.K28Z042.datum483.prime⟩
noncomputable def split : SplitData 1159447 where
  t0 := Elkies28.K28Z042.datum483.translatedRoot
  t1 := Elkies28.K28Z042.datum484.translatedRoot
  t2 := Elkies28.K28Z042.datum485.translatedRoot
  exponent := Elkies28.K28Z042.datum483.exponent
  root0 := Elkies28.K28Z042.datum483.root
  root1 := Elkies28.K28Z042.datum484.root
  root2 := Elkies28.K28Z042.datum485.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148655)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89900, by decide⟩ ⟨89901, by decide⟩ ⟨89902, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148655) = [(89900, 2), (89901, 2), (89902, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum483 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum484 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum485 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum483 (mem449 Elkies28.K28Z042.datum483 hm0) ⟨89900, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum484 (mem449 Elkies28.K28Z042.datum484 hm1) ⟨89901, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum485 (mem449 Elkies28.K28Z042.datum485 hm2) ⟨89902, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148655

namespace Row148656
local instance : Fact (Nat.Prime 1159861) := ⟨Elkies28.K28Z042.datum499.prime⟩
noncomputable def split : SplitData 1159861 where
  t0 := Elkies28.K28Z042.datum499.translatedRoot
  t1 := Elkies28.K28Z042.datum500.translatedRoot
  t2 := Elkies28.K28Z042.datum501.translatedRoot
  exponent := Elkies28.K28Z042.datum499.exponent
  root0 := Elkies28.K28Z042.datum499.root
  root1 := Elkies28.K28Z042.datum500.root
  root2 := Elkies28.K28Z042.datum501.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148656)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89916, by decide⟩ ⟨89917, by decide⟩ ⟨89918, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148656) = [(89916, 2), (89917, 2), (89918, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum499 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum500 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum501 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum499 (mem449 Elkies28.K28Z042.datum499 hm0) ⟨89916, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum500 (mem449 Elkies28.K28Z042.datum500 hm1) ⟨89917, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum501 (mem449 Elkies28.K28Z042.datum501 hm2) ⟨89918, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148656

namespace Row148657
local instance : Fact (Nat.Prime 1159909) := ⟨Elkies28.K28Z042.datum504.prime⟩
noncomputable def split : SplitData 1159909 where
  t0 := Elkies28.K28Z042.datum504.translatedRoot
  t1 := Elkies28.K28Z042.datum505.translatedRoot
  t2 := Elkies28.K28Z042.datum506.translatedRoot
  exponent := Elkies28.K28Z042.datum504.exponent
  root0 := Elkies28.K28Z042.datum504.root
  root1 := Elkies28.K28Z042.datum505.root
  root2 := Elkies28.K28Z042.datum506.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148657)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89921, by decide⟩ ⟨89922, by decide⟩ ⟨89923, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148657) = [(89921, 2), (89922, 2), (89923, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum504 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum505 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum506 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum504 (mem449 Elkies28.K28Z042.datum504 hm0) ⟨89921, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum505 (mem449 Elkies28.K28Z042.datum505 hm1) ⟨89922, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum506 (mem449 Elkies28.K28Z042.datum506 hm2) ⟨89923, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148657

namespace Row148658
local instance : Fact (Nat.Prime 1159981) := ⟨Elkies28.K28Z042.datum508.prime⟩
noncomputable def split : SplitData 1159981 where
  t0 := Elkies28.K28Z042.datum508.translatedRoot
  t1 := Elkies28.K28Z042.datum509.translatedRoot
  t2 := Elkies28.K28Z042.datum510.translatedRoot
  exponent := Elkies28.K28Z042.datum508.exponent
  root0 := Elkies28.K28Z042.datum508.root
  root1 := Elkies28.K28Z042.datum509.root
  root2 := Elkies28.K28Z042.datum510.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148658)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89925, by decide⟩ ⟨89926, by decide⟩ ⟨89927, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148658) = [(89925, 2), (89926, 2), (89927, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum508 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum509 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum510 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum508 (mem449 Elkies28.K28Z042.datum508 hm0) ⟨89925, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum509 (mem449 Elkies28.K28Z042.datum509 hm1) ⟨89926, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum510 (mem449 Elkies28.K28Z042.datum510 hm2) ⟨89927, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148658

namespace Row148659
local instance : Fact (Nat.Prime 1159993) := ⟨Elkies28.K28Z042.datum511.prime⟩
noncomputable def split : SplitData 1159993 where
  t0 := Elkies28.K28Z042.datum511.translatedRoot
  t1 := Elkies28.K28Z042.datum512.translatedRoot
  t2 := Elkies28.K28Z042.datum513.translatedRoot
  exponent := Elkies28.K28Z042.datum511.exponent
  root0 := Elkies28.K28Z042.datum511.root
  root1 := Elkies28.K28Z042.datum512.root
  root2 := Elkies28.K28Z042.datum513.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148659)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89928, by decide⟩ ⟨89929, by decide⟩ ⟨89930, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148659) = [(89928, 2), (89929, 2), (89930, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum511 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum512 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum513 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum511 (mem449 Elkies28.K28Z042.datum511 hm0) ⟨89928, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum512 (mem449 Elkies28.K28Z042.datum512 hm1) ⟨89929, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum513 (mem449 Elkies28.K28Z042.datum513 hm2) ⟨89930, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148659

namespace Row148660
local instance : Fact (Nat.Prime 1160039) := ⟨Elkies28.K28Z042.datum516.prime⟩
noncomputable def split : SplitData 1160039 where
  t0 := Elkies28.K28Z042.datum516.translatedRoot
  t1 := Elkies28.K28Z042.datum517.translatedRoot
  t2 := Elkies28.K28Z042.datum518.translatedRoot
  exponent := Elkies28.K28Z042.datum516.exponent
  root0 := Elkies28.K28Z042.datum516.root
  root1 := Elkies28.K28Z042.datum517.root
  root2 := Elkies28.K28Z042.datum518.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148660)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89933, by decide⟩ ⟨89934, by decide⟩ ⟨89935, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148660) = [(89933, 2), (89934, 2), (89935, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum516 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum517 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum518 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum516 (mem449 Elkies28.K28Z042.datum516 hm0) ⟨89933, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum517 (mem449 Elkies28.K28Z042.datum517 hm1) ⟨89934, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum518 (mem449 Elkies28.K28Z042.datum518 hm2) ⟨89935, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148660

namespace Row148661
local instance : Fact (Nat.Prime 1160147) := ⟨Elkies28.K28Z042.datum523.prime⟩
noncomputable def split : SplitData 1160147 where
  t0 := Elkies28.K28Z042.datum523.translatedRoot
  t1 := Elkies28.K28Z042.datum524.translatedRoot
  t2 := Elkies28.K28Z042.datum525.translatedRoot
  exponent := Elkies28.K28Z042.datum523.exponent
  root0 := Elkies28.K28Z042.datum523.root
  root1 := Elkies28.K28Z042.datum524.root
  root2 := Elkies28.K28Z042.datum525.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148661)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89940, by decide⟩ ⟨89941, by decide⟩ ⟨89942, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148661) = [(89940, 2), (89941, 2), (89942, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum523 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum524 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum525 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum523 (mem449 Elkies28.K28Z042.datum523 hm0) ⟨89940, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum524 (mem449 Elkies28.K28Z042.datum524 hm1) ⟨89941, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum525 (mem449 Elkies28.K28Z042.datum525 hm2) ⟨89942, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148661

namespace Row148662
local instance : Fact (Nat.Prime 1160213) := ⟨Elkies28.K28Z042.datum528.prime⟩
noncomputable def split : SplitData 1160213 where
  t0 := Elkies28.K28Z042.datum528.translatedRoot
  t1 := Elkies28.K28Z042.datum529.translatedRoot
  t2 := Elkies28.K28Z042.datum530.translatedRoot
  exponent := Elkies28.K28Z042.datum528.exponent
  root0 := Elkies28.K28Z042.datum528.root
  root1 := Elkies28.K28Z042.datum529.root
  root2 := Elkies28.K28Z042.datum530.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148662)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89945, by decide⟩ ⟨89946, by decide⟩ ⟨89947, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148662) = [(89945, 2), (89946, 2), (89947, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum528 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum529 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum530 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum528 (mem449 Elkies28.K28Z042.datum528 hm0) ⟨89945, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum529 (mem449 Elkies28.K28Z042.datum529 hm1) ⟨89946, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum530 (mem449 Elkies28.K28Z042.datum530 hm2) ⟨89947, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148662

namespace Row148663
local instance : Fact (Nat.Prime 1160279) := ⟨Elkies28.K28Z042.datum534.prime⟩
noncomputable def split : SplitData 1160279 where
  t0 := Elkies28.K28Z042.datum534.translatedRoot
  t1 := Elkies28.K28Z042.datum535.translatedRoot
  t2 := Elkies28.K28Z042.datum536.translatedRoot
  exponent := Elkies28.K28Z042.datum534.exponent
  root0 := Elkies28.K28Z042.datum534.root
  root1 := Elkies28.K28Z042.datum535.root
  root2 := Elkies28.K28Z042.datum536.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148663)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89951, by decide⟩ ⟨89952, by decide⟩ ⟨89953, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148663) = [(89951, 2), (89952, 2), (89953, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum534 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum535 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum536 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum534 (mem449 Elkies28.K28Z042.datum534 hm0) ⟨89951, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum535 (mem449 Elkies28.K28Z042.datum535 hm1) ⟨89952, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum536 (mem449 Elkies28.K28Z042.datum536 hm2) ⟨89953, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148663

namespace Row148664
local instance : Fact (Nat.Prime 1160297) := ⟨Elkies28.K28Z042.datum537.prime⟩
noncomputable def split : SplitData 1160297 where
  t0 := Elkies28.K28Z042.datum537.translatedRoot
  t1 := Elkies28.K28Z042.datum538.translatedRoot
  t2 := Elkies28.K28Z042.datum539.translatedRoot
  exponent := Elkies28.K28Z042.datum537.exponent
  root0 := Elkies28.K28Z042.datum537.root
  root1 := Elkies28.K28Z042.datum538.root
  root2 := Elkies28.K28Z042.datum539.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148664)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89954, by decide⟩ ⟨89955, by decide⟩ ⟨89956, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148664) = [(89954, 2), (89955, 2), (89956, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum537 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum538 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum539 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum537 (mem449 Elkies28.K28Z042.datum537 hm0) ⟨89954, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum538 (mem449 Elkies28.K28Z042.datum538 hm1) ⟨89955, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum539 (mem449 Elkies28.K28Z042.datum539 hm2) ⟨89956, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148664

namespace Row148665
local instance : Fact (Nat.Prime 1160309) := ⟨Elkies28.K28Z042.datum541.prime⟩
noncomputable def split : SplitData 1160309 where
  t0 := Elkies28.K28Z042.datum541.translatedRoot
  t1 := Elkies28.K28Z042.datum542.translatedRoot
  t2 := Elkies28.K28Z042.datum543.translatedRoot
  exponent := Elkies28.K28Z042.datum541.exponent
  root0 := Elkies28.K28Z042.datum541.root
  root1 := Elkies28.K28Z042.datum542.root
  root2 := Elkies28.K28Z042.datum543.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148665)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89958, by decide⟩ ⟨89959, by decide⟩ ⟨89960, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148665) = [(89958, 2), (89959, 2), (89960, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum541 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum542 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum543 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum541 (mem449 Elkies28.K28Z042.datum541 hm0) ⟨89958, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum542 (mem449 Elkies28.K28Z042.datum542 hm1) ⟨89959, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum543 (mem449 Elkies28.K28Z042.datum543 hm2) ⟨89960, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148665

namespace Row148666
local instance : Fact (Nat.Prime 1160447) := ⟨Elkies28.K28Z042.datum550.prime⟩
noncomputable def split : SplitData 1160447 where
  t0 := Elkies28.K28Z042.datum550.translatedRoot
  t1 := Elkies28.K28Z042.datum551.translatedRoot
  t2 := Elkies28.K28Z042.datum552.translatedRoot
  exponent := Elkies28.K28Z042.datum550.exponent
  root0 := Elkies28.K28Z042.datum550.root
  root1 := Elkies28.K28Z042.datum551.root
  root2 := Elkies28.K28Z042.datum552.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148666)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89967, by decide⟩ ⟨89968, by decide⟩ ⟨89969, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148666) = [(89967, 2), (89968, 2), (89969, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum550 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum551 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum552 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum550 (mem449 Elkies28.K28Z042.datum550 hm0) ⟨89967, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum551 (mem449 Elkies28.K28Z042.datum551 hm1) ⟨89968, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum552 (mem449 Elkies28.K28Z042.datum552 hm2) ⟨89969, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148666

namespace Row148667
local instance : Fact (Nat.Prime 1160479) := ⟨Elkies28.K28Z042.datum556.prime⟩
noncomputable def split : SplitData 1160479 where
  t0 := Elkies28.K28Z042.datum556.translatedRoot
  t1 := Elkies28.K28Z042.datum557.translatedRoot
  t2 := Elkies28.K28Z042.datum558.translatedRoot
  exponent := Elkies28.K28Z042.datum556.exponent
  root0 := Elkies28.K28Z042.datum556.root
  root1 := Elkies28.K28Z042.datum557.root
  root2 := Elkies28.K28Z042.datum558.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148667)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89973, by decide⟩ ⟨89974, by decide⟩ ⟨89975, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148667) = [(89973, 2), (89974, 2), (89975, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum556 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum557 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum558 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum556 (mem449 Elkies28.K28Z042.datum556 hm0) ⟨89973, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum557 (mem449 Elkies28.K28Z042.datum557 hm1) ⟨89974, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum558 (mem449 Elkies28.K28Z042.datum558 hm2) ⟨89975, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148667

namespace Row148668
local instance : Fact (Nat.Prime 1160567) := ⟨Elkies28.K28Z042.datum562.prime⟩
noncomputable def split : SplitData 1160567 where
  t0 := Elkies28.K28Z042.datum562.translatedRoot
  t1 := Elkies28.K28Z042.datum563.translatedRoot
  t2 := Elkies28.K28Z042.datum564.translatedRoot
  exponent := Elkies28.K28Z042.datum562.exponent
  root0 := Elkies28.K28Z042.datum562.root
  root1 := Elkies28.K28Z042.datum563.root
  root2 := Elkies28.K28Z042.datum564.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148668)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89979, by decide⟩ ⟨89980, by decide⟩ ⟨89981, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148668) = [(89979, 2), (89980, 2), (89981, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum562 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum563 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum564 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum562 (mem449 Elkies28.K28Z042.datum562 hm0) ⟨89979, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum563 (mem449 Elkies28.K28Z042.datum563 hm1) ⟨89980, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum564 (mem449 Elkies28.K28Z042.datum564 hm2) ⟨89981, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148668

namespace Row148669
local instance : Fact (Nat.Prime 1160569) := ⟨Elkies28.K28Z042.datum565.prime⟩
noncomputable def split : SplitData 1160569 where
  t0 := Elkies28.K28Z042.datum565.translatedRoot
  t1 := Elkies28.K28Z042.datum566.translatedRoot
  t2 := Elkies28.K28Z042.datum567.translatedRoot
  exponent := Elkies28.K28Z042.datum565.exponent
  root0 := Elkies28.K28Z042.datum565.root
  root1 := Elkies28.K28Z042.datum566.root
  root2 := Elkies28.K28Z042.datum567.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148669)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89982, by decide⟩ ⟨89983, by decide⟩ ⟨89984, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148669) = [(89982, 2), (89983, 2), (89984, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum565 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum566 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum567 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum565 (mem449 Elkies28.K28Z042.datum565 hm0) ⟨89982, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum566 (mem449 Elkies28.K28Z042.datum566 hm1) ⟨89983, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum567 (mem449 Elkies28.K28Z042.datum567 hm2) ⟨89984, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148669

namespace Row148670
local instance : Fact (Nat.Prime 1160639) := ⟨Elkies28.K28Z042.datum571.prime⟩
noncomputable def split : SplitData 1160639 where
  t0 := Elkies28.K28Z042.datum571.translatedRoot
  t1 := Elkies28.K28Z042.datum572.translatedRoot
  t2 := Elkies28.K28Z042.datum573.translatedRoot
  exponent := Elkies28.K28Z042.datum571.exponent
  root0 := Elkies28.K28Z042.datum571.root
  root1 := Elkies28.K28Z042.datum572.root
  root2 := Elkies28.K28Z042.datum573.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148670)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89988, by decide⟩ ⟨89989, by decide⟩ ⟨89990, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148670) = [(89988, 2), (89989, 2), (89990, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum571 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum572 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum573 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum571 (mem449 Elkies28.K28Z042.datum571 hm0) ⟨89988, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum572 (mem449 Elkies28.K28Z042.datum572 hm1) ⟨89989, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum573 (mem449 Elkies28.K28Z042.datum573 hm2) ⟨89990, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148670

namespace Row148671
local instance : Fact (Nat.Prime 1160839) := ⟨Elkies28.K28Z042.datum578.prime⟩
noncomputable def split : SplitData 1160839 where
  t0 := Elkies28.K28Z042.datum578.translatedRoot
  t1 := Elkies28.K28Z042.datum579.translatedRoot
  t2 := Elkies28.K28Z042.datum580.translatedRoot
  exponent := Elkies28.K28Z042.datum578.exponent
  root0 := Elkies28.K28Z042.datum578.root
  root1 := Elkies28.K28Z042.datum579.root
  root2 := Elkies28.K28Z042.datum580.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148671)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89995, by decide⟩ ⟨89996, by decide⟩ ⟨89997, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148671) = [(89995, 2), (89996, 2), (89997, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum578 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum579 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum580 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum578 (mem449 Elkies28.K28Z042.datum578 hm0) ⟨89995, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum579 (mem449 Elkies28.K28Z042.datum579 hm1) ⟨89996, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum580 (mem449 Elkies28.K28Z042.datum580 hm2) ⟨89997, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148671

namespace Row148672
local instance : Fact (Nat.Prime 1160903) := ⟨Elkies28.K28Z042.datum582.prime⟩
noncomputable def split : SplitData 1160903 where
  t0 := Elkies28.K28Z042.datum582.translatedRoot
  t1 := Elkies28.K28Z042.datum583.translatedRoot
  t2 := Elkies28.K28Z042.datum584.translatedRoot
  exponent := Elkies28.K28Z042.datum582.exponent
  root0 := Elkies28.K28Z042.datum582.root
  root1 := Elkies28.K28Z042.datum583.root
  root2 := Elkies28.K28Z042.datum584.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148672)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89999, by decide⟩ ⟨90000, by decide⟩ ⟨90001, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148672) = [(89999, 2), (90000, 2), (90001, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum582 ∈ Elkies28.K28C449.rawData := by simp [Elkies28.K28C449.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum583 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum584 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum582 (mem449 Elkies28.K28Z042.datum582 hm0) ⟨89999, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum583 (mem450 Elkies28.K28Z042.datum583 hm1) ⟨90000, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum584 (mem450 Elkies28.K28Z042.datum584 hm2) ⟨90001, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148672

namespace Row148673
local instance : Fact (Nat.Prime 1160941) := ⟨Elkies28.K28Z042.datum587.prime⟩
noncomputable def split : SplitData 1160941 where
  t0 := Elkies28.K28Z042.datum587.translatedRoot
  t1 := Elkies28.K28Z042.datum588.translatedRoot
  t2 := Elkies28.K28Z042.datum589.translatedRoot
  exponent := Elkies28.K28Z042.datum587.exponent
  root0 := Elkies28.K28Z042.datum587.root
  root1 := Elkies28.K28Z042.datum588.root
  root2 := Elkies28.K28Z042.datum589.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148673)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90004, by decide⟩ ⟨90005, by decide⟩ ⟨90006, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148673) = [(90004, 2), (90005, 2), (90006, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum587 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum588 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum589 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum587 (mem450 Elkies28.K28Z042.datum587 hm0) ⟨90004, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum588 (mem450 Elkies28.K28Z042.datum588 hm1) ⟨90005, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum589 (mem450 Elkies28.K28Z042.datum589 hm2) ⟨90006, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148673

namespace Row148674
local instance : Fact (Nat.Prime 1160953) := ⟨Elkies28.K28Z042.datum590.prime⟩
noncomputable def split : SplitData 1160953 where
  t0 := Elkies28.K28Z042.datum590.translatedRoot
  t1 := Elkies28.K28Z042.datum591.translatedRoot
  t2 := Elkies28.K28Z042.datum592.translatedRoot
  exponent := Elkies28.K28Z042.datum590.exponent
  root0 := Elkies28.K28Z042.datum590.root
  root1 := Elkies28.K28Z042.datum591.root
  root2 := Elkies28.K28Z042.datum592.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148674)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90007, by decide⟩ ⟨90008, by decide⟩ ⟨90009, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148674) = [(90007, 2), (90008, 2), (90009, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum590 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum591 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum592 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum590 (mem450 Elkies28.K28Z042.datum590 hm0) ⟨90007, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum591 (mem450 Elkies28.K28Z042.datum591 hm1) ⟨90008, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum592 (mem450 Elkies28.K28Z042.datum592 hm2) ⟨90009, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148674

namespace Row148675
local instance : Fact (Nat.Prime 1160983) := ⟨Elkies28.K28Z042.datum594.prime⟩
noncomputable def split : SplitData 1160983 where
  t0 := Elkies28.K28Z042.datum594.translatedRoot
  t1 := Elkies28.K28Z042.datum595.translatedRoot
  t2 := Elkies28.K28Z042.datum596.translatedRoot
  exponent := Elkies28.K28Z042.datum594.exponent
  root0 := Elkies28.K28Z042.datum594.root
  root1 := Elkies28.K28Z042.datum595.root
  root2 := Elkies28.K28Z042.datum596.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148675)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90011, by decide⟩ ⟨90012, by decide⟩ ⟨90013, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148675) = [(90011, 2), (90012, 2), (90013, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum594 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum595 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum596 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum594 (mem450 Elkies28.K28Z042.datum594 hm0) ⟨90011, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum595 (mem450 Elkies28.K28Z042.datum595 hm1) ⟨90012, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum596 (mem450 Elkies28.K28Z042.datum596 hm2) ⟨90013, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148675

namespace Row148676
local instance : Fact (Nat.Prime 1161011) := ⟨Elkies28.K28Z042.datum600.prime⟩
noncomputable def split : SplitData 1161011 where
  t0 := Elkies28.K28Z042.datum600.translatedRoot
  t1 := Elkies28.K28Z042.datum601.translatedRoot
  t2 := Elkies28.K28Z042.datum602.translatedRoot
  exponent := Elkies28.K28Z042.datum600.exponent
  root0 := Elkies28.K28Z042.datum600.root
  root1 := Elkies28.K28Z042.datum601.root
  root2 := Elkies28.K28Z042.datum602.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148676)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90017, by decide⟩ ⟨90018, by decide⟩ ⟨90019, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148676) = [(90017, 2), (90018, 2), (90019, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum600 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum601 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum602 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum600 (mem450 Elkies28.K28Z042.datum600 hm0) ⟨90017, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum601 (mem450 Elkies28.K28Z042.datum601 hm1) ⟨90018, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum602 (mem450 Elkies28.K28Z042.datum602 hm2) ⟨90019, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148676

namespace Row148677
local instance : Fact (Nat.Prime 1161101) := ⟨Elkies28.K28Z042.datum607.prime⟩
noncomputable def split : SplitData 1161101 where
  t0 := Elkies28.K28Z042.datum607.translatedRoot
  t1 := Elkies28.K28Z042.datum608.translatedRoot
  t2 := Elkies28.K28Z042.datum609.translatedRoot
  exponent := Elkies28.K28Z042.datum607.exponent
  root0 := Elkies28.K28Z042.datum607.root
  root1 := Elkies28.K28Z042.datum608.root
  root2 := Elkies28.K28Z042.datum609.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148677)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90024, by decide⟩ ⟨90025, by decide⟩ ⟨90026, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148677) = [(90024, 2), (90025, 2), (90026, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum607 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum608 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum609 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum607 (mem450 Elkies28.K28Z042.datum607 hm0) ⟨90024, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum608 (mem450 Elkies28.K28Z042.datum608 hm1) ⟨90025, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum609 (mem450 Elkies28.K28Z042.datum609 hm2) ⟨90026, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148677

namespace Row148678
local instance : Fact (Nat.Prime 1161217) := ⟨Elkies28.K28Z042.datum615.prime⟩
noncomputable def split : SplitData 1161217 where
  t0 := Elkies28.K28Z042.datum615.translatedRoot
  t1 := Elkies28.K28Z042.datum616.translatedRoot
  t2 := Elkies28.K28Z042.datum617.translatedRoot
  exponent := Elkies28.K28Z042.datum615.exponent
  root0 := Elkies28.K28Z042.datum615.root
  root1 := Elkies28.K28Z042.datum616.root
  root2 := Elkies28.K28Z042.datum617.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148678)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90032, by decide⟩ ⟨90033, by decide⟩ ⟨90034, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148678) = [(90032, 2), (90033, 2), (90034, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum615 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum616 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum617 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum615 (mem450 Elkies28.K28Z042.datum615 hm0) ⟨90032, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum616 (mem450 Elkies28.K28Z042.datum616 hm1) ⟨90033, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum617 (mem450 Elkies28.K28Z042.datum617 hm2) ⟨90034, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148678

namespace Row148679
local instance : Fact (Nat.Prime 1161227) := ⟨Elkies28.K28Z042.datum618.prime⟩
noncomputable def split : SplitData 1161227 where
  t0 := Elkies28.K28Z042.datum618.translatedRoot
  t1 := Elkies28.K28Z042.datum619.translatedRoot
  t2 := Elkies28.K28Z042.datum620.translatedRoot
  exponent := Elkies28.K28Z042.datum618.exponent
  root0 := Elkies28.K28Z042.datum618.root
  root1 := Elkies28.K28Z042.datum619.root
  root2 := Elkies28.K28Z042.datum620.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148679)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90035, by decide⟩ ⟨90036, by decide⟩ ⟨90037, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148679) = [(90035, 2), (90036, 2), (90037, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum618 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum619 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum620 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum618 (mem450 Elkies28.K28Z042.datum618 hm0) ⟨90035, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum619 (mem450 Elkies28.K28Z042.datum619 hm1) ⟨90036, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum620 (mem450 Elkies28.K28Z042.datum620 hm2) ⟨90037, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148679

namespace Row148680
local instance : Fact (Nat.Prime 1161233) := ⟨Elkies28.K28Z042.datum621.prime⟩
noncomputable def split : SplitData 1161233 where
  t0 := Elkies28.K28Z042.datum621.translatedRoot
  t1 := Elkies28.K28Z042.datum622.translatedRoot
  t2 := Elkies28.K28Z042.datum623.translatedRoot
  exponent := Elkies28.K28Z042.datum621.exponent
  root0 := Elkies28.K28Z042.datum621.root
  root1 := Elkies28.K28Z042.datum622.root
  root2 := Elkies28.K28Z042.datum623.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148680)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90038, by decide⟩ ⟨90039, by decide⟩ ⟨90040, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148680) = [(90038, 2), (90039, 2), (90040, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum621 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum622 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum623 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum621 (mem450 Elkies28.K28Z042.datum621 hm0) ⟨90038, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum622 (mem450 Elkies28.K28Z042.datum622 hm1) ⟨90039, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum623 (mem450 Elkies28.K28Z042.datum623 hm2) ⟨90040, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148680

namespace Row148681
local instance : Fact (Nat.Prime 1161239) := ⟨Elkies28.K28Z042.datum624.prime⟩
noncomputable def split : SplitData 1161239 where
  t0 := Elkies28.K28Z042.datum624.translatedRoot
  t1 := Elkies28.K28Z042.datum625.translatedRoot
  t2 := Elkies28.K28Z042.datum626.translatedRoot
  exponent := Elkies28.K28Z042.datum624.exponent
  root0 := Elkies28.K28Z042.datum624.root
  root1 := Elkies28.K28Z042.datum625.root
  root2 := Elkies28.K28Z042.datum626.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148681)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90041, by decide⟩ ⟨90042, by decide⟩ ⟨90043, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148681) = [(90041, 2), (90042, 2), (90043, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum624 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum625 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum626 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum624 (mem450 Elkies28.K28Z042.datum624 hm0) ⟨90041, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum625 (mem450 Elkies28.K28Z042.datum625 hm1) ⟨90042, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum626 (mem450 Elkies28.K28Z042.datum626 hm2) ⟨90043, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148681

namespace Row148682
local instance : Fact (Nat.Prime 1161241) := ⟨Elkies28.K28Z042.datum627.prime⟩
noncomputable def split : SplitData 1161241 where
  t0 := Elkies28.K28Z042.datum627.translatedRoot
  t1 := Elkies28.K28Z042.datum628.translatedRoot
  t2 := Elkies28.K28Z042.datum629.translatedRoot
  exponent := Elkies28.K28Z042.datum627.exponent
  root0 := Elkies28.K28Z042.datum627.root
  root1 := Elkies28.K28Z042.datum628.root
  root2 := Elkies28.K28Z042.datum629.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148682)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90044, by decide⟩ ⟨90045, by decide⟩ ⟨90046, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148682) = [(90044, 2), (90045, 2), (90046, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum627 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum628 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum629 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum627 (mem450 Elkies28.K28Z042.datum627 hm0) ⟨90044, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum628 (mem450 Elkies28.K28Z042.datum628 hm1) ⟨90045, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum629 (mem450 Elkies28.K28Z042.datum629 hm2) ⟨90046, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148682

namespace Row148683
local instance : Fact (Nat.Prime 1161481) := ⟨Elkies28.K28Z042.datum637.prime⟩
noncomputable def split : SplitData 1161481 where
  t0 := Elkies28.K28Z042.datum637.translatedRoot
  t1 := Elkies28.K28Z042.datum638.translatedRoot
  t2 := Elkies28.K28Z042.datum639.translatedRoot
  exponent := Elkies28.K28Z042.datum637.exponent
  root0 := Elkies28.K28Z042.datum637.root
  root1 := Elkies28.K28Z042.datum638.root
  root2 := Elkies28.K28Z042.datum639.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148683)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90054, by decide⟩ ⟨90055, by decide⟩ ⟨90056, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148683) = [(90054, 2), (90055, 2), (90056, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum637 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum638 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum639 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum637 (mem450 Elkies28.K28Z042.datum637 hm0) ⟨90054, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum638 (mem450 Elkies28.K28Z042.datum638 hm1) ⟨90055, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum639 (mem450 Elkies28.K28Z042.datum639 hm2) ⟨90056, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148683

namespace Row148684
local instance : Fact (Nat.Prime 1161493) := ⟨Elkies28.K28Z042.datum641.prime⟩
noncomputable def split : SplitData 1161493 where
  t0 := Elkies28.K28Z042.datum641.translatedRoot
  t1 := Elkies28.K28Z042.datum642.translatedRoot
  t2 := Elkies28.K28Z042.datum643.translatedRoot
  exponent := Elkies28.K28Z042.datum641.exponent
  root0 := Elkies28.K28Z042.datum641.root
  root1 := Elkies28.K28Z042.datum642.root
  root2 := Elkies28.K28Z042.datum643.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148684)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90058, by decide⟩ ⟨90059, by decide⟩ ⟨90060, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148684) = [(90058, 2), (90059, 2), (90060, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum641 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum642 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum643 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum641 (mem450 Elkies28.K28Z042.datum641 hm0) ⟨90058, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum642 (mem450 Elkies28.K28Z042.datum642 hm1) ⟨90059, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum643 (mem450 Elkies28.K28Z042.datum643 hm2) ⟨90060, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148684

namespace Row148685
local instance : Fact (Nat.Prime 1161499) := ⟨Elkies28.K28Z042.datum644.prime⟩
noncomputable def split : SplitData 1161499 where
  t0 := Elkies28.K28Z042.datum644.translatedRoot
  t1 := Elkies28.K28Z042.datum645.translatedRoot
  t2 := Elkies28.K28Z042.datum646.translatedRoot
  exponent := Elkies28.K28Z042.datum644.exponent
  root0 := Elkies28.K28Z042.datum644.root
  root1 := Elkies28.K28Z042.datum645.root
  root2 := Elkies28.K28Z042.datum646.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148685)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90061, by decide⟩ ⟨90062, by decide⟩ ⟨90063, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148685) = [(90061, 2), (90062, 2), (90063, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum644 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum645 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum646 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum644 (mem450 Elkies28.K28Z042.datum644 hm0) ⟨90061, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum645 (mem450 Elkies28.K28Z042.datum645 hm1) ⟨90062, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum646 (mem450 Elkies28.K28Z042.datum646 hm2) ⟨90063, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148685

namespace Row148686
local instance : Fact (Nat.Prime 1161509) := ⟨Elkies28.K28Z042.datum647.prime⟩
noncomputable def split : SplitData 1161509 where
  t0 := Elkies28.K28Z042.datum647.translatedRoot
  t1 := Elkies28.K28Z042.datum648.translatedRoot
  t2 := Elkies28.K28Z042.datum649.translatedRoot
  exponent := Elkies28.K28Z042.datum647.exponent
  root0 := Elkies28.K28Z042.datum647.root
  root1 := Elkies28.K28Z042.datum648.root
  root2 := Elkies28.K28Z042.datum649.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148686)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90064, by decide⟩ ⟨90065, by decide⟩ ⟨90066, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148686) = [(90064, 2), (90065, 2), (90066, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum647 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum648 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum649 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum647 (mem450 Elkies28.K28Z042.datum647 hm0) ⟨90064, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum648 (mem450 Elkies28.K28Z042.datum648 hm1) ⟨90065, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum649 (mem450 Elkies28.K28Z042.datum649 hm2) ⟨90066, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148686

namespace Row148687
local instance : Fact (Nat.Prime 1161529) := ⟨Elkies28.K28Z042.datum650.prime⟩
noncomputable def split : SplitData 1161529 where
  t0 := Elkies28.K28Z042.datum650.translatedRoot
  t1 := Elkies28.K28Z042.datum651.translatedRoot
  t2 := Elkies28.K28Z042.datum652.translatedRoot
  exponent := Elkies28.K28Z042.datum650.exponent
  root0 := Elkies28.K28Z042.datum650.root
  root1 := Elkies28.K28Z042.datum651.root
  root2 := Elkies28.K28Z042.datum652.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148687)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90067, by decide⟩ ⟨90068, by decide⟩ ⟨90069, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148687) = [(90067, 2), (90068, 2), (90069, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum650 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum651 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum652 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum650 (mem450 Elkies28.K28Z042.datum650 hm0) ⟨90067, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum651 (mem450 Elkies28.K28Z042.datum651 hm1) ⟨90068, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum652 (mem450 Elkies28.K28Z042.datum652 hm2) ⟨90069, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148687

namespace Row148688
local instance : Fact (Nat.Prime 1161581) := ⟨Elkies28.K28Z042.datum656.prime⟩
noncomputable def split : SplitData 1161581 where
  t0 := Elkies28.K28Z042.datum656.translatedRoot
  t1 := Elkies28.K28Z042.datum657.translatedRoot
  t2 := Elkies28.K28Z042.datum658.translatedRoot
  exponent := Elkies28.K28Z042.datum656.exponent
  root0 := Elkies28.K28Z042.datum656.root
  root1 := Elkies28.K28Z042.datum657.root
  root2 := Elkies28.K28Z042.datum658.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148688)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90073, by decide⟩ ⟨90074, by decide⟩ ⟨90075, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148688) = [(90073, 2), (90074, 2), (90075, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum656 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum657 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum658 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum656 (mem450 Elkies28.K28Z042.datum656 hm0) ⟨90073, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum657 (mem450 Elkies28.K28Z042.datum657 hm1) ⟨90074, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum658 (mem450 Elkies28.K28Z042.datum658 hm2) ⟨90075, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148688

namespace Row148689
local instance : Fact (Nat.Prime 1161659) := ⟨Elkies28.K28Z042.datum661.prime⟩
noncomputable def split : SplitData 1161659 where
  t0 := Elkies28.K28Z042.datum661.translatedRoot
  t1 := Elkies28.K28Z042.datum662.translatedRoot
  t2 := Elkies28.K28Z042.datum663.translatedRoot
  exponent := Elkies28.K28Z042.datum661.exponent
  root0 := Elkies28.K28Z042.datum661.root
  root1 := Elkies28.K28Z042.datum662.root
  root2 := Elkies28.K28Z042.datum663.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148689)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90078, by decide⟩ ⟨90079, by decide⟩ ⟨90080, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148689) = [(90078, 2), (90079, 2), (90080, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum661 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum662 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum663 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum661 (mem450 Elkies28.K28Z042.datum661 hm0) ⟨90078, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum662 (mem450 Elkies28.K28Z042.datum662 hm1) ⟨90079, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum663 (mem450 Elkies28.K28Z042.datum663 hm2) ⟨90080, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148689

namespace Row148690
local instance : Fact (Nat.Prime 1161749) := ⟨Elkies28.K28Z042.datum666.prime⟩
noncomputable def split : SplitData 1161749 where
  t0 := Elkies28.K28Z042.datum666.translatedRoot
  t1 := Elkies28.K28Z042.datum667.translatedRoot
  t2 := Elkies28.K28Z042.datum668.translatedRoot
  exponent := Elkies28.K28Z042.datum666.exponent
  root0 := Elkies28.K28Z042.datum666.root
  root1 := Elkies28.K28Z042.datum667.root
  root2 := Elkies28.K28Z042.datum668.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148690)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90083, by decide⟩ ⟨90084, by decide⟩ ⟨90085, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148690) = [(90083, 2), (90084, 2), (90085, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum666 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum667 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum668 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum666 (mem450 Elkies28.K28Z042.datum666 hm0) ⟨90083, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum667 (mem450 Elkies28.K28Z042.datum667 hm1) ⟨90084, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum668 (mem450 Elkies28.K28Z042.datum668 hm2) ⟨90085, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148690

namespace Row148691
local instance : Fact (Nat.Prime 1161851) := ⟨Elkies28.K28Z042.datum676.prime⟩
noncomputable def split : SplitData 1161851 where
  t0 := Elkies28.K28Z042.datum676.translatedRoot
  t1 := Elkies28.K28Z042.datum677.translatedRoot
  t2 := Elkies28.K28Z042.datum678.translatedRoot
  exponent := Elkies28.K28Z042.datum676.exponent
  root0 := Elkies28.K28Z042.datum676.root
  root1 := Elkies28.K28Z042.datum677.root
  root2 := Elkies28.K28Z042.datum678.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148691)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90093, by decide⟩ ⟨90094, by decide⟩ ⟨90095, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148691) = [(90093, 2), (90094, 2), (90095, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum676 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum677 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum678 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum676 (mem450 Elkies28.K28Z042.datum676 hm0) ⟨90093, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum677 (mem450 Elkies28.K28Z042.datum677 hm1) ⟨90094, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum678 (mem450 Elkies28.K28Z042.datum678 hm2) ⟨90095, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148691

namespace Row148692
local instance : Fact (Nat.Prime 1161883) := ⟨Elkies28.K28Z042.datum681.prime⟩
noncomputable def split : SplitData 1161883 where
  t0 := Elkies28.K28Z042.datum681.translatedRoot
  t1 := Elkies28.K28Z042.datum682.translatedRoot
  t2 := Elkies28.K28Z042.datum683.translatedRoot
  exponent := Elkies28.K28Z042.datum681.exponent
  root0 := Elkies28.K28Z042.datum681.root
  root1 := Elkies28.K28Z042.datum682.root
  root2 := Elkies28.K28Z042.datum683.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148692)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90098, by decide⟩ ⟨90099, by decide⟩ ⟨90100, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148692) = [(90098, 2), (90099, 2), (90100, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum681 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum682 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum683 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum681 (mem450 Elkies28.K28Z042.datum681 hm0) ⟨90098, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum682 (mem450 Elkies28.K28Z042.datum682 hm1) ⟨90099, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum683 (mem450 Elkies28.K28Z042.datum683 hm2) ⟨90100, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148692

namespace Row148693
local instance : Fact (Nat.Prime 1161949) := ⟨Elkies28.K28Z042.datum685.prime⟩
noncomputable def split : SplitData 1161949 where
  t0 := Elkies28.K28Z042.datum685.translatedRoot
  t1 := Elkies28.K28Z042.datum686.translatedRoot
  t2 := Elkies28.K28Z042.datum687.translatedRoot
  exponent := Elkies28.K28Z042.datum685.exponent
  root0 := Elkies28.K28Z042.datum685.root
  root1 := Elkies28.K28Z042.datum686.root
  root2 := Elkies28.K28Z042.datum687.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148693)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90102, by decide⟩ ⟨90103, by decide⟩ ⟨90104, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148693) = [(90102, 2), (90103, 2), (90104, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum685 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum686 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum687 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum685 (mem450 Elkies28.K28Z042.datum685 hm0) ⟨90102, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum686 (mem450 Elkies28.K28Z042.datum686 hm1) ⟨90103, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum687 (mem450 Elkies28.K28Z042.datum687 hm2) ⟨90104, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148693

namespace Row148694
local instance : Fact (Nat.Prime 1162453) := ⟨Elkies28.K28Z042.datum703.prime⟩
noncomputable def split : SplitData 1162453 where
  t0 := Elkies28.K28Z042.datum703.translatedRoot
  t1 := Elkies28.K28Z042.datum704.translatedRoot
  t2 := Elkies28.K28Z042.datum705.translatedRoot
  exponent := Elkies28.K28Z042.datum703.exponent
  root0 := Elkies28.K28Z042.datum703.root
  root1 := Elkies28.K28Z042.datum704.root
  root2 := Elkies28.K28Z042.datum705.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148694)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90120, by decide⟩ ⟨90121, by decide⟩ ⟨90122, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148694) = [(90120, 2), (90121, 2), (90122, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum703 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum704 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum705 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum703 (mem450 Elkies28.K28Z042.datum703 hm0) ⟨90120, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum704 (mem450 Elkies28.K28Z042.datum704 hm1) ⟨90121, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum705 (mem450 Elkies28.K28Z042.datum705 hm2) ⟨90122, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148694

namespace Row148695
local instance : Fact (Nat.Prime 1162493) := ⟨Elkies28.K28Z042.datum708.prime⟩
noncomputable def split : SplitData 1162493 where
  t0 := Elkies28.K28Z042.datum708.translatedRoot
  t1 := Elkies28.K28Z042.datum709.translatedRoot
  t2 := Elkies28.K28Z042.datum710.translatedRoot
  exponent := Elkies28.K28Z042.datum708.exponent
  root0 := Elkies28.K28Z042.datum708.root
  root1 := Elkies28.K28Z042.datum709.root
  root2 := Elkies28.K28Z042.datum710.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148695)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90125, by decide⟩ ⟨90126, by decide⟩ ⟨90127, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148695) = [(90125, 2), (90126, 2), (90127, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum708 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum709 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum710 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum708 (mem450 Elkies28.K28Z042.datum708 hm0) ⟨90125, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum709 (mem450 Elkies28.K28Z042.datum709 hm1) ⟨90126, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum710 (mem450 Elkies28.K28Z042.datum710 hm2) ⟨90127, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148695

namespace Row148696
local instance : Fact (Nat.Prime 1162729) := ⟨Elkies28.K28Z042.datum724.prime⟩
noncomputable def split : SplitData 1162729 where
  t0 := Elkies28.K28Z042.datum724.translatedRoot
  t1 := Elkies28.K28Z042.datum725.translatedRoot
  t2 := Elkies28.K28Z042.datum726.translatedRoot
  exponent := Elkies28.K28Z042.datum724.exponent
  root0 := Elkies28.K28Z042.datum724.root
  root1 := Elkies28.K28Z042.datum725.root
  root2 := Elkies28.K28Z042.datum726.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148696)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90141, by decide⟩ ⟨90142, by decide⟩ ⟨90143, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148696) = [(90141, 2), (90142, 2), (90143, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum724 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum725 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum726 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum724 (mem450 Elkies28.K28Z042.datum724 hm0) ⟨90141, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum725 (mem450 Elkies28.K28Z042.datum725 hm1) ⟨90142, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum726 (mem450 Elkies28.K28Z042.datum726 hm2) ⟨90143, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148696

namespace Row148697
local instance : Fact (Nat.Prime 1162753) := ⟨Elkies28.K28Z042.datum729.prime⟩
noncomputable def split : SplitData 1162753 where
  t0 := Elkies28.K28Z042.datum729.translatedRoot
  t1 := Elkies28.K28Z042.datum730.translatedRoot
  t2 := Elkies28.K28Z042.datum731.translatedRoot
  exponent := Elkies28.K28Z042.datum729.exponent
  root0 := Elkies28.K28Z042.datum729.root
  root1 := Elkies28.K28Z042.datum730.root
  root2 := Elkies28.K28Z042.datum731.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148697)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90146, by decide⟩ ⟨90147, by decide⟩ ⟨90148, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148697) = [(90146, 2), (90147, 2), (90148, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum729 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum730 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum731 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum729 (mem450 Elkies28.K28Z042.datum729 hm0) ⟨90146, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum730 (mem450 Elkies28.K28Z042.datum730 hm1) ⟨90147, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum731 (mem450 Elkies28.K28Z042.datum731 hm2) ⟨90148, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148697

namespace Row148698
local instance : Fact (Nat.Prime 1162853) := ⟨Elkies28.K28Z042.datum736.prime⟩
noncomputable def split : SplitData 1162853 where
  t0 := Elkies28.K28Z042.datum736.translatedRoot
  t1 := Elkies28.K28Z042.datum737.translatedRoot
  t2 := Elkies28.K28Z042.datum738.translatedRoot
  exponent := Elkies28.K28Z042.datum736.exponent
  root0 := Elkies28.K28Z042.datum736.root
  root1 := Elkies28.K28Z042.datum737.root
  root2 := Elkies28.K28Z042.datum738.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148698)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90153, by decide⟩ ⟨90154, by decide⟩ ⟨90155, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148698) = [(90153, 2), (90154, 2), (90155, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum736 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum737 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum738 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum736 (mem450 Elkies28.K28Z042.datum736 hm0) ⟨90153, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum737 (mem450 Elkies28.K28Z042.datum737 hm1) ⟨90154, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum738 (mem450 Elkies28.K28Z042.datum738 hm2) ⟨90155, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148698

namespace Row148699
local instance : Fact (Nat.Prime 1162877) := ⟨Elkies28.K28Z042.datum741.prime⟩
noncomputable def split : SplitData 1162877 where
  t0 := Elkies28.K28Z042.datum741.translatedRoot
  t1 := Elkies28.K28Z042.datum742.translatedRoot
  t2 := Elkies28.K28Z042.datum743.translatedRoot
  exponent := Elkies28.K28Z042.datum741.exponent
  root0 := Elkies28.K28Z042.datum741.root
  root1 := Elkies28.K28Z042.datum742.root
  root2 := Elkies28.K28Z042.datum743.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148699)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90158, by decide⟩ ⟨90159, by decide⟩ ⟨90160, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148699) = [(90158, 2), (90159, 2), (90160, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum741 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum742 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum743 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum741 (mem450 Elkies28.K28Z042.datum741 hm0) ⟨90158, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum742 (mem450 Elkies28.K28Z042.datum742 hm1) ⟨90159, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum743 (mem450 Elkies28.K28Z042.datum743 hm2) ⟨90160, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148699

namespace Row148700
local instance : Fact (Nat.Prime 1162937) := ⟨Elkies28.K28Z042.datum746.prime⟩
noncomputable def split : SplitData 1162937 where
  t0 := Elkies28.K28Z042.datum746.translatedRoot
  t1 := Elkies28.K28Z042.datum747.translatedRoot
  t2 := Elkies28.K28Z042.datum748.translatedRoot
  exponent := Elkies28.K28Z042.datum746.exponent
  root0 := Elkies28.K28Z042.datum746.root
  root1 := Elkies28.K28Z042.datum747.root
  root2 := Elkies28.K28Z042.datum748.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148700)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90163, by decide⟩ ⟨90164, by decide⟩ ⟨90165, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148700) = [(90163, 2), (90164, 2), (90165, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum746 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum747 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum748 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum746 (mem450 Elkies28.K28Z042.datum746 hm0) ⟨90163, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum747 (mem450 Elkies28.K28Z042.datum747 hm1) ⟨90164, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum748 (mem450 Elkies28.K28Z042.datum748 hm2) ⟨90165, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148700

namespace Row148701
local instance : Fact (Nat.Prime 1162991) := ⟨Elkies28.K28Z042.datum752.prime⟩
noncomputable def split : SplitData 1162991 where
  t0 := Elkies28.K28Z042.datum752.translatedRoot
  t1 := Elkies28.K28Z042.datum753.translatedRoot
  t2 := Elkies28.K28Z042.datum754.translatedRoot
  exponent := Elkies28.K28Z042.datum752.exponent
  root0 := Elkies28.K28Z042.datum752.root
  root1 := Elkies28.K28Z042.datum753.root
  root2 := Elkies28.K28Z042.datum754.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148701)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90169, by decide⟩ ⟨90170, by decide⟩ ⟨90171, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148701) = [(90169, 2), (90170, 2), (90171, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum752 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum753 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum754 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum752 (mem450 Elkies28.K28Z042.datum752 hm0) ⟨90169, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum753 (mem450 Elkies28.K28Z042.datum753 hm1) ⟨90170, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum754 (mem450 Elkies28.K28Z042.datum754 hm2) ⟨90171, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148701

namespace Row148702
local instance : Fact (Nat.Prime 1163011) := ⟨Elkies28.K28Z042.datum755.prime⟩
noncomputable def split : SplitData 1163011 where
  t0 := Elkies28.K28Z042.datum755.translatedRoot
  t1 := Elkies28.K28Z042.datum756.translatedRoot
  t2 := Elkies28.K28Z042.datum757.translatedRoot
  exponent := Elkies28.K28Z042.datum755.exponent
  root0 := Elkies28.K28Z042.datum755.root
  root1 := Elkies28.K28Z042.datum756.root
  root2 := Elkies28.K28Z042.datum757.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148702)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90172, by decide⟩ ⟨90173, by decide⟩ ⟨90174, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148702) = [(90172, 2), (90173, 2), (90174, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum755 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum756 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum757 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum755 (mem450 Elkies28.K28Z042.datum755 hm0) ⟨90172, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum756 (mem450 Elkies28.K28Z042.datum756 hm1) ⟨90173, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum757 (mem450 Elkies28.K28Z042.datum757 hm2) ⟨90174, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148702

namespace Row148703
local instance : Fact (Nat.Prime 1163131) := ⟨Elkies28.K28Z042.datum764.prime⟩
noncomputable def split : SplitData 1163131 where
  t0 := Elkies28.K28Z042.datum764.translatedRoot
  t1 := Elkies28.K28Z042.datum765.translatedRoot
  t2 := Elkies28.K28Z042.datum766.translatedRoot
  exponent := Elkies28.K28Z042.datum764.exponent
  root0 := Elkies28.K28Z042.datum764.root
  root1 := Elkies28.K28Z042.datum765.root
  root2 := Elkies28.K28Z042.datum766.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148703)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90181, by decide⟩ ⟨90182, by decide⟩ ⟨90183, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148703) = [(90181, 2), (90182, 2), (90183, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum764 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum765 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum766 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum764 (mem450 Elkies28.K28Z042.datum764 hm0) ⟨90181, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum765 (mem450 Elkies28.K28Z042.datum765 hm1) ⟨90182, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum766 (mem450 Elkies28.K28Z042.datum766 hm2) ⟨90183, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148703

namespace Row148704
local instance : Fact (Nat.Prime 1163143) := ⟨Elkies28.K28Z042.datum768.prime⟩
noncomputable def split : SplitData 1163143 where
  t0 := Elkies28.K28Z042.datum768.translatedRoot
  t1 := Elkies28.K28Z042.datum769.translatedRoot
  t2 := Elkies28.K28Z042.datum770.translatedRoot
  exponent := Elkies28.K28Z042.datum768.exponent
  root0 := Elkies28.K28Z042.datum768.root
  root1 := Elkies28.K28Z042.datum769.root
  root2 := Elkies28.K28Z042.datum770.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148704)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90185, by decide⟩ ⟨90186, by decide⟩ ⟨90187, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148704) = [(90185, 2), (90186, 2), (90187, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum768 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum769 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum770 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum768 (mem450 Elkies28.K28Z042.datum768 hm0) ⟨90185, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum769 (mem450 Elkies28.K28Z042.datum769 hm1) ⟨90186, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum770 (mem450 Elkies28.K28Z042.datum770 hm2) ⟨90187, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148704

namespace Row148705
local instance : Fact (Nat.Prime 1163177) := ⟨Elkies28.K28Z042.datum773.prime⟩
noncomputable def split : SplitData 1163177 where
  t0 := Elkies28.K28Z042.datum773.translatedRoot
  t1 := Elkies28.K28Z042.datum774.translatedRoot
  t2 := Elkies28.K28Z042.datum775.translatedRoot
  exponent := Elkies28.K28Z042.datum773.exponent
  root0 := Elkies28.K28Z042.datum773.root
  root1 := Elkies28.K28Z042.datum774.root
  root2 := Elkies28.K28Z042.datum775.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148705)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90190, by decide⟩ ⟨90191, by decide⟩ ⟨90192, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148705) = [(90190, 2), (90191, 2), (90192, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum773 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum774 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum775 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum773 (mem450 Elkies28.K28Z042.datum773 hm0) ⟨90190, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum774 (mem450 Elkies28.K28Z042.datum774 hm1) ⟨90191, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum775 (mem450 Elkies28.K28Z042.datum775 hm2) ⟨90192, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148705

namespace Row148706
local instance : Fact (Nat.Prime 1163311) := ⟨Elkies28.K28Z042.datum781.prime⟩
noncomputable def split : SplitData 1163311 where
  t0 := Elkies28.K28Z042.datum781.translatedRoot
  t1 := Elkies28.K28Z042.datum782.translatedRoot
  t2 := Elkies28.K28Z042.datum783.translatedRoot
  exponent := Elkies28.K28Z042.datum781.exponent
  root0 := Elkies28.K28Z042.datum781.root
  root1 := Elkies28.K28Z042.datum782.root
  root2 := Elkies28.K28Z042.datum783.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148706)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90198, by decide⟩ ⟨90199, by decide⟩ ⟨90200, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148706) = [(90198, 2), (90199, 2), (90200, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum781 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum782 ∈ Elkies28.K28C450.rawData := by simp [Elkies28.K28C450.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum783 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum781 (mem450 Elkies28.K28Z042.datum781 hm0) ⟨90198, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum782 (mem450 Elkies28.K28Z042.datum782 hm1) ⟨90199, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum783 (mem451 Elkies28.K28Z042.datum783 hm2) ⟨90200, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148706

namespace Row148707
local instance : Fact (Nat.Prime 1163423) := ⟨Elkies28.K28Z042.datum787.prime⟩
noncomputable def split : SplitData 1163423 where
  t0 := Elkies28.K28Z042.datum787.translatedRoot
  t1 := Elkies28.K28Z042.datum788.translatedRoot
  t2 := Elkies28.K28Z042.datum789.translatedRoot
  exponent := Elkies28.K28Z042.datum787.exponent
  root0 := Elkies28.K28Z042.datum787.root
  root1 := Elkies28.K28Z042.datum788.root
  root2 := Elkies28.K28Z042.datum789.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148707)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90204, by decide⟩ ⟨90205, by decide⟩ ⟨90206, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148707) = [(90204, 2), (90205, 2), (90206, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum787 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum788 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum789 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum787 (mem451 Elkies28.K28Z042.datum787 hm0) ⟨90204, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum788 (mem451 Elkies28.K28Z042.datum788 hm1) ⟨90205, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum789 (mem451 Elkies28.K28Z042.datum789 hm2) ⟨90206, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148707

namespace Row148708
local instance : Fact (Nat.Prime 1163441) := ⟨Elkies28.K28Z042.datum791.prime⟩
noncomputable def split : SplitData 1163441 where
  t0 := Elkies28.K28Z042.datum791.translatedRoot
  t1 := Elkies28.K28Z042.datum792.translatedRoot
  t2 := Elkies28.K28Z042.datum793.translatedRoot
  exponent := Elkies28.K28Z042.datum791.exponent
  root0 := Elkies28.K28Z042.datum791.root
  root1 := Elkies28.K28Z042.datum792.root
  root2 := Elkies28.K28Z042.datum793.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148708)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90208, by decide⟩ ⟨90209, by decide⟩ ⟨90210, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148708) = [(90208, 2), (90209, 2), (90210, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum791 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum792 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum793 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum791 (mem451 Elkies28.K28Z042.datum791 hm0) ⟨90208, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum792 (mem451 Elkies28.K28Z042.datum792 hm1) ⟨90209, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum793 (mem451 Elkies28.K28Z042.datum793 hm2) ⟨90210, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148708

namespace Row148709
local instance : Fact (Nat.Prime 1163467) := ⟨Elkies28.K28Z042.datum794.prime⟩
noncomputable def split : SplitData 1163467 where
  t0 := Elkies28.K28Z042.datum794.translatedRoot
  t1 := Elkies28.K28Z042.datum795.translatedRoot
  t2 := Elkies28.K28Z042.datum796.translatedRoot
  exponent := Elkies28.K28Z042.datum794.exponent
  root0 := Elkies28.K28Z042.datum794.root
  root1 := Elkies28.K28Z042.datum795.root
  root2 := Elkies28.K28Z042.datum796.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148709)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90211, by decide⟩ ⟨90212, by decide⟩ ⟨90213, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148709) = [(90211, 2), (90212, 2), (90213, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum794 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum795 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum796 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum794 (mem451 Elkies28.K28Z042.datum794 hm0) ⟨90211, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum795 (mem451 Elkies28.K28Z042.datum795 hm1) ⟨90212, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum796 (mem451 Elkies28.K28Z042.datum796 hm2) ⟨90213, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148709

namespace Row148710
local instance : Fact (Nat.Prime 1163543) := ⟨Elkies28.K28Z042.datum800.prime⟩
noncomputable def split : SplitData 1163543 where
  t0 := Elkies28.K28Z042.datum800.translatedRoot
  t1 := Elkies28.K28Z042.datum801.translatedRoot
  t2 := Elkies28.K28Z042.datum802.translatedRoot
  exponent := Elkies28.K28Z042.datum800.exponent
  root0 := Elkies28.K28Z042.datum800.root
  root1 := Elkies28.K28Z042.datum801.root
  root2 := Elkies28.K28Z042.datum802.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148710)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90217, by decide⟩ ⟨90218, by decide⟩ ⟨90219, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148710) = [(90217, 2), (90218, 2), (90219, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum800 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum801 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum802 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum800 (mem451 Elkies28.K28Z042.datum800 hm0) ⟨90217, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum801 (mem451 Elkies28.K28Z042.datum801 hm1) ⟨90218, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum802 (mem451 Elkies28.K28Z042.datum802 hm2) ⟨90219, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148710

namespace Row148711
local instance : Fact (Nat.Prime 1163753) := ⟨Elkies28.K28Z042.datum813.prime⟩
noncomputable def split : SplitData 1163753 where
  t0 := Elkies28.K28Z042.datum813.translatedRoot
  t1 := Elkies28.K28Z042.datum814.translatedRoot
  t2 := Elkies28.K28Z042.datum815.translatedRoot
  exponent := Elkies28.K28Z042.datum813.exponent
  root0 := Elkies28.K28Z042.datum813.root
  root1 := Elkies28.K28Z042.datum814.root
  root2 := Elkies28.K28Z042.datum815.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148711)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90230, by decide⟩ ⟨90231, by decide⟩ ⟨90232, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148711) = [(90230, 2), (90231, 2), (90232, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum813 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum814 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum815 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum813 (mem451 Elkies28.K28Z042.datum813 hm0) ⟨90230, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum814 (mem451 Elkies28.K28Z042.datum814 hm1) ⟨90231, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum815 (mem451 Elkies28.K28Z042.datum815 hm2) ⟨90232, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148711

namespace Row148712
local instance : Fact (Nat.Prime 1163783) := ⟨Elkies28.K28Z042.datum817.prime⟩
noncomputable def split : SplitData 1163783 where
  t0 := Elkies28.K28Z042.datum817.translatedRoot
  t1 := Elkies28.K28Z042.datum818.translatedRoot
  t2 := Elkies28.K28Z042.datum819.translatedRoot
  exponent := Elkies28.K28Z042.datum817.exponent
  root0 := Elkies28.K28Z042.datum817.root
  root1 := Elkies28.K28Z042.datum818.root
  root2 := Elkies28.K28Z042.datum819.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148712)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90234, by decide⟩ ⟨90235, by decide⟩ ⟨90236, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148712) = [(90234, 2), (90235, 2), (90236, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum817 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum818 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum819 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum817 (mem451 Elkies28.K28Z042.datum817 hm0) ⟨90234, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum818 (mem451 Elkies28.K28Z042.datum818 hm1) ⟨90235, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum819 (mem451 Elkies28.K28Z042.datum819 hm2) ⟨90236, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148712

namespace Row148713
local instance : Fact (Nat.Prime 1163891) := ⟨Elkies28.K28Z042.datum823.prime⟩
noncomputable def split : SplitData 1163891 where
  t0 := Elkies28.K28Z042.datum823.translatedRoot
  t1 := Elkies28.K28Z042.datum824.translatedRoot
  t2 := Elkies28.K28Z042.datum825.translatedRoot
  exponent := Elkies28.K28Z042.datum823.exponent
  root0 := Elkies28.K28Z042.datum823.root
  root1 := Elkies28.K28Z042.datum824.root
  root2 := Elkies28.K28Z042.datum825.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148713)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90240, by decide⟩ ⟨90241, by decide⟩ ⟨90242, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148713) = [(90240, 2), (90241, 2), (90242, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum823 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum824 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum825 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum823 (mem451 Elkies28.K28Z042.datum823 hm0) ⟨90240, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum824 (mem451 Elkies28.K28Z042.datum824 hm1) ⟨90241, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum825 (mem451 Elkies28.K28Z042.datum825 hm2) ⟨90242, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148713

namespace Row148714
local instance : Fact (Nat.Prime 1164181) := ⟨Elkies28.K28Z042.datum838.prime⟩
noncomputable def split : SplitData 1164181 where
  t0 := Elkies28.K28Z042.datum838.translatedRoot
  t1 := Elkies28.K28Z042.datum839.translatedRoot
  t2 := Elkies28.K28Z042.datum840.translatedRoot
  exponent := Elkies28.K28Z042.datum838.exponent
  root0 := Elkies28.K28Z042.datum838.root
  root1 := Elkies28.K28Z042.datum839.root
  root2 := Elkies28.K28Z042.datum840.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148714)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90255, by decide⟩ ⟨90256, by decide⟩ ⟨90257, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148714) = [(90255, 2), (90256, 2), (90257, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum838 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum839 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum840 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum838 (mem451 Elkies28.K28Z042.datum838 hm0) ⟨90255, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum839 (mem451 Elkies28.K28Z042.datum839 hm1) ⟨90256, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum840 (mem451 Elkies28.K28Z042.datum840 hm2) ⟨90257, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148714

namespace Row148715
local instance : Fact (Nat.Prime 1164343) := ⟨Elkies28.K28Z042.datum843.prime⟩
noncomputable def split : SplitData 1164343 where
  t0 := Elkies28.K28Z042.datum843.translatedRoot
  t1 := Elkies28.K28Z042.datum844.translatedRoot
  t2 := Elkies28.K28Z042.datum845.translatedRoot
  exponent := Elkies28.K28Z042.datum843.exponent
  root0 := Elkies28.K28Z042.datum843.root
  root1 := Elkies28.K28Z042.datum844.root
  root2 := Elkies28.K28Z042.datum845.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148715)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90260, by decide⟩ ⟨90261, by decide⟩ ⟨90262, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148715) = [(90260, 2), (90261, 2), (90262, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum843 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum844 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum845 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum843 (mem451 Elkies28.K28Z042.datum843 hm0) ⟨90260, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum844 (mem451 Elkies28.K28Z042.datum844 hm1) ⟨90261, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum845 (mem451 Elkies28.K28Z042.datum845 hm2) ⟨90262, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148715

namespace Row148716
local instance : Fact (Nat.Prime 1164419) := ⟨Elkies28.K28Z042.datum847.prime⟩
noncomputable def split : SplitData 1164419 where
  t0 := Elkies28.K28Z042.datum847.translatedRoot
  t1 := Elkies28.K28Z042.datum848.translatedRoot
  t2 := Elkies28.K28Z042.datum849.translatedRoot
  exponent := Elkies28.K28Z042.datum847.exponent
  root0 := Elkies28.K28Z042.datum847.root
  root1 := Elkies28.K28Z042.datum848.root
  root2 := Elkies28.K28Z042.datum849.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148716)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90264, by decide⟩ ⟨90265, by decide⟩ ⟨90266, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148716) = [(90264, 2), (90265, 2), (90266, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum847 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum848 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum849 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum847 (mem451 Elkies28.K28Z042.datum847 hm0) ⟨90264, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum848 (mem451 Elkies28.K28Z042.datum848 hm1) ⟨90265, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum849 (mem451 Elkies28.K28Z042.datum849 hm2) ⟨90266, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148716

namespace Row148717
local instance : Fact (Nat.Prime 1164571) := ⟨Elkies28.K28Z042.datum857.prime⟩
noncomputable def split : SplitData 1164571 where
  t0 := Elkies28.K28Z042.datum857.translatedRoot
  t1 := Elkies28.K28Z042.datum858.translatedRoot
  t2 := Elkies28.K28Z042.datum859.translatedRoot
  exponent := Elkies28.K28Z042.datum857.exponent
  root0 := Elkies28.K28Z042.datum857.root
  root1 := Elkies28.K28Z042.datum858.root
  root2 := Elkies28.K28Z042.datum859.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148717)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90274, by decide⟩ ⟨90275, by decide⟩ ⟨90276, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148717) = [(90274, 2), (90275, 2), (90276, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum857 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum858 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum859 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum857 (mem451 Elkies28.K28Z042.datum857 hm0) ⟨90274, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum858 (mem451 Elkies28.K28Z042.datum858 hm1) ⟨90275, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum859 (mem451 Elkies28.K28Z042.datum859 hm2) ⟨90276, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148717

namespace Row148718
local instance : Fact (Nat.Prime 1164587) := ⟨Elkies28.K28Z042.datum860.prime⟩
noncomputable def split : SplitData 1164587 where
  t0 := Elkies28.K28Z042.datum860.translatedRoot
  t1 := Elkies28.K28Z042.datum861.translatedRoot
  t2 := Elkies28.K28Z042.datum862.translatedRoot
  exponent := Elkies28.K28Z042.datum860.exponent
  root0 := Elkies28.K28Z042.datum860.root
  root1 := Elkies28.K28Z042.datum861.root
  root2 := Elkies28.K28Z042.datum862.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148718)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90277, by decide⟩ ⟨90278, by decide⟩ ⟨90279, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148718) = [(90277, 2), (90278, 2), (90279, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum860 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum861 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum862 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum860 (mem451 Elkies28.K28Z042.datum860 hm0) ⟨90277, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum861 (mem451 Elkies28.K28Z042.datum861 hm1) ⟨90278, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum862 (mem451 Elkies28.K28Z042.datum862 hm2) ⟨90279, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148718

namespace Row148719
local instance : Fact (Nat.Prime 1164607) := ⟨Elkies28.K28Z042.datum865.prime⟩
noncomputable def split : SplitData 1164607 where
  t0 := Elkies28.K28Z042.datum865.translatedRoot
  t1 := Elkies28.K28Z042.datum866.translatedRoot
  t2 := Elkies28.K28Z042.datum867.translatedRoot
  exponent := Elkies28.K28Z042.datum865.exponent
  root0 := Elkies28.K28Z042.datum865.root
  root1 := Elkies28.K28Z042.datum866.root
  root2 := Elkies28.K28Z042.datum867.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148719)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90282, by decide⟩ ⟨90283, by decide⟩ ⟨90284, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148719) = [(90282, 2), (90283, 2), (90284, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum865 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum866 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum867 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum865 (mem451 Elkies28.K28Z042.datum865 hm0) ⟨90282, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum866 (mem451 Elkies28.K28Z042.datum866 hm1) ⟨90283, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum867 (mem451 Elkies28.K28Z042.datum867 hm2) ⟨90284, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148719

namespace Row148720
local instance : Fact (Nat.Prime 1164689) := ⟨Elkies28.K28Z042.datum872.prime⟩
noncomputable def split : SplitData 1164689 where
  t0 := Elkies28.K28Z042.datum872.translatedRoot
  t1 := Elkies28.K28Z042.datum873.translatedRoot
  t2 := Elkies28.K28Z042.datum874.translatedRoot
  exponent := Elkies28.K28Z042.datum872.exponent
  root0 := Elkies28.K28Z042.datum872.root
  root1 := Elkies28.K28Z042.datum873.root
  root2 := Elkies28.K28Z042.datum874.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148720)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90289, by decide⟩ ⟨90290, by decide⟩ ⟨90291, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148720) = [(90289, 2), (90290, 2), (90291, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum872 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum873 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum874 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum872 (mem451 Elkies28.K28Z042.datum872 hm0) ⟨90289, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum873 (mem451 Elkies28.K28Z042.datum873 hm1) ⟨90290, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum874 (mem451 Elkies28.K28Z042.datum874 hm2) ⟨90291, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148720

namespace Row148721
local instance : Fact (Nat.Prime 1164899) := ⟨Elkies28.K28Z042.datum884.prime⟩
noncomputable def split : SplitData 1164899 where
  t0 := Elkies28.K28Z042.datum884.translatedRoot
  t1 := Elkies28.K28Z042.datum885.translatedRoot
  t2 := Elkies28.K28Z042.datum886.translatedRoot
  exponent := Elkies28.K28Z042.datum884.exponent
  root0 := Elkies28.K28Z042.datum884.root
  root1 := Elkies28.K28Z042.datum885.root
  root2 := Elkies28.K28Z042.datum886.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148721)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90301, by decide⟩ ⟨90302, by decide⟩ ⟨90303, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148721) = [(90301, 2), (90302, 2), (90303, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum884 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum885 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum886 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum884 (mem451 Elkies28.K28Z042.datum884 hm0) ⟨90301, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum885 (mem451 Elkies28.K28Z042.datum885 hm1) ⟨90302, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum886 (mem451 Elkies28.K28Z042.datum886 hm2) ⟨90303, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148721

namespace Row148722
local instance : Fact (Nat.Prime 1164937) := ⟨Elkies28.K28Z042.datum887.prime⟩
noncomputable def split : SplitData 1164937 where
  t0 := Elkies28.K28Z042.datum887.translatedRoot
  t1 := Elkies28.K28Z042.datum888.translatedRoot
  t2 := Elkies28.K28Z042.datum889.translatedRoot
  exponent := Elkies28.K28Z042.datum887.exponent
  root0 := Elkies28.K28Z042.datum887.root
  root1 := Elkies28.K28Z042.datum888.root
  root2 := Elkies28.K28Z042.datum889.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148722)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90304, by decide⟩ ⟨90305, by decide⟩ ⟨90306, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148722) = [(90304, 2), (90305, 2), (90306, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum887 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum888 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum889 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum887 (mem451 Elkies28.K28Z042.datum887 hm0) ⟨90304, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum888 (mem451 Elkies28.K28Z042.datum888 hm1) ⟨90305, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum889 (mem451 Elkies28.K28Z042.datum889 hm2) ⟨90306, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148722

namespace Row148723
local instance : Fact (Nat.Prime 1165069) := ⟨Elkies28.K28Z042.datum896.prime⟩
noncomputable def split : SplitData 1165069 where
  t0 := Elkies28.K28Z042.datum896.translatedRoot
  t1 := Elkies28.K28Z042.datum897.translatedRoot
  t2 := Elkies28.K28Z042.datum898.translatedRoot
  exponent := Elkies28.K28Z042.datum896.exponent
  root0 := Elkies28.K28Z042.datum896.root
  root1 := Elkies28.K28Z042.datum897.root
  root2 := Elkies28.K28Z042.datum898.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148723)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90313, by decide⟩ ⟨90314, by decide⟩ ⟨90315, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148723) = [(90313, 2), (90314, 2), (90315, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum896 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum897 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum898 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum896 (mem451 Elkies28.K28Z042.datum896 hm0) ⟨90313, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum897 (mem451 Elkies28.K28Z042.datum897 hm1) ⟨90314, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum898 (mem451 Elkies28.K28Z042.datum898 hm2) ⟨90315, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148723

namespace Row148724
local instance : Fact (Nat.Prime 1165079) := ⟨Elkies28.K28Z042.datum899.prime⟩
noncomputable def split : SplitData 1165079 where
  t0 := Elkies28.K28Z042.datum899.translatedRoot
  t1 := Elkies28.K28Z042.datum900.translatedRoot
  t2 := Elkies28.K28Z042.datum901.translatedRoot
  exponent := Elkies28.K28Z042.datum899.exponent
  root0 := Elkies28.K28Z042.datum899.root
  root1 := Elkies28.K28Z042.datum900.root
  root2 := Elkies28.K28Z042.datum901.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148724)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90316, by decide⟩ ⟨90317, by decide⟩ ⟨90318, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148724) = [(90316, 2), (90317, 2), (90318, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum899 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum900 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum901 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum899 (mem451 Elkies28.K28Z042.datum899 hm0) ⟨90316, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum900 (mem451 Elkies28.K28Z042.datum900 hm1) ⟨90317, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum901 (mem451 Elkies28.K28Z042.datum901 hm2) ⟨90318, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148724

namespace Row148725
local instance : Fact (Nat.Prime 1165121) := ⟨Elkies28.K28Z042.datum903.prime⟩
noncomputable def split : SplitData 1165121 where
  t0 := Elkies28.K28Z042.datum903.translatedRoot
  t1 := Elkies28.K28Z042.datum904.translatedRoot
  t2 := Elkies28.K28Z042.datum905.translatedRoot
  exponent := Elkies28.K28Z042.datum903.exponent
  root0 := Elkies28.K28Z042.datum903.root
  root1 := Elkies28.K28Z042.datum904.root
  root2 := Elkies28.K28Z042.datum905.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148725)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90320, by decide⟩ ⟨90321, by decide⟩ ⟨90322, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148725) = [(90320, 2), (90321, 2), (90322, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum903 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum904 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum905 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum903 (mem451 Elkies28.K28Z042.datum903 hm0) ⟨90320, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum904 (mem451 Elkies28.K28Z042.datum904 hm1) ⟨90321, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum905 (mem451 Elkies28.K28Z042.datum905 hm2) ⟨90322, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148725

namespace Row148726
local instance : Fact (Nat.Prime 1165139) := ⟨Elkies28.K28Z042.datum907.prime⟩
noncomputable def split : SplitData 1165139 where
  t0 := Elkies28.K28Z042.datum907.translatedRoot
  t1 := Elkies28.K28Z042.datum908.translatedRoot
  t2 := Elkies28.K28Z042.datum909.translatedRoot
  exponent := Elkies28.K28Z042.datum907.exponent
  root0 := Elkies28.K28Z042.datum907.root
  root1 := Elkies28.K28Z042.datum908.root
  root2 := Elkies28.K28Z042.datum909.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148726)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90324, by decide⟩ ⟨90325, by decide⟩ ⟨90326, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148726) = [(90324, 2), (90325, 2), (90326, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum907 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum908 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum909 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum907 (mem451 Elkies28.K28Z042.datum907 hm0) ⟨90324, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum908 (mem451 Elkies28.K28Z042.datum908 hm1) ⟨90325, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum909 (mem451 Elkies28.K28Z042.datum909 hm2) ⟨90326, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148726

namespace Row148727
local instance : Fact (Nat.Prime 1165183) := ⟨Elkies28.K28Z042.datum911.prime⟩
noncomputable def split : SplitData 1165183 where
  t0 := Elkies28.K28Z042.datum911.translatedRoot
  t1 := Elkies28.K28Z042.datum912.translatedRoot
  t2 := Elkies28.K28Z042.datum913.translatedRoot
  exponent := Elkies28.K28Z042.datum911.exponent
  root0 := Elkies28.K28Z042.datum911.root
  root1 := Elkies28.K28Z042.datum912.root
  root2 := Elkies28.K28Z042.datum913.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148727)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90328, by decide⟩ ⟨90329, by decide⟩ ⟨90330, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148727) = [(90328, 2), (90329, 2), (90330, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum911 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum912 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum913 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum911 (mem451 Elkies28.K28Z042.datum911 hm0) ⟨90328, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum912 (mem451 Elkies28.K28Z042.datum912 hm1) ⟨90329, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum913 (mem451 Elkies28.K28Z042.datum913 hm2) ⟨90330, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148727

namespace Row148728
local instance : Fact (Nat.Prime 1165189) := ⟨Elkies28.K28Z042.datum914.prime⟩
noncomputable def split : SplitData 1165189 where
  t0 := Elkies28.K28Z042.datum914.translatedRoot
  t1 := Elkies28.K28Z042.datum915.translatedRoot
  t2 := Elkies28.K28Z042.datum916.translatedRoot
  exponent := Elkies28.K28Z042.datum914.exponent
  root0 := Elkies28.K28Z042.datum914.root
  root1 := Elkies28.K28Z042.datum915.root
  root2 := Elkies28.K28Z042.datum916.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148728)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90331, by decide⟩ ⟨90332, by decide⟩ ⟨90333, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148728) = [(90331, 2), (90332, 2), (90333, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum914 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum915 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum916 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum914 (mem451 Elkies28.K28Z042.datum914 hm0) ⟨90331, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum915 (mem451 Elkies28.K28Z042.datum915 hm1) ⟨90332, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum916 (mem451 Elkies28.K28Z042.datum916 hm2) ⟨90333, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148728

namespace Row148729
local instance : Fact (Nat.Prime 1165201) := ⟨Elkies28.K28Z042.datum918.prime⟩
noncomputable def split : SplitData 1165201 where
  t0 := Elkies28.K28Z042.datum918.translatedRoot
  t1 := Elkies28.K28Z042.datum919.translatedRoot
  t2 := Elkies28.K28Z042.datum920.translatedRoot
  exponent := Elkies28.K28Z042.datum918.exponent
  root0 := Elkies28.K28Z042.datum918.root
  root1 := Elkies28.K28Z042.datum919.root
  root2 := Elkies28.K28Z042.datum920.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148729)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90335, by decide⟩ ⟨90336, by decide⟩ ⟨90337, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148729) = [(90335, 2), (90336, 2), (90337, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum918 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum919 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum920 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum918 (mem451 Elkies28.K28Z042.datum918 hm0) ⟨90335, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum919 (mem451 Elkies28.K28Z042.datum919 hm1) ⟨90336, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum920 (mem451 Elkies28.K28Z042.datum920 hm2) ⟨90337, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148729

namespace Row148730
local instance : Fact (Nat.Prime 1165217) := ⟨Elkies28.K28Z042.datum922.prime⟩
noncomputable def split : SplitData 1165217 where
  t0 := Elkies28.K28Z042.datum922.translatedRoot
  t1 := Elkies28.K28Z042.datum923.translatedRoot
  t2 := Elkies28.K28Z042.datum924.translatedRoot
  exponent := Elkies28.K28Z042.datum922.exponent
  root0 := Elkies28.K28Z042.datum922.root
  root1 := Elkies28.K28Z042.datum923.root
  root2 := Elkies28.K28Z042.datum924.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148730)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90339, by decide⟩ ⟨90340, by decide⟩ ⟨90341, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148730) = [(90339, 2), (90340, 2), (90341, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum922 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum923 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum924 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum922 (mem451 Elkies28.K28Z042.datum922 hm0) ⟨90339, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum923 (mem451 Elkies28.K28Z042.datum923 hm1) ⟨90340, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum924 (mem451 Elkies28.K28Z042.datum924 hm2) ⟨90341, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148730

namespace Row148731
local instance : Fact (Nat.Prime 1165357) := ⟨Elkies28.K28Z042.datum929.prime⟩
noncomputable def split : SplitData 1165357 where
  t0 := Elkies28.K28Z042.datum929.translatedRoot
  t1 := Elkies28.K28Z042.datum930.translatedRoot
  t2 := Elkies28.K28Z042.datum931.translatedRoot
  exponent := Elkies28.K28Z042.datum929.exponent
  root0 := Elkies28.K28Z042.datum929.root
  root1 := Elkies28.K28Z042.datum930.root
  root2 := Elkies28.K28Z042.datum931.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148731)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90346, by decide⟩ ⟨90347, by decide⟩ ⟨90348, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148731) = [(90346, 2), (90347, 2), (90348, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum929 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum930 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum931 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum929 (mem451 Elkies28.K28Z042.datum929 hm0) ⟨90346, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum930 (mem451 Elkies28.K28Z042.datum930 hm1) ⟨90347, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum931 (mem451 Elkies28.K28Z042.datum931 hm2) ⟨90348, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148731

namespace Row148732
local instance : Fact (Nat.Prime 1165583) := ⟨Elkies28.K28Z042.datum941.prime⟩
noncomputable def split : SplitData 1165583 where
  t0 := Elkies28.K28Z042.datum941.translatedRoot
  t1 := Elkies28.K28Z042.datum942.translatedRoot
  t2 := Elkies28.K28Z042.datum943.translatedRoot
  exponent := Elkies28.K28Z042.datum941.exponent
  root0 := Elkies28.K28Z042.datum941.root
  root1 := Elkies28.K28Z042.datum942.root
  root2 := Elkies28.K28Z042.datum943.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148732)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90358, by decide⟩ ⟨90359, by decide⟩ ⟨90360, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148732) = [(90358, 2), (90359, 2), (90360, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum941 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum942 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum943 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum941 (mem451 Elkies28.K28Z042.datum941 hm0) ⟨90358, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum942 (mem451 Elkies28.K28Z042.datum942 hm1) ⟨90359, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum943 (mem451 Elkies28.K28Z042.datum943 hm2) ⟨90360, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148732

namespace Row148733
local instance : Fact (Nat.Prime 1165691) := ⟨Elkies28.K28Z042.datum946.prime⟩
noncomputable def split : SplitData 1165691 where
  t0 := Elkies28.K28Z042.datum946.translatedRoot
  t1 := Elkies28.K28Z042.datum947.translatedRoot
  t2 := Elkies28.K28Z042.datum948.translatedRoot
  exponent := Elkies28.K28Z042.datum946.exponent
  root0 := Elkies28.K28Z042.datum946.root
  root1 := Elkies28.K28Z042.datum947.root
  root2 := Elkies28.K28Z042.datum948.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148733)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90363, by decide⟩ ⟨90364, by decide⟩ ⟨90365, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148733) = [(90363, 2), (90364, 2), (90365, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum946 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum947 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum948 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum946 (mem451 Elkies28.K28Z042.datum946 hm0) ⟨90363, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum947 (mem451 Elkies28.K28Z042.datum947 hm1) ⟨90364, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum948 (mem451 Elkies28.K28Z042.datum948 hm2) ⟨90365, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148733

namespace Row148734
local instance : Fact (Nat.Prime 1165751) := ⟨Elkies28.K28Z042.datum952.prime⟩
noncomputable def split : SplitData 1165751 where
  t0 := Elkies28.K28Z042.datum952.translatedRoot
  t1 := Elkies28.K28Z042.datum953.translatedRoot
  t2 := Elkies28.K28Z042.datum954.translatedRoot
  exponent := Elkies28.K28Z042.datum952.exponent
  root0 := Elkies28.K28Z042.datum952.root
  root1 := Elkies28.K28Z042.datum953.root
  root2 := Elkies28.K28Z042.datum954.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148734)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90369, by decide⟩ ⟨90370, by decide⟩ ⟨90371, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148734) = [(90369, 2), (90370, 2), (90371, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum952 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum953 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum954 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum952 (mem451 Elkies28.K28Z042.datum952 hm0) ⟨90369, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum953 (mem451 Elkies28.K28Z042.datum953 hm1) ⟨90370, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum954 (mem451 Elkies28.K28Z042.datum954 hm2) ⟨90371, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148734

namespace Row148735
local instance : Fact (Nat.Prime 1165777) := ⟨Elkies28.K28Z042.datum955.prime⟩
noncomputable def split : SplitData 1165777 where
  t0 := Elkies28.K28Z042.datum955.translatedRoot
  t1 := Elkies28.K28Z042.datum956.translatedRoot
  t2 := Elkies28.K28Z042.datum957.translatedRoot
  exponent := Elkies28.K28Z042.datum955.exponent
  root0 := Elkies28.K28Z042.datum955.root
  root1 := Elkies28.K28Z042.datum956.root
  root2 := Elkies28.K28Z042.datum957.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148735)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90372, by decide⟩ ⟨90373, by decide⟩ ⟨90374, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148735) = [(90372, 2), (90373, 2), (90374, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum955 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum956 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum957 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum955 (mem451 Elkies28.K28Z042.datum955 hm0) ⟨90372, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum956 (mem451 Elkies28.K28Z042.datum956 hm1) ⟨90373, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum957 (mem451 Elkies28.K28Z042.datum957 hm2) ⟨90374, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148735

namespace Row148736
local instance : Fact (Nat.Prime 1165837) := ⟨Elkies28.K28Z042.datum961.prime⟩
noncomputable def split : SplitData 1165837 where
  t0 := Elkies28.K28Z042.datum961.translatedRoot
  t1 := Elkies28.K28Z042.datum962.translatedRoot
  t2 := Elkies28.K28Z042.datum963.translatedRoot
  exponent := Elkies28.K28Z042.datum961.exponent
  root0 := Elkies28.K28Z042.datum961.root
  root1 := Elkies28.K28Z042.datum962.root
  root2 := Elkies28.K28Z042.datum963.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148736)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90378, by decide⟩ ⟨90379, by decide⟩ ⟨90380, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148736) = [(90378, 2), (90379, 2), (90380, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum961 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum962 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum963 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum961 (mem451 Elkies28.K28Z042.datum961 hm0) ⟨90378, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum962 (mem451 Elkies28.K28Z042.datum962 hm1) ⟨90379, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum963 (mem451 Elkies28.K28Z042.datum963 hm2) ⟨90380, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148736

namespace Row148737
local instance : Fact (Nat.Prime 1165873) := ⟨Elkies28.K28Z042.datum966.prime⟩
noncomputable def split : SplitData 1165873 where
  t0 := Elkies28.K28Z042.datum966.translatedRoot
  t1 := Elkies28.K28Z042.datum967.translatedRoot
  t2 := Elkies28.K28Z042.datum968.translatedRoot
  exponent := Elkies28.K28Z042.datum966.exponent
  root0 := Elkies28.K28Z042.datum966.root
  root1 := Elkies28.K28Z042.datum967.root
  root2 := Elkies28.K28Z042.datum968.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148737)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90383, by decide⟩ ⟨90384, by decide⟩ ⟨90385, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148737) = [(90383, 2), (90384, 2), (90385, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum966 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum967 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum968 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum966 (mem451 Elkies28.K28Z042.datum966 hm0) ⟨90383, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum967 (mem451 Elkies28.K28Z042.datum967 hm1) ⟨90384, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum968 (mem451 Elkies28.K28Z042.datum968 hm2) ⟨90385, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148737

namespace Row148738
local instance : Fact (Nat.Prime 1165919) := ⟨Elkies28.K28Z042.datum971.prime⟩
noncomputable def split : SplitData 1165919 where
  t0 := Elkies28.K28Z042.datum971.translatedRoot
  t1 := Elkies28.K28Z042.datum972.translatedRoot
  t2 := Elkies28.K28Z042.datum973.translatedRoot
  exponent := Elkies28.K28Z042.datum971.exponent
  root0 := Elkies28.K28Z042.datum971.root
  root1 := Elkies28.K28Z042.datum972.root
  root2 := Elkies28.K28Z042.datum973.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148738)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90388, by decide⟩ ⟨90389, by decide⟩ ⟨90390, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148738) = [(90388, 2), (90389, 2), (90390, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum971 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum972 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum973 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum971 (mem451 Elkies28.K28Z042.datum971 hm0) ⟨90388, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum972 (mem451 Elkies28.K28Z042.datum972 hm1) ⟨90389, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum973 (mem451 Elkies28.K28Z042.datum973 hm2) ⟨90390, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148738

namespace Row148739
local instance : Fact (Nat.Prime 1165949) := ⟨Elkies28.K28Z042.datum978.prime⟩
noncomputable def split : SplitData 1165949 where
  t0 := Elkies28.K28Z042.datum978.translatedRoot
  t1 := Elkies28.K28Z042.datum979.translatedRoot
  t2 := Elkies28.K28Z042.datum980.translatedRoot
  exponent := Elkies28.K28Z042.datum978.exponent
  root0 := Elkies28.K28Z042.datum978.root
  root1 := Elkies28.K28Z042.datum979.root
  root2 := Elkies28.K28Z042.datum980.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148739)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90395, by decide⟩ ⟨90396, by decide⟩ ⟨90397, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148739) = [(90395, 2), (90396, 2), (90397, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum978 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum979 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum980 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum978 (mem451 Elkies28.K28Z042.datum978 hm0) ⟨90395, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum979 (mem451 Elkies28.K28Z042.datum979 hm1) ⟨90396, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum980 (mem451 Elkies28.K28Z042.datum980 hm2) ⟨90397, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148739

namespace Row148740
local instance : Fact (Nat.Prime 1165951) := ⟨Elkies28.K28Z042.datum981.prime⟩
noncomputable def split : SplitData 1165951 where
  t0 := Elkies28.K28Z042.datum981.translatedRoot
  t1 := Elkies28.K28Z042.datum982.translatedRoot
  t2 := Elkies28.K28Z042.datum983.translatedRoot
  exponent := Elkies28.K28Z042.datum981.exponent
  root0 := Elkies28.K28Z042.datum981.root
  root1 := Elkies28.K28Z042.datum982.root
  root2 := Elkies28.K28Z042.datum983.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148740)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90398, by decide⟩ ⟨90399, by decide⟩ ⟨90400, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148740) = [(90398, 2), (90399, 2), (90400, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum981 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum982 ∈ Elkies28.K28C451.rawData := by simp [Elkies28.K28C451.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum983 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum981 (mem451 Elkies28.K28Z042.datum981 hm0) ⟨90398, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum982 (mem451 Elkies28.K28Z042.datum982 hm1) ⟨90399, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum983 (mem452 Elkies28.K28Z042.datum983 hm2) ⟨90400, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148740

namespace Row148741
local instance : Fact (Nat.Prime 1166227) := ⟨Elkies28.K28Z042.datum993.prime⟩
noncomputable def split : SplitData 1166227 where
  t0 := Elkies28.K28Z042.datum993.translatedRoot
  t1 := Elkies28.K28Z042.datum994.translatedRoot
  t2 := Elkies28.K28Z042.datum995.translatedRoot
  exponent := Elkies28.K28Z042.datum993.exponent
  root0 := Elkies28.K28Z042.datum993.root
  root1 := Elkies28.K28Z042.datum994.root
  root2 := Elkies28.K28Z042.datum995.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148741)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90410, by decide⟩ ⟨90411, by decide⟩ ⟨90412, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148741) = [(90410, 2), (90411, 2), (90412, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum993 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum994 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum995 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum993 (mem452 Elkies28.K28Z042.datum993 hm0) ⟨90410, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum994 (mem452 Elkies28.K28Z042.datum994 hm1) ⟨90411, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z042.datum995 (mem452 Elkies28.K28Z042.datum995 hm2) ⟨90412, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148741

namespace Row148742
local instance : Fact (Nat.Prime 1166393) := ⟨Elkies28.K28Z042.datum999.prime⟩
noncomputable def split : SplitData 1166393 where
  t0 := Elkies28.K28Z042.datum999.translatedRoot
  t1 := Elkies28.K28Z043.datum000.translatedRoot
  t2 := Elkies28.K28Z043.datum001.translatedRoot
  exponent := Elkies28.K28Z042.datum999.exponent
  root0 := Elkies28.K28Z042.datum999.root
  root1 := Elkies28.K28Z043.datum000.root
  root2 := Elkies28.K28Z043.datum001.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148742)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90416, by decide⟩ ⟨90417, by decide⟩ ⟨90418, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148742) = [(90416, 2), (90417, 2), (90418, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum999 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum000 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum001 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z042.datum999 (mem452 Elkies28.K28Z042.datum999 hm0) ⟨90416, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum000 (mem452 Elkies28.K28Z043.datum000 hm1) ⟨90417, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum001 (mem452 Elkies28.K28Z043.datum001 hm2) ⟨90418, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148742

namespace Row148743
local instance : Fact (Nat.Prime 1166413) := ⟨Elkies28.K28Z043.datum002.prime⟩
noncomputable def split : SplitData 1166413 where
  t0 := Elkies28.K28Z043.datum002.translatedRoot
  t1 := Elkies28.K28Z043.datum003.translatedRoot
  t2 := Elkies28.K28Z043.datum004.translatedRoot
  exponent := Elkies28.K28Z043.datum002.exponent
  root0 := Elkies28.K28Z043.datum002.root
  root1 := Elkies28.K28Z043.datum003.root
  root2 := Elkies28.K28Z043.datum004.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148743)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90419, by decide⟩ ⟨90420, by decide⟩ ⟨90421, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148743) = [(90419, 2), (90420, 2), (90421, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum002 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum003 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum004 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum002 (mem452 Elkies28.K28Z043.datum002 hm0) ⟨90419, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum003 (mem452 Elkies28.K28Z043.datum003 hm1) ⟨90420, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum004 (mem452 Elkies28.K28Z043.datum004 hm2) ⟨90421, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148743

namespace Row148744
local instance : Fact (Nat.Prime 1166579) := ⟨Elkies28.K28Z043.datum011.prime⟩
noncomputable def split : SplitData 1166579 where
  t0 := Elkies28.K28Z043.datum011.translatedRoot
  t1 := Elkies28.K28Z043.datum012.translatedRoot
  t2 := Elkies28.K28Z043.datum013.translatedRoot
  exponent := Elkies28.K28Z043.datum011.exponent
  root0 := Elkies28.K28Z043.datum011.root
  root1 := Elkies28.K28Z043.datum012.root
  root2 := Elkies28.K28Z043.datum013.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148744)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90428, by decide⟩ ⟨90429, by decide⟩ ⟨90430, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148744) = [(90428, 2), (90429, 2), (90430, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum011 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum012 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum013 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum011 (mem452 Elkies28.K28Z043.datum011 hm0) ⟨90428, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum012 (mem452 Elkies28.K28Z043.datum012 hm1) ⟨90429, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum013 (mem452 Elkies28.K28Z043.datum013 hm2) ⟨90430, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148744

namespace Row148745
local instance : Fact (Nat.Prime 1166927) := ⟨Elkies28.K28Z043.datum026.prime⟩
noncomputable def split : SplitData 1166927 where
  t0 := Elkies28.K28Z043.datum026.translatedRoot
  t1 := Elkies28.K28Z043.datum027.translatedRoot
  t2 := Elkies28.K28Z043.datum028.translatedRoot
  exponent := Elkies28.K28Z043.datum026.exponent
  root0 := Elkies28.K28Z043.datum026.root
  root1 := Elkies28.K28Z043.datum027.root
  root2 := Elkies28.K28Z043.datum028.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148745)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90443, by decide⟩ ⟨90444, by decide⟩ ⟨90445, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148745) = [(90443, 2), (90444, 2), (90445, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum026 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum027 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum028 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum026 (mem452 Elkies28.K28Z043.datum026 hm0) ⟨90443, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum027 (mem452 Elkies28.K28Z043.datum027 hm1) ⟨90444, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum028 (mem452 Elkies28.K28Z043.datum028 hm2) ⟨90445, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148745

namespace Row148746
local instance : Fact (Nat.Prime 1166947) := ⟨Elkies28.K28Z043.datum030.prime⟩
noncomputable def split : SplitData 1166947 where
  t0 := Elkies28.K28Z043.datum030.translatedRoot
  t1 := Elkies28.K28Z043.datum031.translatedRoot
  t2 := Elkies28.K28Z043.datum032.translatedRoot
  exponent := Elkies28.K28Z043.datum030.exponent
  root0 := Elkies28.K28Z043.datum030.root
  root1 := Elkies28.K28Z043.datum031.root
  root2 := Elkies28.K28Z043.datum032.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148746)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90447, by decide⟩ ⟨90448, by decide⟩ ⟨90449, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148746) = [(90447, 2), (90448, 2), (90449, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum030 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum031 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum032 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum030 (mem452 Elkies28.K28Z043.datum030 hm0) ⟨90447, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum031 (mem452 Elkies28.K28Z043.datum031 hm1) ⟨90448, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum032 (mem452 Elkies28.K28Z043.datum032 hm2) ⟨90449, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148746

namespace Row148747
local instance : Fact (Nat.Prime 1166953) := ⟨Elkies28.K28Z043.datum033.prime⟩
noncomputable def split : SplitData 1166953 where
  t0 := Elkies28.K28Z043.datum033.translatedRoot
  t1 := Elkies28.K28Z043.datum034.translatedRoot
  t2 := Elkies28.K28Z043.datum035.translatedRoot
  exponent := Elkies28.K28Z043.datum033.exponent
  root0 := Elkies28.K28Z043.datum033.root
  root1 := Elkies28.K28Z043.datum034.root
  root2 := Elkies28.K28Z043.datum035.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148747)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90450, by decide⟩ ⟨90451, by decide⟩ ⟨90452, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148747) = [(90450, 2), (90451, 2), (90452, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum033 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum034 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum035 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum033 (mem452 Elkies28.K28Z043.datum033 hm0) ⟨90450, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum034 (mem452 Elkies28.K28Z043.datum034 hm1) ⟨90451, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum035 (mem452 Elkies28.K28Z043.datum035 hm2) ⟨90452, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148747

def part000 : List (Fin 149155) := [rowFin 148648, rowFin 148649, rowFin 148650, rowFin 148651, rowFin 148652, rowFin 148653, rowFin 148654, rowFin 148655, rowFin 148656, rowFin 148657]

def part001 : List (Fin 149155) := [rowFin 148658, rowFin 148659, rowFin 148660, rowFin 148661, rowFin 148662, rowFin 148663, rowFin 148664, rowFin 148665, rowFin 148666, rowFin 148667]

def part002 : List (Fin 149155) := [rowFin 148668, rowFin 148669, rowFin 148670, rowFin 148671, rowFin 148672, rowFin 148673, rowFin 148674, rowFin 148675, rowFin 148676, rowFin 148677]

def part003 : List (Fin 149155) := [rowFin 148678, rowFin 148679, rowFin 148680, rowFin 148681, rowFin 148682, rowFin 148683, rowFin 148684, rowFin 148685, rowFin 148686, rowFin 148687]

def part004 : List (Fin 149155) := [rowFin 148688, rowFin 148689, rowFin 148690, rowFin 148691, rowFin 148692, rowFin 148693, rowFin 148694, rowFin 148695, rowFin 148696, rowFin 148697]

def part005 : List (Fin 149155) := [rowFin 148698, rowFin 148699, rowFin 148700, rowFin 148701, rowFin 148702, rowFin 148703, rowFin 148704, rowFin 148705, rowFin 148706, rowFin 148707]

def part006 : List (Fin 149155) := [rowFin 148708, rowFin 148709, rowFin 148710, rowFin 148711, rowFin 148712, rowFin 148713, rowFin 148714, rowFin 148715, rowFin 148716, rowFin 148717]

def part007 : List (Fin 149155) := [rowFin 148718, rowFin 148719, rowFin 148720, rowFin 148721, rowFin 148722, rowFin 148723, rowFin 148724, rowFin 148725, rowFin 148726, rowFin 148727]

def part008 : List (Fin 149155) := [rowFin 148728, rowFin 148729, rowFin 148730, rowFin 148731, rowFin 148732, rowFin 148733, rowFin 148734, rowFin 148735, rowFin 148736, rowFin 148737]

def part009 : List (Fin 149155) := [rowFin 148738, rowFin 148739, rowFin 148740, rowFin 148741, rowFin 148742, rowFin 148743, rowFin 148744, rowFin 148745, rowFin 148746, rowFin 148747]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148648.done (And.intro Row148649.done (And.intro Row148650.done (And.intro Row148651.done (And.intro Row148652.done (And.intro Row148653.done (And.intro Row148654.done (And.intro Row148655.done (And.intro Row148656.done (Row148657.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148658.done (And.intro Row148659.done (And.intro Row148660.done (And.intro Row148661.done (And.intro Row148662.done (And.intro Row148663.done (And.intro Row148664.done (And.intro Row148665.done (And.intro Row148666.done (Row148667.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148668.done (And.intro Row148669.done (And.intro Row148670.done (And.intro Row148671.done (And.intro Row148672.done (And.intro Row148673.done (And.intro Row148674.done (And.intro Row148675.done (And.intro Row148676.done (Row148677.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148678.done (And.intro Row148679.done (And.intro Row148680.done (And.intro Row148681.done (And.intro Row148682.done (And.intro Row148683.done (And.intro Row148684.done (And.intro Row148685.done (And.intro Row148686.done (Row148687.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148688.done (And.intro Row148689.done (And.intro Row148690.done (And.intro Row148691.done (And.intro Row148692.done (And.intro Row148693.done (And.intro Row148694.done (And.intro Row148695.done (And.intro Row148696.done (Row148697.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148698.done (And.intro Row148699.done (And.intro Row148700.done (And.intro Row148701.done (And.intro Row148702.done (And.intro Row148703.done (And.intro Row148704.done (And.intro Row148705.done (And.intro Row148706.done (Row148707.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148708.done (And.intro Row148709.done (And.intro Row148710.done (And.intro Row148711.done (And.intro Row148712.done (And.intro Row148713.done (And.intro Row148714.done (And.intro Row148715.done (And.intro Row148716.done (Row148717.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148718.done (And.intro Row148719.done (And.intro Row148720.done (And.intro Row148721.done (And.intro Row148722.done (And.intro Row148723.done (And.intro Row148724.done (And.intro Row148725.done (And.intro Row148726.done (Row148727.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148728.done (And.intro Row148729.done (And.intro Row148730.done (And.intro Row148731.done (And.intro Row148732.done (And.intro Row148733.done (And.intro Row148734.done (And.intro Row148735.done (And.intro Row148736.done (Row148737.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148738.done (And.intro Row148739.done (And.intro Row148740.done (And.intro Row148741.done (And.intro Row148742.done (And.intro Row148743.done (And.intro Row148744.done (And.intro Row148745.done (And.intro Row148746.done (Row148747.done)))))))))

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
end Elkies28.ScalarShards.G151
