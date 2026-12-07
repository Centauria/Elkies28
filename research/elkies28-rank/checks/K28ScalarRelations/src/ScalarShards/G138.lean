import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Z034
import roots.K28Z035

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G138
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem409 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C409.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N006.rawData,
    Elkies28.K28T00N051.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))

private lemma mem410 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C410.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N006.rawData,
    Elkies28.K28T00N051.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))

private lemma mem411 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C411.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N006.rawData,
    Elkies28.K28T00N051.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))

private lemma mem412 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C412.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N006.rawData,
    Elkies28.K28T00N051.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))

namespace Row147348
local instance : Fact (Nat.Prime 1049171) := ⟨Elkies28.K28Z034.datum569.prime⟩
noncomputable def split : SplitData 1049171 where
  t0 := Elkies28.K28Z034.datum569.translatedRoot
  t1 := Elkies28.K28Z034.datum570.translatedRoot
  t2 := Elkies28.K28Z034.datum571.translatedRoot
  exponent := Elkies28.K28Z034.datum569.exponent
  root0 := Elkies28.K28Z034.datum569.root
  root1 := Elkies28.K28Z034.datum570.root
  root2 := Elkies28.K28Z034.datum571.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147348)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81986, by decide⟩ ⟨81987, by decide⟩ ⟨81988, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147348) = [(81986, 2), (81987, 2), (81988, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum569 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum570 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum571 ∈ Elkies28.K28C409.rawData := by simp [Elkies28.K28C409.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum569 (mem409 Elkies28.K28Z034.datum569 hm0) ⟨81986, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum570 (mem409 Elkies28.K28Z034.datum570 hm1) ⟨81987, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum571 (mem409 Elkies28.K28Z034.datum571 hm2) ⟨81988, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147348

namespace Row147349
local instance : Fact (Nat.Prime 1049473) := ⟨Elkies28.K28Z034.datum583.prime⟩
noncomputable def split : SplitData 1049473 where
  t0 := Elkies28.K28Z034.datum583.translatedRoot
  t1 := Elkies28.K28Z034.datum584.translatedRoot
  t2 := Elkies28.K28Z034.datum585.translatedRoot
  exponent := Elkies28.K28Z034.datum583.exponent
  root0 := Elkies28.K28Z034.datum583.root
  root1 := Elkies28.K28Z034.datum584.root
  root2 := Elkies28.K28Z034.datum585.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147349)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82000, by decide⟩ ⟨82001, by decide⟩ ⟨82002, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147349) = [(82000, 2), (82001, 2), (82002, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum583 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum584 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum585 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum583 (mem410 Elkies28.K28Z034.datum583 hm0) ⟨82000, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum584 (mem410 Elkies28.K28Z034.datum584 hm1) ⟨82001, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum585 (mem410 Elkies28.K28Z034.datum585 hm2) ⟨82002, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147349

namespace Row147350
local instance : Fact (Nat.Prime 1049549) := ⟨Elkies28.K28Z034.datum593.prime⟩
noncomputable def split : SplitData 1049549 where
  t0 := Elkies28.K28Z034.datum593.translatedRoot
  t1 := Elkies28.K28Z034.datum594.translatedRoot
  t2 := Elkies28.K28Z034.datum595.translatedRoot
  exponent := Elkies28.K28Z034.datum593.exponent
  root0 := Elkies28.K28Z034.datum593.root
  root1 := Elkies28.K28Z034.datum594.root
  root2 := Elkies28.K28Z034.datum595.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147350)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82010, by decide⟩ ⟨82011, by decide⟩ ⟨82012, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147350) = [(82010, 2), (82011, 2), (82012, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum593 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum594 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum595 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum593 (mem410 Elkies28.K28Z034.datum593 hm0) ⟨82010, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum594 (mem410 Elkies28.K28Z034.datum594 hm1) ⟨82011, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum595 (mem410 Elkies28.K28Z034.datum595 hm2) ⟨82012, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147350

namespace Row147351
local instance : Fact (Nat.Prime 1049569) := ⟨Elkies28.K28Z034.datum596.prime⟩
noncomputable def split : SplitData 1049569 where
  t0 := Elkies28.K28Z034.datum596.translatedRoot
  t1 := Elkies28.K28Z034.datum597.translatedRoot
  t2 := Elkies28.K28Z034.datum598.translatedRoot
  exponent := Elkies28.K28Z034.datum596.exponent
  root0 := Elkies28.K28Z034.datum596.root
  root1 := Elkies28.K28Z034.datum597.root
  root2 := Elkies28.K28Z034.datum598.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147351)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82013, by decide⟩ ⟨82014, by decide⟩ ⟨82015, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147351) = [(82013, 2), (82014, 2), (82015, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum596 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum597 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum598 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum596 (mem410 Elkies28.K28Z034.datum596 hm0) ⟨82013, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum597 (mem410 Elkies28.K28Z034.datum597 hm1) ⟨82014, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum598 (mem410 Elkies28.K28Z034.datum598 hm2) ⟨82015, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147351

namespace Row147352
local instance : Fact (Nat.Prime 1049677) := ⟨Elkies28.K28Z034.datum604.prime⟩
noncomputable def split : SplitData 1049677 where
  t0 := Elkies28.K28Z034.datum604.translatedRoot
  t1 := Elkies28.K28Z034.datum605.translatedRoot
  t2 := Elkies28.K28Z034.datum606.translatedRoot
  exponent := Elkies28.K28Z034.datum604.exponent
  root0 := Elkies28.K28Z034.datum604.root
  root1 := Elkies28.K28Z034.datum605.root
  root2 := Elkies28.K28Z034.datum606.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147352)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82021, by decide⟩ ⟨82022, by decide⟩ ⟨82023, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147352) = [(82021, 2), (82022, 2), (82023, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum604 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum605 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum606 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum604 (mem410 Elkies28.K28Z034.datum604 hm0) ⟨82021, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum605 (mem410 Elkies28.K28Z034.datum605 hm1) ⟨82022, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum606 (mem410 Elkies28.K28Z034.datum606 hm2) ⟨82023, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147352

namespace Row147353
local instance : Fact (Nat.Prime 1049681) := ⟨Elkies28.K28Z034.datum607.prime⟩
noncomputable def split : SplitData 1049681 where
  t0 := Elkies28.K28Z034.datum607.translatedRoot
  t1 := Elkies28.K28Z034.datum608.translatedRoot
  t2 := Elkies28.K28Z034.datum609.translatedRoot
  exponent := Elkies28.K28Z034.datum607.exponent
  root0 := Elkies28.K28Z034.datum607.root
  root1 := Elkies28.K28Z034.datum608.root
  root2 := Elkies28.K28Z034.datum609.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147353)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82024, by decide⟩ ⟨82025, by decide⟩ ⟨82026, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147353) = [(82024, 2), (82025, 2), (82026, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum607 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum608 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum609 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum607 (mem410 Elkies28.K28Z034.datum607 hm0) ⟨82024, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum608 (mem410 Elkies28.K28Z034.datum608 hm1) ⟨82025, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum609 (mem410 Elkies28.K28Z034.datum609 hm2) ⟨82026, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147353

namespace Row147354
local instance : Fact (Nat.Prime 1049773) := ⟨Elkies28.K28Z034.datum614.prime⟩
noncomputable def split : SplitData 1049773 where
  t0 := Elkies28.K28Z034.datum614.translatedRoot
  t1 := Elkies28.K28Z034.datum615.translatedRoot
  t2 := Elkies28.K28Z034.datum616.translatedRoot
  exponent := Elkies28.K28Z034.datum614.exponent
  root0 := Elkies28.K28Z034.datum614.root
  root1 := Elkies28.K28Z034.datum615.root
  root2 := Elkies28.K28Z034.datum616.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147354)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82031, by decide⟩ ⟨82032, by decide⟩ ⟨82033, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147354) = [(82031, 2), (82032, 2), (82033, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum614 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum615 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum616 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum614 (mem410 Elkies28.K28Z034.datum614 hm0) ⟨82031, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum615 (mem410 Elkies28.K28Z034.datum615 hm1) ⟨82032, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum616 (mem410 Elkies28.K28Z034.datum616 hm2) ⟨82033, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147354

namespace Row147355
local instance : Fact (Nat.Prime 1049833) := ⟨Elkies28.K28Z034.datum620.prime⟩
noncomputable def split : SplitData 1049833 where
  t0 := Elkies28.K28Z034.datum620.translatedRoot
  t1 := Elkies28.K28Z034.datum621.translatedRoot
  t2 := Elkies28.K28Z034.datum622.translatedRoot
  exponent := Elkies28.K28Z034.datum620.exponent
  root0 := Elkies28.K28Z034.datum620.root
  root1 := Elkies28.K28Z034.datum621.root
  root2 := Elkies28.K28Z034.datum622.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147355)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82037, by decide⟩ ⟨82038, by decide⟩ ⟨82039, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147355) = [(82037, 2), (82038, 2), (82039, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum620 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum621 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum622 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum620 (mem410 Elkies28.K28Z034.datum620 hm0) ⟨82037, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum621 (mem410 Elkies28.K28Z034.datum621 hm1) ⟨82038, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum622 (mem410 Elkies28.K28Z034.datum622 hm2) ⟨82039, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147355

namespace Row147356
local instance : Fact (Nat.Prime 1050167) := ⟨Elkies28.K28Z034.datum632.prime⟩
noncomputable def split : SplitData 1050167 where
  t0 := Elkies28.K28Z034.datum632.translatedRoot
  t1 := Elkies28.K28Z034.datum633.translatedRoot
  t2 := Elkies28.K28Z034.datum634.translatedRoot
  exponent := Elkies28.K28Z034.datum632.exponent
  root0 := Elkies28.K28Z034.datum632.root
  root1 := Elkies28.K28Z034.datum633.root
  root2 := Elkies28.K28Z034.datum634.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147356)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82049, by decide⟩ ⟨82050, by decide⟩ ⟨82051, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147356) = [(82049, 2), (82050, 2), (82051, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum632 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum633 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum634 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum632 (mem410 Elkies28.K28Z034.datum632 hm0) ⟨82049, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum633 (mem410 Elkies28.K28Z034.datum633 hm1) ⟨82050, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum634 (mem410 Elkies28.K28Z034.datum634 hm2) ⟨82051, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147356

namespace Row147357
local instance : Fact (Nat.Prime 1050229) := ⟨Elkies28.K28Z034.datum636.prime⟩
noncomputable def split : SplitData 1050229 where
  t0 := Elkies28.K28Z034.datum636.translatedRoot
  t1 := Elkies28.K28Z034.datum637.translatedRoot
  t2 := Elkies28.K28Z034.datum638.translatedRoot
  exponent := Elkies28.K28Z034.datum636.exponent
  root0 := Elkies28.K28Z034.datum636.root
  root1 := Elkies28.K28Z034.datum637.root
  root2 := Elkies28.K28Z034.datum638.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147357)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82053, by decide⟩ ⟨82054, by decide⟩ ⟨82055, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147357) = [(82053, 2), (82054, 2), (82055, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum636 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum637 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum638 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum636 (mem410 Elkies28.K28Z034.datum636 hm0) ⟨82053, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum637 (mem410 Elkies28.K28Z034.datum637 hm1) ⟨82054, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum638 (mem410 Elkies28.K28Z034.datum638 hm2) ⟨82055, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147357

namespace Row147358
local instance : Fact (Nat.Prime 1050593) := ⟨Elkies28.K28Z034.datum647.prime⟩
noncomputable def split : SplitData 1050593 where
  t0 := Elkies28.K28Z034.datum647.translatedRoot
  t1 := Elkies28.K28Z034.datum648.translatedRoot
  t2 := Elkies28.K28Z034.datum649.translatedRoot
  exponent := Elkies28.K28Z034.datum647.exponent
  root0 := Elkies28.K28Z034.datum647.root
  root1 := Elkies28.K28Z034.datum648.root
  root2 := Elkies28.K28Z034.datum649.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147358)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82064, by decide⟩ ⟨82065, by decide⟩ ⟨82066, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147358) = [(82064, 2), (82065, 2), (82066, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum647 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum648 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum649 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum647 (mem410 Elkies28.K28Z034.datum647 hm0) ⟨82064, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum648 (mem410 Elkies28.K28Z034.datum648 hm1) ⟨82065, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum649 (mem410 Elkies28.K28Z034.datum649 hm2) ⟨82066, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147358

namespace Row147359
local instance : Fact (Nat.Prime 1050631) := ⟨Elkies28.K28Z034.datum651.prime⟩
noncomputable def split : SplitData 1050631 where
  t0 := Elkies28.K28Z034.datum651.translatedRoot
  t1 := Elkies28.K28Z034.datum652.translatedRoot
  t2 := Elkies28.K28Z034.datum653.translatedRoot
  exponent := Elkies28.K28Z034.datum651.exponent
  root0 := Elkies28.K28Z034.datum651.root
  root1 := Elkies28.K28Z034.datum652.root
  root2 := Elkies28.K28Z034.datum653.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147359)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82068, by decide⟩ ⟨82069, by decide⟩ ⟨82070, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147359) = [(82068, 2), (82069, 2), (82070, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum651 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum652 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum653 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum651 (mem410 Elkies28.K28Z034.datum651 hm0) ⟨82068, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum652 (mem410 Elkies28.K28Z034.datum652 hm1) ⟨82069, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum653 (mem410 Elkies28.K28Z034.datum653 hm2) ⟨82070, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147359

namespace Row147360
local instance : Fact (Nat.Prime 1050739) := ⟨Elkies28.K28Z034.datum657.prime⟩
noncomputable def split : SplitData 1050739 where
  t0 := Elkies28.K28Z034.datum657.translatedRoot
  t1 := Elkies28.K28Z034.datum658.translatedRoot
  t2 := Elkies28.K28Z034.datum659.translatedRoot
  exponent := Elkies28.K28Z034.datum657.exponent
  root0 := Elkies28.K28Z034.datum657.root
  root1 := Elkies28.K28Z034.datum658.root
  root2 := Elkies28.K28Z034.datum659.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147360)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82074, by decide⟩ ⟨82075, by decide⟩ ⟨82076, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147360) = [(82074, 2), (82075, 2), (82076, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum657 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum658 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum659 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum657 (mem410 Elkies28.K28Z034.datum657 hm0) ⟨82074, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum658 (mem410 Elkies28.K28Z034.datum658 hm1) ⟨82075, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum659 (mem410 Elkies28.K28Z034.datum659 hm2) ⟨82076, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147360

namespace Row147361
local instance : Fact (Nat.Prime 1050781) := ⟨Elkies28.K28Z034.datum662.prime⟩
noncomputable def split : SplitData 1050781 where
  t0 := Elkies28.K28Z034.datum662.translatedRoot
  t1 := Elkies28.K28Z034.datum663.translatedRoot
  t2 := Elkies28.K28Z034.datum664.translatedRoot
  exponent := Elkies28.K28Z034.datum662.exponent
  root0 := Elkies28.K28Z034.datum662.root
  root1 := Elkies28.K28Z034.datum663.root
  root2 := Elkies28.K28Z034.datum664.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147361)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82079, by decide⟩ ⟨82080, by decide⟩ ⟨82081, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147361) = [(82079, 2), (82080, 2), (82081, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum662 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum663 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum664 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum662 (mem410 Elkies28.K28Z034.datum662 hm0) ⟨82079, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum663 (mem410 Elkies28.K28Z034.datum663 hm1) ⟨82080, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum664 (mem410 Elkies28.K28Z034.datum664 hm2) ⟨82081, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147361

namespace Row147362
local instance : Fact (Nat.Prime 1050817) := ⟨Elkies28.K28Z034.datum666.prime⟩
noncomputable def split : SplitData 1050817 where
  t0 := Elkies28.K28Z034.datum666.translatedRoot
  t1 := Elkies28.K28Z034.datum667.translatedRoot
  t2 := Elkies28.K28Z034.datum668.translatedRoot
  exponent := Elkies28.K28Z034.datum666.exponent
  root0 := Elkies28.K28Z034.datum666.root
  root1 := Elkies28.K28Z034.datum667.root
  root2 := Elkies28.K28Z034.datum668.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147362)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82083, by decide⟩ ⟨82084, by decide⟩ ⟨82085, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147362) = [(82083, 2), (82084, 2), (82085, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum666 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum667 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum668 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum666 (mem410 Elkies28.K28Z034.datum666 hm0) ⟨82083, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum667 (mem410 Elkies28.K28Z034.datum667 hm1) ⟨82084, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum668 (mem410 Elkies28.K28Z034.datum668 hm2) ⟨82085, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147362

namespace Row147363
local instance : Fact (Nat.Prime 1050887) := ⟨Elkies28.K28Z034.datum670.prime⟩
noncomputable def split : SplitData 1050887 where
  t0 := Elkies28.K28Z034.datum670.translatedRoot
  t1 := Elkies28.K28Z034.datum671.translatedRoot
  t2 := Elkies28.K28Z034.datum672.translatedRoot
  exponent := Elkies28.K28Z034.datum670.exponent
  root0 := Elkies28.K28Z034.datum670.root
  root1 := Elkies28.K28Z034.datum671.root
  root2 := Elkies28.K28Z034.datum672.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147363)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82087, by decide⟩ ⟨82088, by decide⟩ ⟨82089, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147363) = [(82087, 2), (82088, 2), (82089, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum670 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum671 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum672 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum670 (mem410 Elkies28.K28Z034.datum670 hm0) ⟨82087, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum671 (mem410 Elkies28.K28Z034.datum671 hm1) ⟨82088, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum672 (mem410 Elkies28.K28Z034.datum672 hm2) ⟨82089, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147363

namespace Row147364
local instance : Fact (Nat.Prime 1050901) := ⟨Elkies28.K28Z034.datum674.prime⟩
noncomputable def split : SplitData 1050901 where
  t0 := Elkies28.K28Z034.datum674.translatedRoot
  t1 := Elkies28.K28Z034.datum675.translatedRoot
  t2 := Elkies28.K28Z034.datum676.translatedRoot
  exponent := Elkies28.K28Z034.datum674.exponent
  root0 := Elkies28.K28Z034.datum674.root
  root1 := Elkies28.K28Z034.datum675.root
  root2 := Elkies28.K28Z034.datum676.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147364)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82091, by decide⟩ ⟨82092, by decide⟩ ⟨82093, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147364) = [(82091, 2), (82092, 2), (82093, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum674 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum675 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum676 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum674 (mem410 Elkies28.K28Z034.datum674 hm0) ⟨82091, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum675 (mem410 Elkies28.K28Z034.datum675 hm1) ⟨82092, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum676 (mem410 Elkies28.K28Z034.datum676 hm2) ⟨82093, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147364

namespace Row147365
local instance : Fact (Nat.Prime 1050977) := ⟨Elkies28.K28Z034.datum680.prime⟩
noncomputable def split : SplitData 1050977 where
  t0 := Elkies28.K28Z034.datum680.translatedRoot
  t1 := Elkies28.K28Z034.datum681.translatedRoot
  t2 := Elkies28.K28Z034.datum682.translatedRoot
  exponent := Elkies28.K28Z034.datum680.exponent
  root0 := Elkies28.K28Z034.datum680.root
  root1 := Elkies28.K28Z034.datum681.root
  root2 := Elkies28.K28Z034.datum682.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147365)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82097, by decide⟩ ⟨82098, by decide⟩ ⟨82099, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147365) = [(82097, 2), (82098, 2), (82099, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum680 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum681 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum682 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum680 (mem410 Elkies28.K28Z034.datum680 hm0) ⟨82097, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum681 (mem410 Elkies28.K28Z034.datum681 hm1) ⟨82098, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum682 (mem410 Elkies28.K28Z034.datum682 hm2) ⟨82099, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147365

namespace Row147366
local instance : Fact (Nat.Prime 1051003) := ⟨Elkies28.K28Z034.datum683.prime⟩
noncomputable def split : SplitData 1051003 where
  t0 := Elkies28.K28Z034.datum683.translatedRoot
  t1 := Elkies28.K28Z034.datum684.translatedRoot
  t2 := Elkies28.K28Z034.datum685.translatedRoot
  exponent := Elkies28.K28Z034.datum683.exponent
  root0 := Elkies28.K28Z034.datum683.root
  root1 := Elkies28.K28Z034.datum684.root
  root2 := Elkies28.K28Z034.datum685.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147366)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82100, by decide⟩ ⟨82101, by decide⟩ ⟨82102, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147366) = [(82100, 2), (82101, 2), (82102, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum683 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum684 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum685 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum683 (mem410 Elkies28.K28Z034.datum683 hm0) ⟨82100, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum684 (mem410 Elkies28.K28Z034.datum684 hm1) ⟨82101, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum685 (mem410 Elkies28.K28Z034.datum685 hm2) ⟨82102, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147366

namespace Row147367
local instance : Fact (Nat.Prime 1051009) := ⟨Elkies28.K28Z034.datum687.prime⟩
noncomputable def split : SplitData 1051009 where
  t0 := Elkies28.K28Z034.datum687.translatedRoot
  t1 := Elkies28.K28Z034.datum688.translatedRoot
  t2 := Elkies28.K28Z034.datum689.translatedRoot
  exponent := Elkies28.K28Z034.datum687.exponent
  root0 := Elkies28.K28Z034.datum687.root
  root1 := Elkies28.K28Z034.datum688.root
  root2 := Elkies28.K28Z034.datum689.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147367)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82104, by decide⟩ ⟨82105, by decide⟩ ⟨82106, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147367) = [(82104, 2), (82105, 2), (82106, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum687 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum688 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum689 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum687 (mem410 Elkies28.K28Z034.datum687 hm0) ⟨82104, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum688 (mem410 Elkies28.K28Z034.datum688 hm1) ⟨82105, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum689 (mem410 Elkies28.K28Z034.datum689 hm2) ⟨82106, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147367

namespace Row147368
local instance : Fact (Nat.Prime 1051051) := ⟨Elkies28.K28Z034.datum691.prime⟩
noncomputable def split : SplitData 1051051 where
  t0 := Elkies28.K28Z034.datum691.translatedRoot
  t1 := Elkies28.K28Z034.datum692.translatedRoot
  t2 := Elkies28.K28Z034.datum693.translatedRoot
  exponent := Elkies28.K28Z034.datum691.exponent
  root0 := Elkies28.K28Z034.datum691.root
  root1 := Elkies28.K28Z034.datum692.root
  root2 := Elkies28.K28Z034.datum693.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147368)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82108, by decide⟩ ⟨82109, by decide⟩ ⟨82110, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147368) = [(82108, 2), (82109, 2), (82110, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum691 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum692 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum693 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum691 (mem410 Elkies28.K28Z034.datum691 hm0) ⟨82108, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum692 (mem410 Elkies28.K28Z034.datum692 hm1) ⟨82109, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum693 (mem410 Elkies28.K28Z034.datum693 hm2) ⟨82110, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147368

namespace Row147369
local instance : Fact (Nat.Prime 1051157) := ⟨Elkies28.K28Z034.datum697.prime⟩
noncomputable def split : SplitData 1051157 where
  t0 := Elkies28.K28Z034.datum697.translatedRoot
  t1 := Elkies28.K28Z034.datum698.translatedRoot
  t2 := Elkies28.K28Z034.datum699.translatedRoot
  exponent := Elkies28.K28Z034.datum697.exponent
  root0 := Elkies28.K28Z034.datum697.root
  root1 := Elkies28.K28Z034.datum698.root
  root2 := Elkies28.K28Z034.datum699.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147369)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82114, by decide⟩ ⟨82115, by decide⟩ ⟨82116, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147369) = [(82114, 2), (82115, 2), (82116, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum697 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum698 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum699 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum697 (mem410 Elkies28.K28Z034.datum697 hm0) ⟨82114, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum698 (mem410 Elkies28.K28Z034.datum698 hm1) ⟨82115, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum699 (mem410 Elkies28.K28Z034.datum699 hm2) ⟨82116, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147369

namespace Row147370
local instance : Fact (Nat.Prime 1051247) := ⟨Elkies28.K28Z034.datum702.prime⟩
noncomputable def split : SplitData 1051247 where
  t0 := Elkies28.K28Z034.datum702.translatedRoot
  t1 := Elkies28.K28Z034.datum703.translatedRoot
  t2 := Elkies28.K28Z034.datum704.translatedRoot
  exponent := Elkies28.K28Z034.datum702.exponent
  root0 := Elkies28.K28Z034.datum702.root
  root1 := Elkies28.K28Z034.datum703.root
  root2 := Elkies28.K28Z034.datum704.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147370)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82119, by decide⟩ ⟨82120, by decide⟩ ⟨82121, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147370) = [(82119, 2), (82120, 2), (82121, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum702 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum703 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum704 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum702 (mem410 Elkies28.K28Z034.datum702 hm0) ⟨82119, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum703 (mem410 Elkies28.K28Z034.datum703 hm1) ⟨82120, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum704 (mem410 Elkies28.K28Z034.datum704 hm2) ⟨82121, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147370

namespace Row147371
local instance : Fact (Nat.Prime 1051283) := ⟨Elkies28.K28Z034.datum706.prime⟩
noncomputable def split : SplitData 1051283 where
  t0 := Elkies28.K28Z034.datum706.translatedRoot
  t1 := Elkies28.K28Z034.datum707.translatedRoot
  t2 := Elkies28.K28Z034.datum708.translatedRoot
  exponent := Elkies28.K28Z034.datum706.exponent
  root0 := Elkies28.K28Z034.datum706.root
  root1 := Elkies28.K28Z034.datum707.root
  root2 := Elkies28.K28Z034.datum708.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147371)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82123, by decide⟩ ⟨82124, by decide⟩ ⟨82125, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147371) = [(82123, 2), (82124, 2), (82125, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum706 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum707 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum708 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum706 (mem410 Elkies28.K28Z034.datum706 hm0) ⟨82123, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum707 (mem410 Elkies28.K28Z034.datum707 hm1) ⟨82124, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum708 (mem410 Elkies28.K28Z034.datum708 hm2) ⟨82125, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147371

namespace Row147372
local instance : Fact (Nat.Prime 1051301) := ⟨Elkies28.K28Z034.datum710.prime⟩
noncomputable def split : SplitData 1051301 where
  t0 := Elkies28.K28Z034.datum710.translatedRoot
  t1 := Elkies28.K28Z034.datum711.translatedRoot
  t2 := Elkies28.K28Z034.datum712.translatedRoot
  exponent := Elkies28.K28Z034.datum710.exponent
  root0 := Elkies28.K28Z034.datum710.root
  root1 := Elkies28.K28Z034.datum711.root
  root2 := Elkies28.K28Z034.datum712.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147372)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82127, by decide⟩ ⟨82128, by decide⟩ ⟨82129, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147372) = [(82127, 2), (82128, 2), (82129, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum710 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum711 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum712 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum710 (mem410 Elkies28.K28Z034.datum710 hm0) ⟨82127, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum711 (mem410 Elkies28.K28Z034.datum711 hm1) ⟨82128, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum712 (mem410 Elkies28.K28Z034.datum712 hm2) ⟨82129, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147372

namespace Row147373
local instance : Fact (Nat.Prime 1051313) := ⟨Elkies28.K28Z034.datum713.prime⟩
noncomputable def split : SplitData 1051313 where
  t0 := Elkies28.K28Z034.datum713.translatedRoot
  t1 := Elkies28.K28Z034.datum714.translatedRoot
  t2 := Elkies28.K28Z034.datum715.translatedRoot
  exponent := Elkies28.K28Z034.datum713.exponent
  root0 := Elkies28.K28Z034.datum713.root
  root1 := Elkies28.K28Z034.datum714.root
  root2 := Elkies28.K28Z034.datum715.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147373)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82130, by decide⟩ ⟨82131, by decide⟩ ⟨82132, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147373) = [(82130, 2), (82131, 2), (82132, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum713 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum714 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum715 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum713 (mem410 Elkies28.K28Z034.datum713 hm0) ⟨82130, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum714 (mem410 Elkies28.K28Z034.datum714 hm1) ⟨82131, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum715 (mem410 Elkies28.K28Z034.datum715 hm2) ⟨82132, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147373

namespace Row147374
local instance : Fact (Nat.Prime 1051319) := ⟨Elkies28.K28Z034.datum716.prime⟩
noncomputable def split : SplitData 1051319 where
  t0 := Elkies28.K28Z034.datum716.translatedRoot
  t1 := Elkies28.K28Z034.datum717.translatedRoot
  t2 := Elkies28.K28Z034.datum718.translatedRoot
  exponent := Elkies28.K28Z034.datum716.exponent
  root0 := Elkies28.K28Z034.datum716.root
  root1 := Elkies28.K28Z034.datum717.root
  root2 := Elkies28.K28Z034.datum718.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147374)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82133, by decide⟩ ⟨82134, by decide⟩ ⟨82135, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147374) = [(82133, 2), (82134, 2), (82135, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum716 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum717 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum718 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum716 (mem410 Elkies28.K28Z034.datum716 hm0) ⟨82133, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum717 (mem410 Elkies28.K28Z034.datum717 hm1) ⟨82134, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum718 (mem410 Elkies28.K28Z034.datum718 hm2) ⟨82135, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147374

namespace Row147375
local instance : Fact (Nat.Prime 1051373) := ⟨Elkies28.K28Z034.datum720.prime⟩
noncomputable def split : SplitData 1051373 where
  t0 := Elkies28.K28Z034.datum720.translatedRoot
  t1 := Elkies28.K28Z034.datum721.translatedRoot
  t2 := Elkies28.K28Z034.datum722.translatedRoot
  exponent := Elkies28.K28Z034.datum720.exponent
  root0 := Elkies28.K28Z034.datum720.root
  root1 := Elkies28.K28Z034.datum721.root
  root2 := Elkies28.K28Z034.datum722.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147375)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82137, by decide⟩ ⟨82138, by decide⟩ ⟨82139, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147375) = [(82137, 2), (82138, 2), (82139, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum720 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum721 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum722 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum720 (mem410 Elkies28.K28Z034.datum720 hm0) ⟨82137, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum721 (mem410 Elkies28.K28Z034.datum721 hm1) ⟨82138, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum722 (mem410 Elkies28.K28Z034.datum722 hm2) ⟨82139, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147375

namespace Row147376
local instance : Fact (Nat.Prime 1051409) := ⟨Elkies28.K28Z034.datum724.prime⟩
noncomputable def split : SplitData 1051409 where
  t0 := Elkies28.K28Z034.datum724.translatedRoot
  t1 := Elkies28.K28Z034.datum725.translatedRoot
  t2 := Elkies28.K28Z034.datum726.translatedRoot
  exponent := Elkies28.K28Z034.datum724.exponent
  root0 := Elkies28.K28Z034.datum724.root
  root1 := Elkies28.K28Z034.datum725.root
  root2 := Elkies28.K28Z034.datum726.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147376)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82141, by decide⟩ ⟨82142, by decide⟩ ⟨82143, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147376) = [(82141, 2), (82142, 2), (82143, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum724 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum725 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum726 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum724 (mem410 Elkies28.K28Z034.datum724 hm0) ⟨82141, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum725 (mem410 Elkies28.K28Z034.datum725 hm1) ⟨82142, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum726 (mem410 Elkies28.K28Z034.datum726 hm2) ⟨82143, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147376

namespace Row147377
local instance : Fact (Nat.Prime 1051553) := ⟨Elkies28.K28Z034.datum732.prime⟩
noncomputable def split : SplitData 1051553 where
  t0 := Elkies28.K28Z034.datum732.translatedRoot
  t1 := Elkies28.K28Z034.datum733.translatedRoot
  t2 := Elkies28.K28Z034.datum734.translatedRoot
  exponent := Elkies28.K28Z034.datum732.exponent
  root0 := Elkies28.K28Z034.datum732.root
  root1 := Elkies28.K28Z034.datum733.root
  root2 := Elkies28.K28Z034.datum734.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147377)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82149, by decide⟩ ⟨82150, by decide⟩ ⟨82151, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147377) = [(82149, 2), (82150, 2), (82151, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum732 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum733 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum734 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum732 (mem410 Elkies28.K28Z034.datum732 hm0) ⟨82149, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum733 (mem410 Elkies28.K28Z034.datum733 hm1) ⟨82150, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum734 (mem410 Elkies28.K28Z034.datum734 hm2) ⟨82151, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147377

namespace Row147378
local instance : Fact (Nat.Prime 1051607) := ⟨Elkies28.K28Z034.datum738.prime⟩
noncomputable def split : SplitData 1051607 where
  t0 := Elkies28.K28Z034.datum738.translatedRoot
  t1 := Elkies28.K28Z034.datum739.translatedRoot
  t2 := Elkies28.K28Z034.datum740.translatedRoot
  exponent := Elkies28.K28Z034.datum738.exponent
  root0 := Elkies28.K28Z034.datum738.root
  root1 := Elkies28.K28Z034.datum739.root
  root2 := Elkies28.K28Z034.datum740.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147378)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82155, by decide⟩ ⟨82156, by decide⟩ ⟨82157, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147378) = [(82155, 2), (82156, 2), (82157, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum738 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum739 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum740 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum738 (mem410 Elkies28.K28Z034.datum738 hm0) ⟨82155, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum739 (mem410 Elkies28.K28Z034.datum739 hm1) ⟨82156, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum740 (mem410 Elkies28.K28Z034.datum740 hm2) ⟨82157, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147378

namespace Row147379
local instance : Fact (Nat.Prime 1051619) := ⟨Elkies28.K28Z034.datum741.prime⟩
noncomputable def split : SplitData 1051619 where
  t0 := Elkies28.K28Z034.datum741.translatedRoot
  t1 := Elkies28.K28Z034.datum742.translatedRoot
  t2 := Elkies28.K28Z034.datum743.translatedRoot
  exponent := Elkies28.K28Z034.datum741.exponent
  root0 := Elkies28.K28Z034.datum741.root
  root1 := Elkies28.K28Z034.datum742.root
  root2 := Elkies28.K28Z034.datum743.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147379)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82158, by decide⟩ ⟨82159, by decide⟩ ⟨82160, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147379) = [(82158, 2), (82159, 2), (82160, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum741 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum742 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum743 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum741 (mem410 Elkies28.K28Z034.datum741 hm0) ⟨82158, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum742 (mem410 Elkies28.K28Z034.datum742 hm1) ⟨82159, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum743 (mem410 Elkies28.K28Z034.datum743 hm2) ⟨82160, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147379

namespace Row147380
local instance : Fact (Nat.Prime 1051621) := ⟨Elkies28.K28Z034.datum744.prime⟩
noncomputable def split : SplitData 1051621 where
  t0 := Elkies28.K28Z034.datum744.translatedRoot
  t1 := Elkies28.K28Z034.datum745.translatedRoot
  t2 := Elkies28.K28Z034.datum746.translatedRoot
  exponent := Elkies28.K28Z034.datum744.exponent
  root0 := Elkies28.K28Z034.datum744.root
  root1 := Elkies28.K28Z034.datum745.root
  root2 := Elkies28.K28Z034.datum746.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147380)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82161, by decide⟩ ⟨82162, by decide⟩ ⟨82163, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147380) = [(82161, 2), (82162, 2), (82163, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum744 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum745 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum746 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum744 (mem410 Elkies28.K28Z034.datum744 hm0) ⟨82161, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum745 (mem410 Elkies28.K28Z034.datum745 hm1) ⟨82162, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum746 (mem410 Elkies28.K28Z034.datum746 hm2) ⟨82163, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147380

namespace Row147381
local instance : Fact (Nat.Prime 1051781) := ⟨Elkies28.K28Z034.datum754.prime⟩
noncomputable def split : SplitData 1051781 where
  t0 := Elkies28.K28Z034.datum754.translatedRoot
  t1 := Elkies28.K28Z034.datum755.translatedRoot
  t2 := Elkies28.K28Z034.datum756.translatedRoot
  exponent := Elkies28.K28Z034.datum754.exponent
  root0 := Elkies28.K28Z034.datum754.root
  root1 := Elkies28.K28Z034.datum755.root
  root2 := Elkies28.K28Z034.datum756.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147381)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82171, by decide⟩ ⟨82172, by decide⟩ ⟨82173, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147381) = [(82171, 2), (82172, 2), (82173, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum754 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum755 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum756 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum754 (mem410 Elkies28.K28Z034.datum754 hm0) ⟨82171, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum755 (mem410 Elkies28.K28Z034.datum755 hm1) ⟨82172, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum756 (mem410 Elkies28.K28Z034.datum756 hm2) ⟨82173, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147381

namespace Row147382
local instance : Fact (Nat.Prime 1051829) := ⟨Elkies28.K28Z034.datum759.prime⟩
noncomputable def split : SplitData 1051829 where
  t0 := Elkies28.K28Z034.datum759.translatedRoot
  t1 := Elkies28.K28Z034.datum760.translatedRoot
  t2 := Elkies28.K28Z034.datum761.translatedRoot
  exponent := Elkies28.K28Z034.datum759.exponent
  root0 := Elkies28.K28Z034.datum759.root
  root1 := Elkies28.K28Z034.datum760.root
  root2 := Elkies28.K28Z034.datum761.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147382)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82176, by decide⟩ ⟨82177, by decide⟩ ⟨82178, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147382) = [(82176, 2), (82177, 2), (82178, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum759 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum760 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum761 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum759 (mem410 Elkies28.K28Z034.datum759 hm0) ⟨82176, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum760 (mem410 Elkies28.K28Z034.datum760 hm1) ⟨82177, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum761 (mem410 Elkies28.K28Z034.datum761 hm2) ⟨82178, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147382

namespace Row147383
local instance : Fact (Nat.Prime 1051849) := ⟨Elkies28.K28Z034.datum763.prime⟩
noncomputable def split : SplitData 1051849 where
  t0 := Elkies28.K28Z034.datum763.translatedRoot
  t1 := Elkies28.K28Z034.datum764.translatedRoot
  t2 := Elkies28.K28Z034.datum765.translatedRoot
  exponent := Elkies28.K28Z034.datum763.exponent
  root0 := Elkies28.K28Z034.datum763.root
  root1 := Elkies28.K28Z034.datum764.root
  root2 := Elkies28.K28Z034.datum765.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147383)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82180, by decide⟩ ⟨82181, by decide⟩ ⟨82182, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147383) = [(82180, 2), (82181, 2), (82182, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum763 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum764 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum765 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum763 (mem410 Elkies28.K28Z034.datum763 hm0) ⟨82180, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum764 (mem410 Elkies28.K28Z034.datum764 hm1) ⟨82181, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum765 (mem410 Elkies28.K28Z034.datum765 hm2) ⟨82182, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147383

namespace Row147384
local instance : Fact (Nat.Prime 1051957) := ⟨Elkies28.K28Z034.datum771.prime⟩
noncomputable def split : SplitData 1051957 where
  t0 := Elkies28.K28Z034.datum771.translatedRoot
  t1 := Elkies28.K28Z034.datum772.translatedRoot
  t2 := Elkies28.K28Z034.datum773.translatedRoot
  exponent := Elkies28.K28Z034.datum771.exponent
  root0 := Elkies28.K28Z034.datum771.root
  root1 := Elkies28.K28Z034.datum772.root
  root2 := Elkies28.K28Z034.datum773.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147384)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82188, by decide⟩ ⟨82189, by decide⟩ ⟨82190, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147384) = [(82188, 2), (82189, 2), (82190, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum771 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum772 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum773 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum771 (mem410 Elkies28.K28Z034.datum771 hm0) ⟨82188, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum772 (mem410 Elkies28.K28Z034.datum772 hm1) ⟨82189, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum773 (mem410 Elkies28.K28Z034.datum773 hm2) ⟨82190, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147384

namespace Row147385
local instance : Fact (Nat.Prime 1052063) := ⟨Elkies28.K28Z034.datum780.prime⟩
noncomputable def split : SplitData 1052063 where
  t0 := Elkies28.K28Z034.datum780.translatedRoot
  t1 := Elkies28.K28Z034.datum781.translatedRoot
  t2 := Elkies28.K28Z034.datum782.translatedRoot
  exponent := Elkies28.K28Z034.datum780.exponent
  root0 := Elkies28.K28Z034.datum780.root
  root1 := Elkies28.K28Z034.datum781.root
  root2 := Elkies28.K28Z034.datum782.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147385)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82197, by decide⟩ ⟨82198, by decide⟩ ⟨82199, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147385) = [(82197, 2), (82198, 2), (82199, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum780 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum781 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum782 ∈ Elkies28.K28C410.rawData := by simp [Elkies28.K28C410.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum780 (mem410 Elkies28.K28Z034.datum780 hm0) ⟨82197, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum781 (mem410 Elkies28.K28Z034.datum781 hm1) ⟨82198, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum782 (mem410 Elkies28.K28Z034.datum782 hm2) ⟨82199, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147385

namespace Row147386
local instance : Fact (Nat.Prime 1052203) := ⟨Elkies28.K28Z034.datum787.prime⟩
noncomputable def split : SplitData 1052203 where
  t0 := Elkies28.K28Z034.datum787.translatedRoot
  t1 := Elkies28.K28Z034.datum788.translatedRoot
  t2 := Elkies28.K28Z034.datum789.translatedRoot
  exponent := Elkies28.K28Z034.datum787.exponent
  root0 := Elkies28.K28Z034.datum787.root
  root1 := Elkies28.K28Z034.datum788.root
  root2 := Elkies28.K28Z034.datum789.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147386)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82204, by decide⟩ ⟨82205, by decide⟩ ⟨82206, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147386) = [(82204, 2), (82205, 2), (82206, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum787 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum788 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum789 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum787 (mem411 Elkies28.K28Z034.datum787 hm0) ⟨82204, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum788 (mem411 Elkies28.K28Z034.datum788 hm1) ⟨82205, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum789 (mem411 Elkies28.K28Z034.datum789 hm2) ⟨82206, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147386

namespace Row147387
local instance : Fact (Nat.Prime 1052221) := ⟨Elkies28.K28Z034.datum790.prime⟩
noncomputable def split : SplitData 1052221 where
  t0 := Elkies28.K28Z034.datum790.translatedRoot
  t1 := Elkies28.K28Z034.datum791.translatedRoot
  t2 := Elkies28.K28Z034.datum792.translatedRoot
  exponent := Elkies28.K28Z034.datum790.exponent
  root0 := Elkies28.K28Z034.datum790.root
  root1 := Elkies28.K28Z034.datum791.root
  root2 := Elkies28.K28Z034.datum792.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147387)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82207, by decide⟩ ⟨82208, by decide⟩ ⟨82209, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147387) = [(82207, 2), (82208, 2), (82209, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum790 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum791 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum792 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum790 (mem411 Elkies28.K28Z034.datum790 hm0) ⟨82207, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum791 (mem411 Elkies28.K28Z034.datum791 hm1) ⟨82208, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum792 (mem411 Elkies28.K28Z034.datum792 hm2) ⟨82209, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147387

namespace Row147388
local instance : Fact (Nat.Prime 1052281) := ⟨Elkies28.K28Z034.datum796.prime⟩
noncomputable def split : SplitData 1052281 where
  t0 := Elkies28.K28Z034.datum796.translatedRoot
  t1 := Elkies28.K28Z034.datum797.translatedRoot
  t2 := Elkies28.K28Z034.datum798.translatedRoot
  exponent := Elkies28.K28Z034.datum796.exponent
  root0 := Elkies28.K28Z034.datum796.root
  root1 := Elkies28.K28Z034.datum797.root
  root2 := Elkies28.K28Z034.datum798.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147388)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82213, by decide⟩ ⟨82214, by decide⟩ ⟨82215, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147388) = [(82213, 2), (82214, 2), (82215, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum796 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum797 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum798 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum796 (mem411 Elkies28.K28Z034.datum796 hm0) ⟨82213, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum797 (mem411 Elkies28.K28Z034.datum797 hm1) ⟨82214, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum798 (mem411 Elkies28.K28Z034.datum798 hm2) ⟨82215, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147388

namespace Row147389
local instance : Fact (Nat.Prime 1052287) := ⟨Elkies28.K28Z034.datum799.prime⟩
noncomputable def split : SplitData 1052287 where
  t0 := Elkies28.K28Z034.datum799.translatedRoot
  t1 := Elkies28.K28Z034.datum800.translatedRoot
  t2 := Elkies28.K28Z034.datum801.translatedRoot
  exponent := Elkies28.K28Z034.datum799.exponent
  root0 := Elkies28.K28Z034.datum799.root
  root1 := Elkies28.K28Z034.datum800.root
  root2 := Elkies28.K28Z034.datum801.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147389)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82216, by decide⟩ ⟨82217, by decide⟩ ⟨82218, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147389) = [(82216, 2), (82217, 2), (82218, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum799 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum800 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum801 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum799 (mem411 Elkies28.K28Z034.datum799 hm0) ⟨82216, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum800 (mem411 Elkies28.K28Z034.datum800 hm1) ⟨82217, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum801 (mem411 Elkies28.K28Z034.datum801 hm2) ⟨82218, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147389

namespace Row147390
local instance : Fact (Nat.Prime 1052489) := ⟨Elkies28.K28Z034.datum809.prime⟩
noncomputable def split : SplitData 1052489 where
  t0 := Elkies28.K28Z034.datum809.translatedRoot
  t1 := Elkies28.K28Z034.datum810.translatedRoot
  t2 := Elkies28.K28Z034.datum811.translatedRoot
  exponent := Elkies28.K28Z034.datum809.exponent
  root0 := Elkies28.K28Z034.datum809.root
  root1 := Elkies28.K28Z034.datum810.root
  root2 := Elkies28.K28Z034.datum811.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147390)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82226, by decide⟩ ⟨82227, by decide⟩ ⟨82228, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147390) = [(82226, 2), (82227, 2), (82228, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum809 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum810 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum811 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum809 (mem411 Elkies28.K28Z034.datum809 hm0) ⟨82226, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum810 (mem411 Elkies28.K28Z034.datum810 hm1) ⟨82227, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum811 (mem411 Elkies28.K28Z034.datum811 hm2) ⟨82228, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147390

namespace Row147391
local instance : Fact (Nat.Prime 1052533) := ⟨Elkies28.K28Z034.datum813.prime⟩
noncomputable def split : SplitData 1052533 where
  t0 := Elkies28.K28Z034.datum813.translatedRoot
  t1 := Elkies28.K28Z034.datum814.translatedRoot
  t2 := Elkies28.K28Z034.datum815.translatedRoot
  exponent := Elkies28.K28Z034.datum813.exponent
  root0 := Elkies28.K28Z034.datum813.root
  root1 := Elkies28.K28Z034.datum814.root
  root2 := Elkies28.K28Z034.datum815.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147391)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82230, by decide⟩ ⟨82231, by decide⟩ ⟨82232, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147391) = [(82230, 2), (82231, 2), (82232, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum813 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum814 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum815 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum813 (mem411 Elkies28.K28Z034.datum813 hm0) ⟨82230, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum814 (mem411 Elkies28.K28Z034.datum814 hm1) ⟨82231, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum815 (mem411 Elkies28.K28Z034.datum815 hm2) ⟨82232, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147391

namespace Row147392
local instance : Fact (Nat.Prime 1052551) := ⟨Elkies28.K28Z034.datum817.prime⟩
noncomputable def split : SplitData 1052551 where
  t0 := Elkies28.K28Z034.datum817.translatedRoot
  t1 := Elkies28.K28Z034.datum818.translatedRoot
  t2 := Elkies28.K28Z034.datum819.translatedRoot
  exponent := Elkies28.K28Z034.datum817.exponent
  root0 := Elkies28.K28Z034.datum817.root
  root1 := Elkies28.K28Z034.datum818.root
  root2 := Elkies28.K28Z034.datum819.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147392)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82234, by decide⟩ ⟨82235, by decide⟩ ⟨82236, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147392) = [(82234, 2), (82235, 2), (82236, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum817 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum818 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum819 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum817 (mem411 Elkies28.K28Z034.datum817 hm0) ⟨82234, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum818 (mem411 Elkies28.K28Z034.datum818 hm1) ⟨82235, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum819 (mem411 Elkies28.K28Z034.datum819 hm2) ⟨82236, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147392

namespace Row147393
local instance : Fact (Nat.Prime 1052561) := ⟨Elkies28.K28Z034.datum820.prime⟩
noncomputable def split : SplitData 1052561 where
  t0 := Elkies28.K28Z034.datum820.translatedRoot
  t1 := Elkies28.K28Z034.datum821.translatedRoot
  t2 := Elkies28.K28Z034.datum822.translatedRoot
  exponent := Elkies28.K28Z034.datum820.exponent
  root0 := Elkies28.K28Z034.datum820.root
  root1 := Elkies28.K28Z034.datum821.root
  root2 := Elkies28.K28Z034.datum822.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147393)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82237, by decide⟩ ⟨82238, by decide⟩ ⟨82239, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147393) = [(82237, 2), (82238, 2), (82239, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum820 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum821 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum822 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum820 (mem411 Elkies28.K28Z034.datum820 hm0) ⟨82237, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum821 (mem411 Elkies28.K28Z034.datum821 hm1) ⟨82238, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum822 (mem411 Elkies28.K28Z034.datum822 hm2) ⟨82239, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147393

namespace Row147394
local instance : Fact (Nat.Prime 1052563) := ⟨Elkies28.K28Z034.datum823.prime⟩
noncomputable def split : SplitData 1052563 where
  t0 := Elkies28.K28Z034.datum823.translatedRoot
  t1 := Elkies28.K28Z034.datum824.translatedRoot
  t2 := Elkies28.K28Z034.datum825.translatedRoot
  exponent := Elkies28.K28Z034.datum823.exponent
  root0 := Elkies28.K28Z034.datum823.root
  root1 := Elkies28.K28Z034.datum824.root
  root2 := Elkies28.K28Z034.datum825.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147394)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82240, by decide⟩ ⟨82241, by decide⟩ ⟨82242, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147394) = [(82240, 2), (82241, 2), (82242, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum823 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum824 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum825 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum823 (mem411 Elkies28.K28Z034.datum823 hm0) ⟨82240, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum824 (mem411 Elkies28.K28Z034.datum824 hm1) ⟨82241, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum825 (mem411 Elkies28.K28Z034.datum825 hm2) ⟨82242, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147394

namespace Row147395
local instance : Fact (Nat.Prime 1052573) := ⟨Elkies28.K28Z034.datum827.prime⟩
noncomputable def split : SplitData 1052573 where
  t0 := Elkies28.K28Z034.datum827.translatedRoot
  t1 := Elkies28.K28Z034.datum828.translatedRoot
  t2 := Elkies28.K28Z034.datum829.translatedRoot
  exponent := Elkies28.K28Z034.datum827.exponent
  root0 := Elkies28.K28Z034.datum827.root
  root1 := Elkies28.K28Z034.datum828.root
  root2 := Elkies28.K28Z034.datum829.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147395)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82244, by decide⟩ ⟨82245, by decide⟩ ⟨82246, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147395) = [(82244, 2), (82245, 2), (82246, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum827 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum828 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum829 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum827 (mem411 Elkies28.K28Z034.datum827 hm0) ⟨82244, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum828 (mem411 Elkies28.K28Z034.datum828 hm1) ⟨82245, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum829 (mem411 Elkies28.K28Z034.datum829 hm2) ⟨82246, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147395

namespace Row147396
local instance : Fact (Nat.Prime 1052609) := ⟨Elkies28.K28Z034.datum830.prime⟩
noncomputable def split : SplitData 1052609 where
  t0 := Elkies28.K28Z034.datum830.translatedRoot
  t1 := Elkies28.K28Z034.datum831.translatedRoot
  t2 := Elkies28.K28Z034.datum832.translatedRoot
  exponent := Elkies28.K28Z034.datum830.exponent
  root0 := Elkies28.K28Z034.datum830.root
  root1 := Elkies28.K28Z034.datum831.root
  root2 := Elkies28.K28Z034.datum832.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147396)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82247, by decide⟩ ⟨82248, by decide⟩ ⟨82249, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147396) = [(82247, 2), (82248, 2), (82249, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum830 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum831 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum832 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum830 (mem411 Elkies28.K28Z034.datum830 hm0) ⟨82247, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum831 (mem411 Elkies28.K28Z034.datum831 hm1) ⟨82248, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum832 (mem411 Elkies28.K28Z034.datum832 hm2) ⟨82249, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147396

namespace Row147397
local instance : Fact (Nat.Prime 1052707) := ⟨Elkies28.K28Z034.datum834.prime⟩
noncomputable def split : SplitData 1052707 where
  t0 := Elkies28.K28Z034.datum834.translatedRoot
  t1 := Elkies28.K28Z034.datum835.translatedRoot
  t2 := Elkies28.K28Z034.datum836.translatedRoot
  exponent := Elkies28.K28Z034.datum834.exponent
  root0 := Elkies28.K28Z034.datum834.root
  root1 := Elkies28.K28Z034.datum835.root
  root2 := Elkies28.K28Z034.datum836.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147397)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82251, by decide⟩ ⟨82252, by decide⟩ ⟨82253, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147397) = [(82251, 2), (82252, 2), (82253, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum834 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum835 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum836 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum834 (mem411 Elkies28.K28Z034.datum834 hm0) ⟨82251, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum835 (mem411 Elkies28.K28Z034.datum835 hm1) ⟨82252, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum836 (mem411 Elkies28.K28Z034.datum836 hm2) ⟨82253, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147397

namespace Row147398
local instance : Fact (Nat.Prime 1052797) := ⟨Elkies28.K28Z034.datum841.prime⟩
noncomputable def split : SplitData 1052797 where
  t0 := Elkies28.K28Z034.datum841.translatedRoot
  t1 := Elkies28.K28Z034.datum842.translatedRoot
  t2 := Elkies28.K28Z034.datum843.translatedRoot
  exponent := Elkies28.K28Z034.datum841.exponent
  root0 := Elkies28.K28Z034.datum841.root
  root1 := Elkies28.K28Z034.datum842.root
  root2 := Elkies28.K28Z034.datum843.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147398)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82258, by decide⟩ ⟨82259, by decide⟩ ⟨82260, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147398) = [(82258, 2), (82259, 2), (82260, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum841 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum842 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum843 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum841 (mem411 Elkies28.K28Z034.datum841 hm0) ⟨82258, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum842 (mem411 Elkies28.K28Z034.datum842 hm1) ⟨82259, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum843 (mem411 Elkies28.K28Z034.datum843 hm2) ⟨82260, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147398

namespace Row147399
local instance : Fact (Nat.Prime 1052939) := ⟨Elkies28.K28Z034.datum852.prime⟩
noncomputable def split : SplitData 1052939 where
  t0 := Elkies28.K28Z034.datum852.translatedRoot
  t1 := Elkies28.K28Z034.datum853.translatedRoot
  t2 := Elkies28.K28Z034.datum854.translatedRoot
  exponent := Elkies28.K28Z034.datum852.exponent
  root0 := Elkies28.K28Z034.datum852.root
  root1 := Elkies28.K28Z034.datum853.root
  root2 := Elkies28.K28Z034.datum854.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147399)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82269, by decide⟩ ⟨82270, by decide⟩ ⟨82271, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147399) = [(82269, 2), (82270, 2), (82271, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum852 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum853 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum854 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum852 (mem411 Elkies28.K28Z034.datum852 hm0) ⟨82269, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum853 (mem411 Elkies28.K28Z034.datum853 hm1) ⟨82270, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum854 (mem411 Elkies28.K28Z034.datum854 hm2) ⟨82271, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147399

namespace Row147400
local instance : Fact (Nat.Prime 1053007) := ⟨Elkies28.K28Z034.datum856.prime⟩
noncomputable def split : SplitData 1053007 where
  t0 := Elkies28.K28Z034.datum856.translatedRoot
  t1 := Elkies28.K28Z034.datum857.translatedRoot
  t2 := Elkies28.K28Z034.datum858.translatedRoot
  exponent := Elkies28.K28Z034.datum856.exponent
  root0 := Elkies28.K28Z034.datum856.root
  root1 := Elkies28.K28Z034.datum857.root
  root2 := Elkies28.K28Z034.datum858.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147400)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82273, by decide⟩ ⟨82274, by decide⟩ ⟨82275, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147400) = [(82273, 2), (82274, 2), (82275, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum856 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum857 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum858 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum856 (mem411 Elkies28.K28Z034.datum856 hm0) ⟨82273, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum857 (mem411 Elkies28.K28Z034.datum857 hm1) ⟨82274, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum858 (mem411 Elkies28.K28Z034.datum858 hm2) ⟨82275, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147400

namespace Row147401
local instance : Fact (Nat.Prime 1053179) := ⟨Elkies28.K28Z034.datum862.prime⟩
noncomputable def split : SplitData 1053179 where
  t0 := Elkies28.K28Z034.datum862.translatedRoot
  t1 := Elkies28.K28Z034.datum863.translatedRoot
  t2 := Elkies28.K28Z034.datum864.translatedRoot
  exponent := Elkies28.K28Z034.datum862.exponent
  root0 := Elkies28.K28Z034.datum862.root
  root1 := Elkies28.K28Z034.datum863.root
  root2 := Elkies28.K28Z034.datum864.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147401)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82279, by decide⟩ ⟨82280, by decide⟩ ⟨82281, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147401) = [(82279, 2), (82280, 2), (82281, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum862 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum863 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum864 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum862 (mem411 Elkies28.K28Z034.datum862 hm0) ⟨82279, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum863 (mem411 Elkies28.K28Z034.datum863 hm1) ⟨82280, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum864 (mem411 Elkies28.K28Z034.datum864 hm2) ⟨82281, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147401

namespace Row147402
local instance : Fact (Nat.Prime 1053197) := ⟨Elkies28.K28Z034.datum866.prime⟩
noncomputable def split : SplitData 1053197 where
  t0 := Elkies28.K28Z034.datum866.translatedRoot
  t1 := Elkies28.K28Z034.datum867.translatedRoot
  t2 := Elkies28.K28Z034.datum868.translatedRoot
  exponent := Elkies28.K28Z034.datum866.exponent
  root0 := Elkies28.K28Z034.datum866.root
  root1 := Elkies28.K28Z034.datum867.root
  root2 := Elkies28.K28Z034.datum868.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147402)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82283, by decide⟩ ⟨82284, by decide⟩ ⟨82285, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147402) = [(82283, 2), (82284, 2), (82285, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum866 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum867 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum868 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum866 (mem411 Elkies28.K28Z034.datum866 hm0) ⟨82283, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum867 (mem411 Elkies28.K28Z034.datum867 hm1) ⟨82284, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum868 (mem411 Elkies28.K28Z034.datum868 hm2) ⟨82285, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147402

namespace Row147403
local instance : Fact (Nat.Prime 1053257) := ⟨Elkies28.K28Z034.datum869.prime⟩
noncomputable def split : SplitData 1053257 where
  t0 := Elkies28.K28Z034.datum869.translatedRoot
  t1 := Elkies28.K28Z034.datum870.translatedRoot
  t2 := Elkies28.K28Z034.datum871.translatedRoot
  exponent := Elkies28.K28Z034.datum869.exponent
  root0 := Elkies28.K28Z034.datum869.root
  root1 := Elkies28.K28Z034.datum870.root
  root2 := Elkies28.K28Z034.datum871.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147403)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82286, by decide⟩ ⟨82287, by decide⟩ ⟨82288, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147403) = [(82286, 2), (82287, 2), (82288, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum869 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum870 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum871 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum869 (mem411 Elkies28.K28Z034.datum869 hm0) ⟨82286, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum870 (mem411 Elkies28.K28Z034.datum870 hm1) ⟨82287, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum871 (mem411 Elkies28.K28Z034.datum871 hm2) ⟨82288, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147403

namespace Row147404
local instance : Fact (Nat.Prime 1053259) := ⟨Elkies28.K28Z034.datum872.prime⟩
noncomputable def split : SplitData 1053259 where
  t0 := Elkies28.K28Z034.datum872.translatedRoot
  t1 := Elkies28.K28Z034.datum873.translatedRoot
  t2 := Elkies28.K28Z034.datum874.translatedRoot
  exponent := Elkies28.K28Z034.datum872.exponent
  root0 := Elkies28.K28Z034.datum872.root
  root1 := Elkies28.K28Z034.datum873.root
  root2 := Elkies28.K28Z034.datum874.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147404)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82289, by decide⟩ ⟨82290, by decide⟩ ⟨82291, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147404) = [(82289, 2), (82290, 2), (82291, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum872 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum873 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum874 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum872 (mem411 Elkies28.K28Z034.datum872 hm0) ⟨82289, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum873 (mem411 Elkies28.K28Z034.datum873 hm1) ⟨82290, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum874 (mem411 Elkies28.K28Z034.datum874 hm2) ⟨82291, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147404

namespace Row147405
local instance : Fact (Nat.Prime 1053319) := ⟨Elkies28.K28Z034.datum880.prime⟩
noncomputable def split : SplitData 1053319 where
  t0 := Elkies28.K28Z034.datum880.translatedRoot
  t1 := Elkies28.K28Z034.datum881.translatedRoot
  t2 := Elkies28.K28Z034.datum882.translatedRoot
  exponent := Elkies28.K28Z034.datum880.exponent
  root0 := Elkies28.K28Z034.datum880.root
  root1 := Elkies28.K28Z034.datum881.root
  root2 := Elkies28.K28Z034.datum882.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147405)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82297, by decide⟩ ⟨82298, by decide⟩ ⟨82299, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147405) = [(82297, 2), (82298, 2), (82299, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum880 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum881 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum882 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum880 (mem411 Elkies28.K28Z034.datum880 hm0) ⟨82297, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum881 (mem411 Elkies28.K28Z034.datum881 hm1) ⟨82298, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum882 (mem411 Elkies28.K28Z034.datum882 hm2) ⟨82299, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147405

namespace Row147406
local instance : Fact (Nat.Prime 1053593) := ⟨Elkies28.K28Z034.datum898.prime⟩
noncomputable def split : SplitData 1053593 where
  t0 := Elkies28.K28Z034.datum898.translatedRoot
  t1 := Elkies28.K28Z034.datum899.translatedRoot
  t2 := Elkies28.K28Z034.datum900.translatedRoot
  exponent := Elkies28.K28Z034.datum898.exponent
  root0 := Elkies28.K28Z034.datum898.root
  root1 := Elkies28.K28Z034.datum899.root
  root2 := Elkies28.K28Z034.datum900.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147406)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82315, by decide⟩ ⟨82316, by decide⟩ ⟨82317, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147406) = [(82315, 2), (82316, 2), (82317, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum898 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum899 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum900 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum898 (mem411 Elkies28.K28Z034.datum898 hm0) ⟨82315, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum899 (mem411 Elkies28.K28Z034.datum899 hm1) ⟨82316, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum900 (mem411 Elkies28.K28Z034.datum900 hm2) ⟨82317, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147406

namespace Row147407
local instance : Fact (Nat.Prime 1053697) := ⟨Elkies28.K28Z034.datum902.prime⟩
noncomputable def split : SplitData 1053697 where
  t0 := Elkies28.K28Z034.datum902.translatedRoot
  t1 := Elkies28.K28Z034.datum903.translatedRoot
  t2 := Elkies28.K28Z034.datum904.translatedRoot
  exponent := Elkies28.K28Z034.datum902.exponent
  root0 := Elkies28.K28Z034.datum902.root
  root1 := Elkies28.K28Z034.datum903.root
  root2 := Elkies28.K28Z034.datum904.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147407)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82319, by decide⟩ ⟨82320, by decide⟩ ⟨82321, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147407) = [(82319, 2), (82320, 2), (82321, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum902 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum903 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum904 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum902 (mem411 Elkies28.K28Z034.datum902 hm0) ⟨82319, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum903 (mem411 Elkies28.K28Z034.datum903 hm1) ⟨82320, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum904 (mem411 Elkies28.K28Z034.datum904 hm2) ⟨82321, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147407

namespace Row147408
local instance : Fact (Nat.Prime 1054003) := ⟨Elkies28.K28Z034.datum917.prime⟩
noncomputable def split : SplitData 1054003 where
  t0 := Elkies28.K28Z034.datum917.translatedRoot
  t1 := Elkies28.K28Z034.datum918.translatedRoot
  t2 := Elkies28.K28Z034.datum919.translatedRoot
  exponent := Elkies28.K28Z034.datum917.exponent
  root0 := Elkies28.K28Z034.datum917.root
  root1 := Elkies28.K28Z034.datum918.root
  root2 := Elkies28.K28Z034.datum919.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147408)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82334, by decide⟩ ⟨82335, by decide⟩ ⟨82336, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147408) = [(82334, 2), (82335, 2), (82336, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum917 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum918 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum919 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum917 (mem411 Elkies28.K28Z034.datum917 hm0) ⟨82334, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum918 (mem411 Elkies28.K28Z034.datum918 hm1) ⟨82335, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum919 (mem411 Elkies28.K28Z034.datum919 hm2) ⟨82336, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147408

namespace Row147409
local instance : Fact (Nat.Prime 1054073) := ⟨Elkies28.K28Z034.datum925.prime⟩
noncomputable def split : SplitData 1054073 where
  t0 := Elkies28.K28Z034.datum925.translatedRoot
  t1 := Elkies28.K28Z034.datum926.translatedRoot
  t2 := Elkies28.K28Z034.datum927.translatedRoot
  exponent := Elkies28.K28Z034.datum925.exponent
  root0 := Elkies28.K28Z034.datum925.root
  root1 := Elkies28.K28Z034.datum926.root
  root2 := Elkies28.K28Z034.datum927.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147409)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82342, by decide⟩ ⟨82343, by decide⟩ ⟨82344, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147409) = [(82342, 2), (82343, 2), (82344, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum925 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum926 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum927 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum925 (mem411 Elkies28.K28Z034.datum925 hm0) ⟨82342, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum926 (mem411 Elkies28.K28Z034.datum926 hm1) ⟨82343, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum927 (mem411 Elkies28.K28Z034.datum927 hm2) ⟨82344, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147409

namespace Row147410
local instance : Fact (Nat.Prime 1054091) := ⟨Elkies28.K28Z034.datum928.prime⟩
noncomputable def split : SplitData 1054091 where
  t0 := Elkies28.K28Z034.datum928.translatedRoot
  t1 := Elkies28.K28Z034.datum929.translatedRoot
  t2 := Elkies28.K28Z034.datum930.translatedRoot
  exponent := Elkies28.K28Z034.datum928.exponent
  root0 := Elkies28.K28Z034.datum928.root
  root1 := Elkies28.K28Z034.datum929.root
  root2 := Elkies28.K28Z034.datum930.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147410)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82345, by decide⟩ ⟨82346, by decide⟩ ⟨82347, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147410) = [(82345, 2), (82346, 2), (82347, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum928 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum929 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum930 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum928 (mem411 Elkies28.K28Z034.datum928 hm0) ⟨82345, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum929 (mem411 Elkies28.K28Z034.datum929 hm1) ⟨82346, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum930 (mem411 Elkies28.K28Z034.datum930 hm2) ⟨82347, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147410

namespace Row147411
local instance : Fact (Nat.Prime 1054169) := ⟨Elkies28.K28Z034.datum931.prime⟩
noncomputable def split : SplitData 1054169 where
  t0 := Elkies28.K28Z034.datum931.translatedRoot
  t1 := Elkies28.K28Z034.datum932.translatedRoot
  t2 := Elkies28.K28Z034.datum933.translatedRoot
  exponent := Elkies28.K28Z034.datum931.exponent
  root0 := Elkies28.K28Z034.datum931.root
  root1 := Elkies28.K28Z034.datum932.root
  root2 := Elkies28.K28Z034.datum933.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147411)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82348, by decide⟩ ⟨82349, by decide⟩ ⟨82350, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147411) = [(82348, 2), (82349, 2), (82350, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum931 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum932 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum933 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum931 (mem411 Elkies28.K28Z034.datum931 hm0) ⟨82348, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum932 (mem411 Elkies28.K28Z034.datum932 hm1) ⟨82349, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum933 (mem411 Elkies28.K28Z034.datum933 hm2) ⟨82350, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147411

namespace Row147412
local instance : Fact (Nat.Prime 1054199) := ⟨Elkies28.K28Z034.datum935.prime⟩
noncomputable def split : SplitData 1054199 where
  t0 := Elkies28.K28Z034.datum935.translatedRoot
  t1 := Elkies28.K28Z034.datum936.translatedRoot
  t2 := Elkies28.K28Z034.datum937.translatedRoot
  exponent := Elkies28.K28Z034.datum935.exponent
  root0 := Elkies28.K28Z034.datum935.root
  root1 := Elkies28.K28Z034.datum936.root
  root2 := Elkies28.K28Z034.datum937.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147412)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82352, by decide⟩ ⟨82353, by decide⟩ ⟨82354, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147412) = [(82352, 2), (82353, 2), (82354, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum935 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum936 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum937 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum935 (mem411 Elkies28.K28Z034.datum935 hm0) ⟨82352, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum936 (mem411 Elkies28.K28Z034.datum936 hm1) ⟨82353, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum937 (mem411 Elkies28.K28Z034.datum937 hm2) ⟨82354, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147412

namespace Row147413
local instance : Fact (Nat.Prime 1054219) := ⟨Elkies28.K28Z034.datum940.prime⟩
noncomputable def split : SplitData 1054219 where
  t0 := Elkies28.K28Z034.datum940.translatedRoot
  t1 := Elkies28.K28Z034.datum941.translatedRoot
  t2 := Elkies28.K28Z034.datum942.translatedRoot
  exponent := Elkies28.K28Z034.datum940.exponent
  root0 := Elkies28.K28Z034.datum940.root
  root1 := Elkies28.K28Z034.datum941.root
  root2 := Elkies28.K28Z034.datum942.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147413)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82357, by decide⟩ ⟨82358, by decide⟩ ⟨82359, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147413) = [(82357, 2), (82358, 2), (82359, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum940 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum941 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum942 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum940 (mem411 Elkies28.K28Z034.datum940 hm0) ⟨82357, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum941 (mem411 Elkies28.K28Z034.datum941 hm1) ⟨82358, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum942 (mem411 Elkies28.K28Z034.datum942 hm2) ⟨82359, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147413

namespace Row147414
local instance : Fact (Nat.Prime 1054243) := ⟨Elkies28.K28Z034.datum943.prime⟩
noncomputable def split : SplitData 1054243 where
  t0 := Elkies28.K28Z034.datum943.translatedRoot
  t1 := Elkies28.K28Z034.datum944.translatedRoot
  t2 := Elkies28.K28Z034.datum945.translatedRoot
  exponent := Elkies28.K28Z034.datum943.exponent
  root0 := Elkies28.K28Z034.datum943.root
  root1 := Elkies28.K28Z034.datum944.root
  root2 := Elkies28.K28Z034.datum945.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147414)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82360, by decide⟩ ⟨82361, by decide⟩ ⟨82362, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147414) = [(82360, 2), (82361, 2), (82362, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum943 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum944 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum945 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum943 (mem411 Elkies28.K28Z034.datum943 hm0) ⟨82360, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum944 (mem411 Elkies28.K28Z034.datum944 hm1) ⟨82361, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum945 (mem411 Elkies28.K28Z034.datum945 hm2) ⟨82362, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147414

namespace Row147415
local instance : Fact (Nat.Prime 1054303) := ⟨Elkies28.K28Z034.datum948.prime⟩
noncomputable def split : SplitData 1054303 where
  t0 := Elkies28.K28Z034.datum948.translatedRoot
  t1 := Elkies28.K28Z034.datum949.translatedRoot
  t2 := Elkies28.K28Z034.datum950.translatedRoot
  exponent := Elkies28.K28Z034.datum948.exponent
  root0 := Elkies28.K28Z034.datum948.root
  root1 := Elkies28.K28Z034.datum949.root
  root2 := Elkies28.K28Z034.datum950.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147415)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82365, by decide⟩ ⟨82366, by decide⟩ ⟨82367, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147415) = [(82365, 2), (82366, 2), (82367, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum948 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum949 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum950 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum948 (mem411 Elkies28.K28Z034.datum948 hm0) ⟨82365, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum949 (mem411 Elkies28.K28Z034.datum949 hm1) ⟨82366, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum950 (mem411 Elkies28.K28Z034.datum950 hm2) ⟨82367, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147415

namespace Row147416
local instance : Fact (Nat.Prime 1054321) := ⟨Elkies28.K28Z034.datum952.prime⟩
noncomputable def split : SplitData 1054321 where
  t0 := Elkies28.K28Z034.datum952.translatedRoot
  t1 := Elkies28.K28Z034.datum953.translatedRoot
  t2 := Elkies28.K28Z034.datum954.translatedRoot
  exponent := Elkies28.K28Z034.datum952.exponent
  root0 := Elkies28.K28Z034.datum952.root
  root1 := Elkies28.K28Z034.datum953.root
  root2 := Elkies28.K28Z034.datum954.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147416)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82369, by decide⟩ ⟨82370, by decide⟩ ⟨82371, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147416) = [(82369, 2), (82370, 2), (82371, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum952 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum953 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum954 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum952 (mem411 Elkies28.K28Z034.datum952 hm0) ⟨82369, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum953 (mem411 Elkies28.K28Z034.datum953 hm1) ⟨82370, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum954 (mem411 Elkies28.K28Z034.datum954 hm2) ⟨82371, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147416

namespace Row147417
local instance : Fact (Nat.Prime 1054337) := ⟨Elkies28.K28Z034.datum955.prime⟩
noncomputable def split : SplitData 1054337 where
  t0 := Elkies28.K28Z034.datum955.translatedRoot
  t1 := Elkies28.K28Z034.datum956.translatedRoot
  t2 := Elkies28.K28Z034.datum957.translatedRoot
  exponent := Elkies28.K28Z034.datum955.exponent
  root0 := Elkies28.K28Z034.datum955.root
  root1 := Elkies28.K28Z034.datum956.root
  root2 := Elkies28.K28Z034.datum957.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147417)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82372, by decide⟩ ⟨82373, by decide⟩ ⟨82374, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147417) = [(82372, 2), (82373, 2), (82374, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum955 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum956 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum957 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum955 (mem411 Elkies28.K28Z034.datum955 hm0) ⟨82372, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum956 (mem411 Elkies28.K28Z034.datum956 hm1) ⟨82373, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum957 (mem411 Elkies28.K28Z034.datum957 hm2) ⟨82374, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147417

namespace Row147418
local instance : Fact (Nat.Prime 1054423) := ⟨Elkies28.K28Z034.datum961.prime⟩
noncomputable def split : SplitData 1054423 where
  t0 := Elkies28.K28Z034.datum961.translatedRoot
  t1 := Elkies28.K28Z034.datum962.translatedRoot
  t2 := Elkies28.K28Z034.datum963.translatedRoot
  exponent := Elkies28.K28Z034.datum961.exponent
  root0 := Elkies28.K28Z034.datum961.root
  root1 := Elkies28.K28Z034.datum962.root
  root2 := Elkies28.K28Z034.datum963.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147418)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82378, by decide⟩ ⟨82379, by decide⟩ ⟨82380, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147418) = [(82378, 2), (82379, 2), (82380, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum961 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum962 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum963 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum961 (mem411 Elkies28.K28Z034.datum961 hm0) ⟨82378, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum962 (mem411 Elkies28.K28Z034.datum962 hm1) ⟨82379, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum963 (mem411 Elkies28.K28Z034.datum963 hm2) ⟨82380, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147418

namespace Row147419
local instance : Fact (Nat.Prime 1054577) := ⟨Elkies28.K28Z034.datum970.prime⟩
noncomputable def split : SplitData 1054577 where
  t0 := Elkies28.K28Z034.datum970.translatedRoot
  t1 := Elkies28.K28Z034.datum971.translatedRoot
  t2 := Elkies28.K28Z034.datum972.translatedRoot
  exponent := Elkies28.K28Z034.datum970.exponent
  root0 := Elkies28.K28Z034.datum970.root
  root1 := Elkies28.K28Z034.datum971.root
  root2 := Elkies28.K28Z034.datum972.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147419)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82387, by decide⟩ ⟨82388, by decide⟩ ⟨82389, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147419) = [(82387, 2), (82388, 2), (82389, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum970 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum971 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum972 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum970 (mem411 Elkies28.K28Z034.datum970 hm0) ⟨82387, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum971 (mem411 Elkies28.K28Z034.datum971 hm1) ⟨82388, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum972 (mem411 Elkies28.K28Z034.datum972 hm2) ⟨82389, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147419

namespace Row147420
local instance : Fact (Nat.Prime 1054621) := ⟨Elkies28.K28Z034.datum977.prime⟩
noncomputable def split : SplitData 1054621 where
  t0 := Elkies28.K28Z034.datum977.translatedRoot
  t1 := Elkies28.K28Z034.datum978.translatedRoot
  t2 := Elkies28.K28Z034.datum979.translatedRoot
  exponent := Elkies28.K28Z034.datum977.exponent
  root0 := Elkies28.K28Z034.datum977.root
  root1 := Elkies28.K28Z034.datum978.root
  root2 := Elkies28.K28Z034.datum979.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147420)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82394, by decide⟩ ⟨82395, by decide⟩ ⟨82396, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147420) = [(82394, 2), (82395, 2), (82396, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum977 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum978 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum979 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum977 (mem411 Elkies28.K28Z034.datum977 hm0) ⟨82394, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum978 (mem411 Elkies28.K28Z034.datum978 hm1) ⟨82395, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum979 (mem411 Elkies28.K28Z034.datum979 hm2) ⟨82396, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147420

namespace Row147421
local instance : Fact (Nat.Prime 1054649) := ⟨Elkies28.K28Z034.datum981.prime⟩
noncomputable def split : SplitData 1054649 where
  t0 := Elkies28.K28Z034.datum981.translatedRoot
  t1 := Elkies28.K28Z034.datum982.translatedRoot
  t2 := Elkies28.K28Z034.datum983.translatedRoot
  exponent := Elkies28.K28Z034.datum981.exponent
  root0 := Elkies28.K28Z034.datum981.root
  root1 := Elkies28.K28Z034.datum982.root
  root2 := Elkies28.K28Z034.datum983.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147421)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82398, by decide⟩ ⟨82399, by decide⟩ ⟨82400, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147421) = [(82398, 2), (82399, 2), (82400, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum981 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum982 ∈ Elkies28.K28C411.rawData := by simp [Elkies28.K28C411.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum983 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum981 (mem411 Elkies28.K28Z034.datum981 hm0) ⟨82398, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum982 (mem411 Elkies28.K28Z034.datum982 hm1) ⟨82399, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum983 (mem412 Elkies28.K28Z034.datum983 hm2) ⟨82400, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147421

namespace Row147422
local instance : Fact (Nat.Prime 1054679) := ⟨Elkies28.K28Z034.datum985.prime⟩
noncomputable def split : SplitData 1054679 where
  t0 := Elkies28.K28Z034.datum985.translatedRoot
  t1 := Elkies28.K28Z034.datum986.translatedRoot
  t2 := Elkies28.K28Z034.datum987.translatedRoot
  exponent := Elkies28.K28Z034.datum985.exponent
  root0 := Elkies28.K28Z034.datum985.root
  root1 := Elkies28.K28Z034.datum986.root
  root2 := Elkies28.K28Z034.datum987.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147422)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82402, by decide⟩ ⟨82403, by decide⟩ ⟨82404, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147422) = [(82402, 2), (82403, 2), (82404, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum985 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum986 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum987 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum985 (mem412 Elkies28.K28Z034.datum985 hm0) ⟨82402, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum986 (mem412 Elkies28.K28Z034.datum986 hm1) ⟨82403, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum987 (mem412 Elkies28.K28Z034.datum987 hm2) ⟨82404, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147422

namespace Row147423
local instance : Fact (Nat.Prime 1054721) := ⟨Elkies28.K28Z034.datum988.prime⟩
noncomputable def split : SplitData 1054721 where
  t0 := Elkies28.K28Z034.datum988.translatedRoot
  t1 := Elkies28.K28Z034.datum989.translatedRoot
  t2 := Elkies28.K28Z034.datum990.translatedRoot
  exponent := Elkies28.K28Z034.datum988.exponent
  root0 := Elkies28.K28Z034.datum988.root
  root1 := Elkies28.K28Z034.datum989.root
  root2 := Elkies28.K28Z034.datum990.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147423)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82405, by decide⟩ ⟨82406, by decide⟩ ⟨82407, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147423) = [(82405, 2), (82406, 2), (82407, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum988 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum989 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum990 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum988 (mem412 Elkies28.K28Z034.datum988 hm0) ⟨82405, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum989 (mem412 Elkies28.K28Z034.datum989 hm1) ⟨82406, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum990 (mem412 Elkies28.K28Z034.datum990 hm2) ⟨82407, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147423

namespace Row147424
local instance : Fact (Nat.Prime 1054733) := ⟨Elkies28.K28Z034.datum992.prime⟩
noncomputable def split : SplitData 1054733 where
  t0 := Elkies28.K28Z034.datum992.translatedRoot
  t1 := Elkies28.K28Z034.datum993.translatedRoot
  t2 := Elkies28.K28Z034.datum994.translatedRoot
  exponent := Elkies28.K28Z034.datum992.exponent
  root0 := Elkies28.K28Z034.datum992.root
  root1 := Elkies28.K28Z034.datum993.root
  root2 := Elkies28.K28Z034.datum994.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147424)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82409, by decide⟩ ⟨82410, by decide⟩ ⟨82411, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147424) = [(82409, 2), (82410, 2), (82411, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum992 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum993 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum994 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z034.datum992 (mem412 Elkies28.K28Z034.datum992 hm0) ⟨82409, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum993 (mem412 Elkies28.K28Z034.datum993 hm1) ⟨82410, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z034.datum994 (mem412 Elkies28.K28Z034.datum994 hm2) ⟨82411, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147424

namespace Row147425
local instance : Fact (Nat.Prime 1054957) := ⟨Elkies28.K28Z035.datum003.prime⟩
noncomputable def split : SplitData 1054957 where
  t0 := Elkies28.K28Z035.datum003.translatedRoot
  t1 := Elkies28.K28Z035.datum004.translatedRoot
  t2 := Elkies28.K28Z035.datum005.translatedRoot
  exponent := Elkies28.K28Z035.datum003.exponent
  root0 := Elkies28.K28Z035.datum003.root
  root1 := Elkies28.K28Z035.datum004.root
  root2 := Elkies28.K28Z035.datum005.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147425)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82420, by decide⟩ ⟨82421, by decide⟩ ⟨82422, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147425) = [(82420, 2), (82421, 2), (82422, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum003 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum004 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum005 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum003 (mem412 Elkies28.K28Z035.datum003 hm0) ⟨82420, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum004 (mem412 Elkies28.K28Z035.datum004 hm1) ⟨82421, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum005 (mem412 Elkies28.K28Z035.datum005 hm2) ⟨82422, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147425

namespace Row147426
local instance : Fact (Nat.Prime 1055017) := ⟨Elkies28.K28Z035.datum007.prime⟩
noncomputable def split : SplitData 1055017 where
  t0 := Elkies28.K28Z035.datum007.translatedRoot
  t1 := Elkies28.K28Z035.datum008.translatedRoot
  t2 := Elkies28.K28Z035.datum009.translatedRoot
  exponent := Elkies28.K28Z035.datum007.exponent
  root0 := Elkies28.K28Z035.datum007.root
  root1 := Elkies28.K28Z035.datum008.root
  root2 := Elkies28.K28Z035.datum009.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147426)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82424, by decide⟩ ⟨82425, by decide⟩ ⟨82426, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147426) = [(82424, 2), (82425, 2), (82426, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum007 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum008 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum009 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum007 (mem412 Elkies28.K28Z035.datum007 hm0) ⟨82424, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum008 (mem412 Elkies28.K28Z035.datum008 hm1) ⟨82425, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum009 (mem412 Elkies28.K28Z035.datum009 hm2) ⟨82426, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147426

namespace Row147427
local instance : Fact (Nat.Prime 1055039) := ⟨Elkies28.K28Z035.datum010.prime⟩
noncomputable def split : SplitData 1055039 where
  t0 := Elkies28.K28Z035.datum010.translatedRoot
  t1 := Elkies28.K28Z035.datum011.translatedRoot
  t2 := Elkies28.K28Z035.datum012.translatedRoot
  exponent := Elkies28.K28Z035.datum010.exponent
  root0 := Elkies28.K28Z035.datum010.root
  root1 := Elkies28.K28Z035.datum011.root
  root2 := Elkies28.K28Z035.datum012.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147427)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82427, by decide⟩ ⟨82428, by decide⟩ ⟨82429, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147427) = [(82427, 2), (82428, 2), (82429, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum010 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum011 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum012 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum010 (mem412 Elkies28.K28Z035.datum010 hm0) ⟨82427, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum011 (mem412 Elkies28.K28Z035.datum011 hm1) ⟨82428, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum012 (mem412 Elkies28.K28Z035.datum012 hm2) ⟨82429, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147427

namespace Row147428
local instance : Fact (Nat.Prime 1055141) := ⟨Elkies28.K28Z035.datum017.prime⟩
noncomputable def split : SplitData 1055141 where
  t0 := Elkies28.K28Z035.datum017.translatedRoot
  t1 := Elkies28.K28Z035.datum018.translatedRoot
  t2 := Elkies28.K28Z035.datum019.translatedRoot
  exponent := Elkies28.K28Z035.datum017.exponent
  root0 := Elkies28.K28Z035.datum017.root
  root1 := Elkies28.K28Z035.datum018.root
  root2 := Elkies28.K28Z035.datum019.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147428)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82434, by decide⟩ ⟨82435, by decide⟩ ⟨82436, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147428) = [(82434, 2), (82435, 2), (82436, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum017 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum018 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum019 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum017 (mem412 Elkies28.K28Z035.datum017 hm0) ⟨82434, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum018 (mem412 Elkies28.K28Z035.datum018 hm1) ⟨82435, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum019 (mem412 Elkies28.K28Z035.datum019 hm2) ⟨82436, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147428

namespace Row147429
local instance : Fact (Nat.Prime 1055267) := ⟨Elkies28.K28Z035.datum026.prime⟩
noncomputable def split : SplitData 1055267 where
  t0 := Elkies28.K28Z035.datum026.translatedRoot
  t1 := Elkies28.K28Z035.datum027.translatedRoot
  t2 := Elkies28.K28Z035.datum028.translatedRoot
  exponent := Elkies28.K28Z035.datum026.exponent
  root0 := Elkies28.K28Z035.datum026.root
  root1 := Elkies28.K28Z035.datum027.root
  root2 := Elkies28.K28Z035.datum028.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147429)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82443, by decide⟩ ⟨82444, by decide⟩ ⟨82445, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147429) = [(82443, 2), (82444, 2), (82445, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum026 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum027 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum028 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum026 (mem412 Elkies28.K28Z035.datum026 hm0) ⟨82443, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum027 (mem412 Elkies28.K28Z035.datum027 hm1) ⟨82444, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum028 (mem412 Elkies28.K28Z035.datum028 hm2) ⟨82445, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147429

namespace Row147430
local instance : Fact (Nat.Prime 1055269) := ⟨Elkies28.K28Z035.datum029.prime⟩
noncomputable def split : SplitData 1055269 where
  t0 := Elkies28.K28Z035.datum029.translatedRoot
  t1 := Elkies28.K28Z035.datum030.translatedRoot
  t2 := Elkies28.K28Z035.datum031.translatedRoot
  exponent := Elkies28.K28Z035.datum029.exponent
  root0 := Elkies28.K28Z035.datum029.root
  root1 := Elkies28.K28Z035.datum030.root
  root2 := Elkies28.K28Z035.datum031.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147430)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82446, by decide⟩ ⟨82447, by decide⟩ ⟨82448, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147430) = [(82446, 2), (82447, 2), (82448, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum029 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum030 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum031 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum029 (mem412 Elkies28.K28Z035.datum029 hm0) ⟨82446, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum030 (mem412 Elkies28.K28Z035.datum030 hm1) ⟨82447, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum031 (mem412 Elkies28.K28Z035.datum031 hm2) ⟨82448, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147430

namespace Row147431
local instance : Fact (Nat.Prime 1055321) := ⟨Elkies28.K28Z035.datum032.prime⟩
noncomputable def split : SplitData 1055321 where
  t0 := Elkies28.K28Z035.datum032.translatedRoot
  t1 := Elkies28.K28Z035.datum033.translatedRoot
  t2 := Elkies28.K28Z035.datum034.translatedRoot
  exponent := Elkies28.K28Z035.datum032.exponent
  root0 := Elkies28.K28Z035.datum032.root
  root1 := Elkies28.K28Z035.datum033.root
  root2 := Elkies28.K28Z035.datum034.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147431)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82449, by decide⟩ ⟨82450, by decide⟩ ⟨82451, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147431) = [(82449, 2), (82450, 2), (82451, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum032 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum033 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum034 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum032 (mem412 Elkies28.K28Z035.datum032 hm0) ⟨82449, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum033 (mem412 Elkies28.K28Z035.datum033 hm1) ⟨82450, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum034 (mem412 Elkies28.K28Z035.datum034 hm2) ⟨82451, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147431

namespace Row147432
local instance : Fact (Nat.Prime 1055399) := ⟨Elkies28.K28Z035.datum037.prime⟩
noncomputable def split : SplitData 1055399 where
  t0 := Elkies28.K28Z035.datum037.translatedRoot
  t1 := Elkies28.K28Z035.datum038.translatedRoot
  t2 := Elkies28.K28Z035.datum039.translatedRoot
  exponent := Elkies28.K28Z035.datum037.exponent
  root0 := Elkies28.K28Z035.datum037.root
  root1 := Elkies28.K28Z035.datum038.root
  root2 := Elkies28.K28Z035.datum039.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147432)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82454, by decide⟩ ⟨82455, by decide⟩ ⟨82456, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147432) = [(82454, 2), (82455, 2), (82456, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum037 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum038 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum039 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum037 (mem412 Elkies28.K28Z035.datum037 hm0) ⟨82454, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum038 (mem412 Elkies28.K28Z035.datum038 hm1) ⟨82455, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum039 (mem412 Elkies28.K28Z035.datum039 hm2) ⟨82456, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147432

namespace Row147433
local instance : Fact (Nat.Prime 1055531) := ⟨Elkies28.K28Z035.datum043.prime⟩
noncomputable def split : SplitData 1055531 where
  t0 := Elkies28.K28Z035.datum043.translatedRoot
  t1 := Elkies28.K28Z035.datum044.translatedRoot
  t2 := Elkies28.K28Z035.datum045.translatedRoot
  exponent := Elkies28.K28Z035.datum043.exponent
  root0 := Elkies28.K28Z035.datum043.root
  root1 := Elkies28.K28Z035.datum044.root
  root2 := Elkies28.K28Z035.datum045.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147433)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82460, by decide⟩ ⟨82461, by decide⟩ ⟨82462, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147433) = [(82460, 2), (82461, 2), (82462, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum043 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum044 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum045 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum043 (mem412 Elkies28.K28Z035.datum043 hm0) ⟨82460, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum044 (mem412 Elkies28.K28Z035.datum044 hm1) ⟨82461, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum045 (mem412 Elkies28.K28Z035.datum045 hm2) ⟨82462, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147433

namespace Row147434
local instance : Fact (Nat.Prime 1055603) := ⟨Elkies28.K28Z035.datum049.prime⟩
noncomputable def split : SplitData 1055603 where
  t0 := Elkies28.K28Z035.datum049.translatedRoot
  t1 := Elkies28.K28Z035.datum050.translatedRoot
  t2 := Elkies28.K28Z035.datum051.translatedRoot
  exponent := Elkies28.K28Z035.datum049.exponent
  root0 := Elkies28.K28Z035.datum049.root
  root1 := Elkies28.K28Z035.datum050.root
  root2 := Elkies28.K28Z035.datum051.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147434)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82466, by decide⟩ ⟨82467, by decide⟩ ⟨82468, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147434) = [(82466, 2), (82467, 2), (82468, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum049 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum050 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum051 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum049 (mem412 Elkies28.K28Z035.datum049 hm0) ⟨82466, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum050 (mem412 Elkies28.K28Z035.datum050 hm1) ⟨82467, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum051 (mem412 Elkies28.K28Z035.datum051 hm2) ⟨82468, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147434

namespace Row147435
local instance : Fact (Nat.Prime 1055741) := ⟨Elkies28.K28Z035.datum056.prime⟩
noncomputable def split : SplitData 1055741 where
  t0 := Elkies28.K28Z035.datum056.translatedRoot
  t1 := Elkies28.K28Z035.datum057.translatedRoot
  t2 := Elkies28.K28Z035.datum058.translatedRoot
  exponent := Elkies28.K28Z035.datum056.exponent
  root0 := Elkies28.K28Z035.datum056.root
  root1 := Elkies28.K28Z035.datum057.root
  root2 := Elkies28.K28Z035.datum058.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147435)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82473, by decide⟩ ⟨82474, by decide⟩ ⟨82475, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147435) = [(82473, 2), (82474, 2), (82475, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum056 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum057 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum058 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum056 (mem412 Elkies28.K28Z035.datum056 hm0) ⟨82473, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum057 (mem412 Elkies28.K28Z035.datum057 hm1) ⟨82474, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum058 (mem412 Elkies28.K28Z035.datum058 hm2) ⟨82475, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147435

namespace Row147436
local instance : Fact (Nat.Prime 1055801) := ⟨Elkies28.K28Z035.datum060.prime⟩
noncomputable def split : SplitData 1055801 where
  t0 := Elkies28.K28Z035.datum060.translatedRoot
  t1 := Elkies28.K28Z035.datum061.translatedRoot
  t2 := Elkies28.K28Z035.datum062.translatedRoot
  exponent := Elkies28.K28Z035.datum060.exponent
  root0 := Elkies28.K28Z035.datum060.root
  root1 := Elkies28.K28Z035.datum061.root
  root2 := Elkies28.K28Z035.datum062.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147436)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82477, by decide⟩ ⟨82478, by decide⟩ ⟨82479, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147436) = [(82477, 2), (82478, 2), (82479, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum060 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum061 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum062 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum060 (mem412 Elkies28.K28Z035.datum060 hm0) ⟨82477, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum061 (mem412 Elkies28.K28Z035.datum061 hm1) ⟨82478, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum062 (mem412 Elkies28.K28Z035.datum062 hm2) ⟨82479, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147436

namespace Row147437
local instance : Fact (Nat.Prime 1055809) := ⟨Elkies28.K28Z035.datum063.prime⟩
noncomputable def split : SplitData 1055809 where
  t0 := Elkies28.K28Z035.datum063.translatedRoot
  t1 := Elkies28.K28Z035.datum064.translatedRoot
  t2 := Elkies28.K28Z035.datum065.translatedRoot
  exponent := Elkies28.K28Z035.datum063.exponent
  root0 := Elkies28.K28Z035.datum063.root
  root1 := Elkies28.K28Z035.datum064.root
  root2 := Elkies28.K28Z035.datum065.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147437)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82480, by decide⟩ ⟨82481, by decide⟩ ⟨82482, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147437) = [(82480, 2), (82481, 2), (82482, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum063 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum064 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum065 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum063 (mem412 Elkies28.K28Z035.datum063 hm0) ⟨82480, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum064 (mem412 Elkies28.K28Z035.datum064 hm1) ⟨82481, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum065 (mem412 Elkies28.K28Z035.datum065 hm2) ⟨82482, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147437

namespace Row147438
local instance : Fact (Nat.Prime 1055839) := ⟨Elkies28.K28Z035.datum067.prime⟩
noncomputable def split : SplitData 1055839 where
  t0 := Elkies28.K28Z035.datum067.translatedRoot
  t1 := Elkies28.K28Z035.datum068.translatedRoot
  t2 := Elkies28.K28Z035.datum069.translatedRoot
  exponent := Elkies28.K28Z035.datum067.exponent
  root0 := Elkies28.K28Z035.datum067.root
  root1 := Elkies28.K28Z035.datum068.root
  root2 := Elkies28.K28Z035.datum069.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147438)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82484, by decide⟩ ⟨82485, by decide⟩ ⟨82486, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147438) = [(82484, 2), (82485, 2), (82486, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum067 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum068 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum069 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum067 (mem412 Elkies28.K28Z035.datum067 hm0) ⟨82484, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum068 (mem412 Elkies28.K28Z035.datum068 hm1) ⟨82485, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum069 (mem412 Elkies28.K28Z035.datum069 hm2) ⟨82486, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147438

namespace Row147439
local instance : Fact (Nat.Prime 1055851) := ⟨Elkies28.K28Z035.datum070.prime⟩
noncomputable def split : SplitData 1055851 where
  t0 := Elkies28.K28Z035.datum070.translatedRoot
  t1 := Elkies28.K28Z035.datum071.translatedRoot
  t2 := Elkies28.K28Z035.datum072.translatedRoot
  exponent := Elkies28.K28Z035.datum070.exponent
  root0 := Elkies28.K28Z035.datum070.root
  root1 := Elkies28.K28Z035.datum071.root
  root2 := Elkies28.K28Z035.datum072.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147439)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82487, by decide⟩ ⟨82488, by decide⟩ ⟨82489, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147439) = [(82487, 2), (82488, 2), (82489, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum070 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum071 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum072 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum070 (mem412 Elkies28.K28Z035.datum070 hm0) ⟨82487, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum071 (mem412 Elkies28.K28Z035.datum071 hm1) ⟨82488, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum072 (mem412 Elkies28.K28Z035.datum072 hm2) ⟨82489, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147439

namespace Row147440
local instance : Fact (Nat.Prime 1055897) := ⟨Elkies28.K28Z035.datum077.prime⟩
noncomputable def split : SplitData 1055897 where
  t0 := Elkies28.K28Z035.datum077.translatedRoot
  t1 := Elkies28.K28Z035.datum078.translatedRoot
  t2 := Elkies28.K28Z035.datum079.translatedRoot
  exponent := Elkies28.K28Z035.datum077.exponent
  root0 := Elkies28.K28Z035.datum077.root
  root1 := Elkies28.K28Z035.datum078.root
  root2 := Elkies28.K28Z035.datum079.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147440)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82494, by decide⟩ ⟨82495, by decide⟩ ⟨82496, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147440) = [(82494, 2), (82495, 2), (82496, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum077 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum078 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum079 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum077 (mem412 Elkies28.K28Z035.datum077 hm0) ⟨82494, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum078 (mem412 Elkies28.K28Z035.datum078 hm1) ⟨82495, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum079 (mem412 Elkies28.K28Z035.datum079 hm2) ⟨82496, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147440

namespace Row147441
local instance : Fact (Nat.Prime 1055917) := ⟨Elkies28.K28Z035.datum080.prime⟩
noncomputable def split : SplitData 1055917 where
  t0 := Elkies28.K28Z035.datum080.translatedRoot
  t1 := Elkies28.K28Z035.datum081.translatedRoot
  t2 := Elkies28.K28Z035.datum082.translatedRoot
  exponent := Elkies28.K28Z035.datum080.exponent
  root0 := Elkies28.K28Z035.datum080.root
  root1 := Elkies28.K28Z035.datum081.root
  root2 := Elkies28.K28Z035.datum082.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147441)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82497, by decide⟩ ⟨82498, by decide⟩ ⟨82499, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147441) = [(82497, 2), (82498, 2), (82499, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum080 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum081 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum082 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum080 (mem412 Elkies28.K28Z035.datum080 hm0) ⟨82497, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum081 (mem412 Elkies28.K28Z035.datum081 hm1) ⟨82498, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum082 (mem412 Elkies28.K28Z035.datum082 hm2) ⟨82499, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147441

namespace Row147442
local instance : Fact (Nat.Prime 1055959) := ⟨Elkies28.K28Z035.datum086.prime⟩
noncomputable def split : SplitData 1055959 where
  t0 := Elkies28.K28Z035.datum086.translatedRoot
  t1 := Elkies28.K28Z035.datum087.translatedRoot
  t2 := Elkies28.K28Z035.datum088.translatedRoot
  exponent := Elkies28.K28Z035.datum086.exponent
  root0 := Elkies28.K28Z035.datum086.root
  root1 := Elkies28.K28Z035.datum087.root
  root2 := Elkies28.K28Z035.datum088.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147442)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82503, by decide⟩ ⟨82504, by decide⟩ ⟨82505, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147442) = [(82503, 2), (82504, 2), (82505, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum086 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum087 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum088 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum086 (mem412 Elkies28.K28Z035.datum086 hm0) ⟨82503, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum087 (mem412 Elkies28.K28Z035.datum087 hm1) ⟨82504, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum088 (mem412 Elkies28.K28Z035.datum088 hm2) ⟨82505, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147442

namespace Row147443
local instance : Fact (Nat.Prime 1056071) := ⟨Elkies28.K28Z035.datum095.prime⟩
noncomputable def split : SplitData 1056071 where
  t0 := Elkies28.K28Z035.datum095.translatedRoot
  t1 := Elkies28.K28Z035.datum096.translatedRoot
  t2 := Elkies28.K28Z035.datum097.translatedRoot
  exponent := Elkies28.K28Z035.datum095.exponent
  root0 := Elkies28.K28Z035.datum095.root
  root1 := Elkies28.K28Z035.datum096.root
  root2 := Elkies28.K28Z035.datum097.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147443)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82512, by decide⟩ ⟨82513, by decide⟩ ⟨82514, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147443) = [(82512, 2), (82513, 2), (82514, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum095 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum096 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum097 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum095 (mem412 Elkies28.K28Z035.datum095 hm0) ⟨82512, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum096 (mem412 Elkies28.K28Z035.datum096 hm1) ⟨82513, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum097 (mem412 Elkies28.K28Z035.datum097 hm2) ⟨82514, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147443

namespace Row147444
local instance : Fact (Nat.Prime 1056161) := ⟨Elkies28.K28Z035.datum101.prime⟩
noncomputable def split : SplitData 1056161 where
  t0 := Elkies28.K28Z035.datum101.translatedRoot
  t1 := Elkies28.K28Z035.datum102.translatedRoot
  t2 := Elkies28.K28Z035.datum103.translatedRoot
  exponent := Elkies28.K28Z035.datum101.exponent
  root0 := Elkies28.K28Z035.datum101.root
  root1 := Elkies28.K28Z035.datum102.root
  root2 := Elkies28.K28Z035.datum103.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147444)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82518, by decide⟩ ⟨82519, by decide⟩ ⟨82520, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147444) = [(82518, 2), (82519, 2), (82520, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum101 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum102 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum103 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum101 (mem412 Elkies28.K28Z035.datum101 hm0) ⟨82518, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum102 (mem412 Elkies28.K28Z035.datum102 hm1) ⟨82519, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum103 (mem412 Elkies28.K28Z035.datum103 hm2) ⟨82520, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147444

namespace Row147445
local instance : Fact (Nat.Prime 1056179) := ⟨Elkies28.K28Z035.datum105.prime⟩
noncomputable def split : SplitData 1056179 where
  t0 := Elkies28.K28Z035.datum105.translatedRoot
  t1 := Elkies28.K28Z035.datum106.translatedRoot
  t2 := Elkies28.K28Z035.datum107.translatedRoot
  exponent := Elkies28.K28Z035.datum105.exponent
  root0 := Elkies28.K28Z035.datum105.root
  root1 := Elkies28.K28Z035.datum106.root
  root2 := Elkies28.K28Z035.datum107.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147445)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82522, by decide⟩ ⟨82523, by decide⟩ ⟨82524, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147445) = [(82522, 2), (82523, 2), (82524, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum105 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum106 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum107 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum105 (mem412 Elkies28.K28Z035.datum105 hm0) ⟨82522, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum106 (mem412 Elkies28.K28Z035.datum106 hm1) ⟨82523, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum107 (mem412 Elkies28.K28Z035.datum107 hm2) ⟨82524, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147445

namespace Row147446
local instance : Fact (Nat.Prime 1056241) := ⟨Elkies28.K28Z035.datum109.prime⟩
noncomputable def split : SplitData 1056241 where
  t0 := Elkies28.K28Z035.datum109.translatedRoot
  t1 := Elkies28.K28Z035.datum110.translatedRoot
  t2 := Elkies28.K28Z035.datum111.translatedRoot
  exponent := Elkies28.K28Z035.datum109.exponent
  root0 := Elkies28.K28Z035.datum109.root
  root1 := Elkies28.K28Z035.datum110.root
  root2 := Elkies28.K28Z035.datum111.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147446)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82526, by decide⟩ ⟨82527, by decide⟩ ⟨82528, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147446) = [(82526, 2), (82527, 2), (82528, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum109 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum110 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum111 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum109 (mem412 Elkies28.K28Z035.datum109 hm0) ⟨82526, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum110 (mem412 Elkies28.K28Z035.datum110 hm1) ⟨82527, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum111 (mem412 Elkies28.K28Z035.datum111 hm2) ⟨82528, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147446

namespace Row147447
local instance : Fact (Nat.Prime 1056269) := ⟨Elkies28.K28Z035.datum113.prime⟩
noncomputable def split : SplitData 1056269 where
  t0 := Elkies28.K28Z035.datum113.translatedRoot
  t1 := Elkies28.K28Z035.datum114.translatedRoot
  t2 := Elkies28.K28Z035.datum115.translatedRoot
  exponent := Elkies28.K28Z035.datum113.exponent
  root0 := Elkies28.K28Z035.datum113.root
  root1 := Elkies28.K28Z035.datum114.root
  root2 := Elkies28.K28Z035.datum115.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147447)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨82530, by decide⟩ ⟨82531, by decide⟩ ⟨82532, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147447) = [(82530, 2), (82531, 2), (82532, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum113 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum114 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum115 ∈ Elkies28.K28C412.rawData := by simp [Elkies28.K28C412.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum113 (mem412 Elkies28.K28Z035.datum113 hm0) ⟨82530, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum114 (mem412 Elkies28.K28Z035.datum114 hm1) ⟨82531, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum115 (mem412 Elkies28.K28Z035.datum115 hm2) ⟨82532, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147447

def part000 : List (Fin 149155) := [rowFin 147348, rowFin 147349, rowFin 147350, rowFin 147351, rowFin 147352, rowFin 147353, rowFin 147354, rowFin 147355, rowFin 147356, rowFin 147357]

def part001 : List (Fin 149155) := [rowFin 147358, rowFin 147359, rowFin 147360, rowFin 147361, rowFin 147362, rowFin 147363, rowFin 147364, rowFin 147365, rowFin 147366, rowFin 147367]

def part002 : List (Fin 149155) := [rowFin 147368, rowFin 147369, rowFin 147370, rowFin 147371, rowFin 147372, rowFin 147373, rowFin 147374, rowFin 147375, rowFin 147376, rowFin 147377]

def part003 : List (Fin 149155) := [rowFin 147378, rowFin 147379, rowFin 147380, rowFin 147381, rowFin 147382, rowFin 147383, rowFin 147384, rowFin 147385, rowFin 147386, rowFin 147387]

def part004 : List (Fin 149155) := [rowFin 147388, rowFin 147389, rowFin 147390, rowFin 147391, rowFin 147392, rowFin 147393, rowFin 147394, rowFin 147395, rowFin 147396, rowFin 147397]

def part005 : List (Fin 149155) := [rowFin 147398, rowFin 147399, rowFin 147400, rowFin 147401, rowFin 147402, rowFin 147403, rowFin 147404, rowFin 147405, rowFin 147406, rowFin 147407]

def part006 : List (Fin 149155) := [rowFin 147408, rowFin 147409, rowFin 147410, rowFin 147411, rowFin 147412, rowFin 147413, rowFin 147414, rowFin 147415, rowFin 147416, rowFin 147417]

def part007 : List (Fin 149155) := [rowFin 147418, rowFin 147419, rowFin 147420, rowFin 147421, rowFin 147422, rowFin 147423, rowFin 147424, rowFin 147425, rowFin 147426, rowFin 147427]

def part008 : List (Fin 149155) := [rowFin 147428, rowFin 147429, rowFin 147430, rowFin 147431, rowFin 147432, rowFin 147433, rowFin 147434, rowFin 147435, rowFin 147436, rowFin 147437]

def part009 : List (Fin 149155) := [rowFin 147438, rowFin 147439, rowFin 147440, rowFin 147441, rowFin 147442, rowFin 147443, rowFin 147444, rowFin 147445, rowFin 147446, rowFin 147447]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147348.done (And.intro Row147349.done (And.intro Row147350.done (And.intro Row147351.done (And.intro Row147352.done (And.intro Row147353.done (And.intro Row147354.done (And.intro Row147355.done (And.intro Row147356.done (Row147357.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147358.done (And.intro Row147359.done (And.intro Row147360.done (And.intro Row147361.done (And.intro Row147362.done (And.intro Row147363.done (And.intro Row147364.done (And.intro Row147365.done (And.intro Row147366.done (Row147367.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147368.done (And.intro Row147369.done (And.intro Row147370.done (And.intro Row147371.done (And.intro Row147372.done (And.intro Row147373.done (And.intro Row147374.done (And.intro Row147375.done (And.intro Row147376.done (Row147377.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147378.done (And.intro Row147379.done (And.intro Row147380.done (And.intro Row147381.done (And.intro Row147382.done (And.intro Row147383.done (And.intro Row147384.done (And.intro Row147385.done (And.intro Row147386.done (Row147387.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147388.done (And.intro Row147389.done (And.intro Row147390.done (And.intro Row147391.done (And.intro Row147392.done (And.intro Row147393.done (And.intro Row147394.done (And.intro Row147395.done (And.intro Row147396.done (Row147397.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147398.done (And.intro Row147399.done (And.intro Row147400.done (And.intro Row147401.done (And.intro Row147402.done (And.intro Row147403.done (And.intro Row147404.done (And.intro Row147405.done (And.intro Row147406.done (Row147407.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147408.done (And.intro Row147409.done (And.intro Row147410.done (And.intro Row147411.done (And.intro Row147412.done (And.intro Row147413.done (And.intro Row147414.done (And.intro Row147415.done (And.intro Row147416.done (Row147417.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147418.done (And.intro Row147419.done (And.intro Row147420.done (And.intro Row147421.done (And.intro Row147422.done (And.intro Row147423.done (And.intro Row147424.done (And.intro Row147425.done (And.intro Row147426.done (Row147427.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147428.done (And.intro Row147429.done (And.intro Row147430.done (And.intro Row147431.done (And.intro Row147432.done (And.intro Row147433.done (And.intro Row147434.done (And.intro Row147435.done (And.intro Row147436.done (Row147437.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147438.done (And.intro Row147439.done (And.intro Row147440.done (And.intro Row147441.done (And.intro Row147442.done (And.intro Row147443.done (And.intro Row147444.done (And.intro Row147445.done (And.intro Row147446.done (Row147447.done)))))))))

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
end Elkies28.ScalarShards.G138
