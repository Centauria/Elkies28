import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Z028
import roots.K28Z029

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G128
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem380 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C380.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N005.rawData,
    Elkies28.K28T00N047.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))

private lemma mem381 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C381.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N005.rawData,
    Elkies28.K28T00N047.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))

private lemma mem382 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C382.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N005.rawData,
    Elkies28.K28T00N047.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr h)))))))))

private lemma mem383 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C383.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N005.rawData,
    Elkies28.K28T00N047.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inr h))))))))

namespace Row146348
local instance : Fact (Nat.Prime 967859) := ⟨Elkies28.K28Z028.datum685.prime⟩
noncomputable def split : SplitData 967859 where
  t0 := Elkies28.K28Z028.datum685.translatedRoot
  t1 := Elkies28.K28Z028.datum686.translatedRoot
  t2 := Elkies28.K28Z028.datum687.translatedRoot
  exponent := Elkies28.K28Z028.datum685.exponent
  root0 := Elkies28.K28Z028.datum685.root
  root1 := Elkies28.K28Z028.datum686.root
  root2 := Elkies28.K28Z028.datum687.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146348)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76102, by decide⟩ ⟨76103, by decide⟩ ⟨76104, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146348) = [(76102, 2), (76103, 2), (76104, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum685 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum686 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum687 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum685 (mem380 Elkies28.K28Z028.datum685 hm0) ⟨76102, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum686 (mem380 Elkies28.K28Z028.datum686 hm1) ⟨76103, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum687 (mem380 Elkies28.K28Z028.datum687 hm2) ⟨76104, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146348

namespace Row146349
local instance : Fact (Nat.Prime 967873) := ⟨Elkies28.K28Z028.datum688.prime⟩
noncomputable def split : SplitData 967873 where
  t0 := Elkies28.K28Z028.datum688.translatedRoot
  t1 := Elkies28.K28Z028.datum689.translatedRoot
  t2 := Elkies28.K28Z028.datum690.translatedRoot
  exponent := Elkies28.K28Z028.datum688.exponent
  root0 := Elkies28.K28Z028.datum688.root
  root1 := Elkies28.K28Z028.datum689.root
  root2 := Elkies28.K28Z028.datum690.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146349)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76105, by decide⟩ ⟨76106, by decide⟩ ⟨76107, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146349) = [(76105, 2), (76106, 2), (76107, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum688 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum689 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum690 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum688 (mem380 Elkies28.K28Z028.datum688 hm0) ⟨76105, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum689 (mem380 Elkies28.K28Z028.datum689 hm1) ⟨76106, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum690 (mem380 Elkies28.K28Z028.datum690 hm2) ⟨76107, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146349

namespace Row146350
local instance : Fact (Nat.Prime 967919) := ⟨Elkies28.K28Z028.datum692.prime⟩
noncomputable def split : SplitData 967919 where
  t0 := Elkies28.K28Z028.datum692.translatedRoot
  t1 := Elkies28.K28Z028.datum693.translatedRoot
  t2 := Elkies28.K28Z028.datum694.translatedRoot
  exponent := Elkies28.K28Z028.datum692.exponent
  root0 := Elkies28.K28Z028.datum692.root
  root1 := Elkies28.K28Z028.datum693.root
  root2 := Elkies28.K28Z028.datum694.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146350)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76109, by decide⟩ ⟨76110, by decide⟩ ⟨76111, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146350) = [(76109, 2), (76110, 2), (76111, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum692 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum693 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum694 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum692 (mem380 Elkies28.K28Z028.datum692 hm0) ⟨76109, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum693 (mem380 Elkies28.K28Z028.datum693 hm1) ⟨76110, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum694 (mem380 Elkies28.K28Z028.datum694 hm2) ⟨76111, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146350

namespace Row146351
local instance : Fact (Nat.Prime 967961) := ⟨Elkies28.K28Z028.datum696.prime⟩
noncomputable def split : SplitData 967961 where
  t0 := Elkies28.K28Z028.datum696.translatedRoot
  t1 := Elkies28.K28Z028.datum697.translatedRoot
  t2 := Elkies28.K28Z028.datum698.translatedRoot
  exponent := Elkies28.K28Z028.datum696.exponent
  root0 := Elkies28.K28Z028.datum696.root
  root1 := Elkies28.K28Z028.datum697.root
  root2 := Elkies28.K28Z028.datum698.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146351)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76113, by decide⟩ ⟨76114, by decide⟩ ⟨76115, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146351) = [(76113, 2), (76114, 2), (76115, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum696 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum697 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum698 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum696 (mem380 Elkies28.K28Z028.datum696 hm0) ⟨76113, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum697 (mem380 Elkies28.K28Z028.datum697 hm1) ⟨76114, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum698 (mem380 Elkies28.K28Z028.datum698 hm2) ⟨76115, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146351

namespace Row146352
local instance : Fact (Nat.Prime 967979) := ⟨Elkies28.K28Z028.datum699.prime⟩
noncomputable def split : SplitData 967979 where
  t0 := Elkies28.K28Z028.datum699.translatedRoot
  t1 := Elkies28.K28Z028.datum700.translatedRoot
  t2 := Elkies28.K28Z028.datum701.translatedRoot
  exponent := Elkies28.K28Z028.datum699.exponent
  root0 := Elkies28.K28Z028.datum699.root
  root1 := Elkies28.K28Z028.datum700.root
  root2 := Elkies28.K28Z028.datum701.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146352)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76116, by decide⟩ ⟨76117, by decide⟩ ⟨76118, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146352) = [(76116, 2), (76117, 2), (76118, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum699 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum700 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum701 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum699 (mem380 Elkies28.K28Z028.datum699 hm0) ⟨76116, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum700 (mem380 Elkies28.K28Z028.datum700 hm1) ⟨76117, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum701 (mem380 Elkies28.K28Z028.datum701 hm2) ⟨76118, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146352

namespace Row146353
local instance : Fact (Nat.Prime 968003) := ⟨Elkies28.K28Z028.datum703.prime⟩
noncomputable def split : SplitData 968003 where
  t0 := Elkies28.K28Z028.datum703.translatedRoot
  t1 := Elkies28.K28Z028.datum704.translatedRoot
  t2 := Elkies28.K28Z028.datum705.translatedRoot
  exponent := Elkies28.K28Z028.datum703.exponent
  root0 := Elkies28.K28Z028.datum703.root
  root1 := Elkies28.K28Z028.datum704.root
  root2 := Elkies28.K28Z028.datum705.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146353)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76120, by decide⟩ ⟨76121, by decide⟩ ⟨76122, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146353) = [(76120, 2), (76121, 2), (76122, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum703 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum704 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum705 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum703 (mem380 Elkies28.K28Z028.datum703 hm0) ⟨76120, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum704 (mem380 Elkies28.K28Z028.datum704 hm1) ⟨76121, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum705 (mem380 Elkies28.K28Z028.datum705 hm2) ⟨76122, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146353

namespace Row146354
local instance : Fact (Nat.Prime 968041) := ⟨Elkies28.K28Z028.datum708.prime⟩
noncomputable def split : SplitData 968041 where
  t0 := Elkies28.K28Z028.datum708.translatedRoot
  t1 := Elkies28.K28Z028.datum709.translatedRoot
  t2 := Elkies28.K28Z028.datum710.translatedRoot
  exponent := Elkies28.K28Z028.datum708.exponent
  root0 := Elkies28.K28Z028.datum708.root
  root1 := Elkies28.K28Z028.datum709.root
  root2 := Elkies28.K28Z028.datum710.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146354)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76125, by decide⟩ ⟨76126, by decide⟩ ⟨76127, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146354) = [(76125, 2), (76126, 2), (76127, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum708 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum709 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum710 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum708 (mem380 Elkies28.K28Z028.datum708 hm0) ⟨76125, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum709 (mem380 Elkies28.K28Z028.datum709 hm1) ⟨76126, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum710 (mem380 Elkies28.K28Z028.datum710 hm2) ⟨76127, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146354

namespace Row146355
local instance : Fact (Nat.Prime 968101) := ⟨Elkies28.K28Z028.datum712.prime⟩
noncomputable def split : SplitData 968101 where
  t0 := Elkies28.K28Z028.datum712.translatedRoot
  t1 := Elkies28.K28Z028.datum713.translatedRoot
  t2 := Elkies28.K28Z028.datum714.translatedRoot
  exponent := Elkies28.K28Z028.datum712.exponent
  root0 := Elkies28.K28Z028.datum712.root
  root1 := Elkies28.K28Z028.datum713.root
  root2 := Elkies28.K28Z028.datum714.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146355)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76129, by decide⟩ ⟨76130, by decide⟩ ⟨76131, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146355) = [(76129, 2), (76130, 2), (76131, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum712 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum713 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum714 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum712 (mem380 Elkies28.K28Z028.datum712 hm0) ⟨76129, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum713 (mem380 Elkies28.K28Z028.datum713 hm1) ⟨76130, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum714 (mem380 Elkies28.K28Z028.datum714 hm2) ⟨76131, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146355

namespace Row146356
local instance : Fact (Nat.Prime 968117) := ⟨Elkies28.K28Z028.datum715.prime⟩
noncomputable def split : SplitData 968117 where
  t0 := Elkies28.K28Z028.datum715.translatedRoot
  t1 := Elkies28.K28Z028.datum716.translatedRoot
  t2 := Elkies28.K28Z028.datum717.translatedRoot
  exponent := Elkies28.K28Z028.datum715.exponent
  root0 := Elkies28.K28Z028.datum715.root
  root1 := Elkies28.K28Z028.datum716.root
  root2 := Elkies28.K28Z028.datum717.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146356)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76132, by decide⟩ ⟨76133, by decide⟩ ⟨76134, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146356) = [(76132, 2), (76133, 2), (76134, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum715 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum716 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum717 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum715 (mem380 Elkies28.K28Z028.datum715 hm0) ⟨76132, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum716 (mem380 Elkies28.K28Z028.datum716 hm1) ⟨76133, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum717 (mem380 Elkies28.K28Z028.datum717 hm2) ⟨76134, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146356

namespace Row146357
local instance : Fact (Nat.Prime 968197) := ⟨Elkies28.K28Z028.datum721.prime⟩
noncomputable def split : SplitData 968197 where
  t0 := Elkies28.K28Z028.datum721.translatedRoot
  t1 := Elkies28.K28Z028.datum722.translatedRoot
  t2 := Elkies28.K28Z028.datum723.translatedRoot
  exponent := Elkies28.K28Z028.datum721.exponent
  root0 := Elkies28.K28Z028.datum721.root
  root1 := Elkies28.K28Z028.datum722.root
  root2 := Elkies28.K28Z028.datum723.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146357)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76138, by decide⟩ ⟨76139, by decide⟩ ⟨76140, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146357) = [(76138, 2), (76139, 2), (76140, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum721 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum722 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum723 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum721 (mem380 Elkies28.K28Z028.datum721 hm0) ⟨76138, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum722 (mem380 Elkies28.K28Z028.datum722 hm1) ⟨76139, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum723 (mem380 Elkies28.K28Z028.datum723 hm2) ⟨76140, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146357

namespace Row146358
local instance : Fact (Nat.Prime 968239) := ⟨Elkies28.K28Z028.datum726.prime⟩
noncomputable def split : SplitData 968239 where
  t0 := Elkies28.K28Z028.datum726.translatedRoot
  t1 := Elkies28.K28Z028.datum727.translatedRoot
  t2 := Elkies28.K28Z028.datum728.translatedRoot
  exponent := Elkies28.K28Z028.datum726.exponent
  root0 := Elkies28.K28Z028.datum726.root
  root1 := Elkies28.K28Z028.datum727.root
  root2 := Elkies28.K28Z028.datum728.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146358)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76143, by decide⟩ ⟨76144, by decide⟩ ⟨76145, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146358) = [(76143, 2), (76144, 2), (76145, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum726 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum727 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum728 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum726 (mem380 Elkies28.K28Z028.datum726 hm0) ⟨76143, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum727 (mem380 Elkies28.K28Z028.datum727 hm1) ⟨76144, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum728 (mem380 Elkies28.K28Z028.datum728 hm2) ⟨76145, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146358

namespace Row146359
local instance : Fact (Nat.Prime 968381) := ⟨Elkies28.K28Z028.datum735.prime⟩
noncomputable def split : SplitData 968381 where
  t0 := Elkies28.K28Z028.datum735.translatedRoot
  t1 := Elkies28.K28Z028.datum736.translatedRoot
  t2 := Elkies28.K28Z028.datum737.translatedRoot
  exponent := Elkies28.K28Z028.datum735.exponent
  root0 := Elkies28.K28Z028.datum735.root
  root1 := Elkies28.K28Z028.datum736.root
  root2 := Elkies28.K28Z028.datum737.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146359)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76152, by decide⟩ ⟨76153, by decide⟩ ⟨76154, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146359) = [(76152, 2), (76153, 2), (76154, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum735 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum736 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum737 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum735 (mem380 Elkies28.K28Z028.datum735 hm0) ⟨76152, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum736 (mem380 Elkies28.K28Z028.datum736 hm1) ⟨76153, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum737 (mem380 Elkies28.K28Z028.datum737 hm2) ⟨76154, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146359

namespace Row146360
local instance : Fact (Nat.Prime 968419) := ⟨Elkies28.K28Z028.datum739.prime⟩
noncomputable def split : SplitData 968419 where
  t0 := Elkies28.K28Z028.datum739.translatedRoot
  t1 := Elkies28.K28Z028.datum740.translatedRoot
  t2 := Elkies28.K28Z028.datum741.translatedRoot
  exponent := Elkies28.K28Z028.datum739.exponent
  root0 := Elkies28.K28Z028.datum739.root
  root1 := Elkies28.K28Z028.datum740.root
  root2 := Elkies28.K28Z028.datum741.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146360)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76156, by decide⟩ ⟨76157, by decide⟩ ⟨76158, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146360) = [(76156, 2), (76157, 2), (76158, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum739 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum740 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum741 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum739 (mem380 Elkies28.K28Z028.datum739 hm0) ⟨76156, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum740 (mem380 Elkies28.K28Z028.datum740 hm1) ⟨76157, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum741 (mem380 Elkies28.K28Z028.datum741 hm2) ⟨76158, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146360

namespace Row146361
local instance : Fact (Nat.Prime 968423) := ⟨Elkies28.K28Z028.datum742.prime⟩
noncomputable def split : SplitData 968423 where
  t0 := Elkies28.K28Z028.datum742.translatedRoot
  t1 := Elkies28.K28Z028.datum743.translatedRoot
  t2 := Elkies28.K28Z028.datum744.translatedRoot
  exponent := Elkies28.K28Z028.datum742.exponent
  root0 := Elkies28.K28Z028.datum742.root
  root1 := Elkies28.K28Z028.datum743.root
  root2 := Elkies28.K28Z028.datum744.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146361)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76159, by decide⟩ ⟨76160, by decide⟩ ⟨76161, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146361) = [(76159, 2), (76160, 2), (76161, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum742 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum743 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum744 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum742 (mem380 Elkies28.K28Z028.datum742 hm0) ⟨76159, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum743 (mem380 Elkies28.K28Z028.datum743 hm1) ⟨76160, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum744 (mem380 Elkies28.K28Z028.datum744 hm2) ⟨76161, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146361

namespace Row146362
local instance : Fact (Nat.Prime 968467) := ⟨Elkies28.K28Z028.datum747.prime⟩
noncomputable def split : SplitData 968467 where
  t0 := Elkies28.K28Z028.datum747.translatedRoot
  t1 := Elkies28.K28Z028.datum748.translatedRoot
  t2 := Elkies28.K28Z028.datum749.translatedRoot
  exponent := Elkies28.K28Z028.datum747.exponent
  root0 := Elkies28.K28Z028.datum747.root
  root1 := Elkies28.K28Z028.datum748.root
  root2 := Elkies28.K28Z028.datum749.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146362)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76164, by decide⟩ ⟨76165, by decide⟩ ⟨76166, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146362) = [(76164, 2), (76165, 2), (76166, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum747 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum748 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum749 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum747 (mem380 Elkies28.K28Z028.datum747 hm0) ⟨76164, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum748 (mem380 Elkies28.K28Z028.datum748 hm1) ⟨76165, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum749 (mem380 Elkies28.K28Z028.datum749 hm2) ⟨76166, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146362

namespace Row146363
local instance : Fact (Nat.Prime 968689) := ⟨Elkies28.K28Z028.datum761.prime⟩
noncomputable def split : SplitData 968689 where
  t0 := Elkies28.K28Z028.datum761.translatedRoot
  t1 := Elkies28.K28Z028.datum762.translatedRoot
  t2 := Elkies28.K28Z028.datum763.translatedRoot
  exponent := Elkies28.K28Z028.datum761.exponent
  root0 := Elkies28.K28Z028.datum761.root
  root1 := Elkies28.K28Z028.datum762.root
  root2 := Elkies28.K28Z028.datum763.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146363)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76178, by decide⟩ ⟨76179, by decide⟩ ⟨76180, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146363) = [(76178, 2), (76179, 2), (76180, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum761 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum762 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum763 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum761 (mem380 Elkies28.K28Z028.datum761 hm0) ⟨76178, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum762 (mem380 Elkies28.K28Z028.datum762 hm1) ⟨76179, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum763 (mem380 Elkies28.K28Z028.datum763 hm2) ⟨76180, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146363

namespace Row146364
local instance : Fact (Nat.Prime 968761) := ⟨Elkies28.K28Z028.datum765.prime⟩
noncomputable def split : SplitData 968761 where
  t0 := Elkies28.K28Z028.datum765.translatedRoot
  t1 := Elkies28.K28Z028.datum766.translatedRoot
  t2 := Elkies28.K28Z028.datum767.translatedRoot
  exponent := Elkies28.K28Z028.datum765.exponent
  root0 := Elkies28.K28Z028.datum765.root
  root1 := Elkies28.K28Z028.datum766.root
  root2 := Elkies28.K28Z028.datum767.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146364)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76182, by decide⟩ ⟨76183, by decide⟩ ⟨76184, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146364) = [(76182, 2), (76183, 2), (76184, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum765 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum766 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum767 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum765 (mem380 Elkies28.K28Z028.datum765 hm0) ⟨76182, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum766 (mem380 Elkies28.K28Z028.datum766 hm1) ⟨76183, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum767 (mem380 Elkies28.K28Z028.datum767 hm2) ⟨76184, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146364

namespace Row146365
local instance : Fact (Nat.Prime 968801) := ⟨Elkies28.K28Z028.datum768.prime⟩
noncomputable def split : SplitData 968801 where
  t0 := Elkies28.K28Z028.datum768.translatedRoot
  t1 := Elkies28.K28Z028.datum769.translatedRoot
  t2 := Elkies28.K28Z028.datum770.translatedRoot
  exponent := Elkies28.K28Z028.datum768.exponent
  root0 := Elkies28.K28Z028.datum768.root
  root1 := Elkies28.K28Z028.datum769.root
  root2 := Elkies28.K28Z028.datum770.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146365)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76185, by decide⟩ ⟨76186, by decide⟩ ⟨76187, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146365) = [(76185, 2), (76186, 2), (76187, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum768 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum769 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum770 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum768 (mem380 Elkies28.K28Z028.datum768 hm0) ⟨76185, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum769 (mem380 Elkies28.K28Z028.datum769 hm1) ⟨76186, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum770 (mem380 Elkies28.K28Z028.datum770 hm2) ⟨76187, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146365

namespace Row146366
local instance : Fact (Nat.Prime 968827) := ⟨Elkies28.K28Z028.datum773.prime⟩
noncomputable def split : SplitData 968827 where
  t0 := Elkies28.K28Z028.datum773.translatedRoot
  t1 := Elkies28.K28Z028.datum774.translatedRoot
  t2 := Elkies28.K28Z028.datum775.translatedRoot
  exponent := Elkies28.K28Z028.datum773.exponent
  root0 := Elkies28.K28Z028.datum773.root
  root1 := Elkies28.K28Z028.datum774.root
  root2 := Elkies28.K28Z028.datum775.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146366)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76190, by decide⟩ ⟨76191, by decide⟩ ⟨76192, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146366) = [(76190, 2), (76191, 2), (76192, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum773 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum774 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum775 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum773 (mem380 Elkies28.K28Z028.datum773 hm0) ⟨76190, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum774 (mem380 Elkies28.K28Z028.datum774 hm1) ⟨76191, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum775 (mem380 Elkies28.K28Z028.datum775 hm2) ⟨76192, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146366

namespace Row146367
local instance : Fact (Nat.Prime 968879) := ⟨Elkies28.K28Z028.datum777.prime⟩
noncomputable def split : SplitData 968879 where
  t0 := Elkies28.K28Z028.datum777.translatedRoot
  t1 := Elkies28.K28Z028.datum778.translatedRoot
  t2 := Elkies28.K28Z028.datum779.translatedRoot
  exponent := Elkies28.K28Z028.datum777.exponent
  root0 := Elkies28.K28Z028.datum777.root
  root1 := Elkies28.K28Z028.datum778.root
  root2 := Elkies28.K28Z028.datum779.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146367)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76194, by decide⟩ ⟨76195, by decide⟩ ⟨76196, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146367) = [(76194, 2), (76195, 2), (76196, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum777 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum778 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum779 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum777 (mem380 Elkies28.K28Z028.datum777 hm0) ⟨76194, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum778 (mem380 Elkies28.K28Z028.datum778 hm1) ⟨76195, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum779 (mem380 Elkies28.K28Z028.datum779 hm2) ⟨76196, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146367

namespace Row146368
local instance : Fact (Nat.Prime 969109) := ⟨Elkies28.K28Z028.datum788.prime⟩
noncomputable def split : SplitData 969109 where
  t0 := Elkies28.K28Z028.datum788.translatedRoot
  t1 := Elkies28.K28Z028.datum789.translatedRoot
  t2 := Elkies28.K28Z028.datum790.translatedRoot
  exponent := Elkies28.K28Z028.datum788.exponent
  root0 := Elkies28.K28Z028.datum788.root
  root1 := Elkies28.K28Z028.datum789.root
  root2 := Elkies28.K28Z028.datum790.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146368)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76205, by decide⟩ ⟨76206, by decide⟩ ⟨76207, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146368) = [(76205, 2), (76206, 2), (76207, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum788 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum789 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum790 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum788 (mem381 Elkies28.K28Z028.datum788 hm0) ⟨76205, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum789 (mem381 Elkies28.K28Z028.datum789 hm1) ⟨76206, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum790 (mem381 Elkies28.K28Z028.datum790 hm2) ⟨76207, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146368

namespace Row146369
local instance : Fact (Nat.Prime 969233) := ⟨Elkies28.K28Z028.datum794.prime⟩
noncomputable def split : SplitData 969233 where
  t0 := Elkies28.K28Z028.datum794.translatedRoot
  t1 := Elkies28.K28Z028.datum795.translatedRoot
  t2 := Elkies28.K28Z028.datum796.translatedRoot
  exponent := Elkies28.K28Z028.datum794.exponent
  root0 := Elkies28.K28Z028.datum794.root
  root1 := Elkies28.K28Z028.datum795.root
  root2 := Elkies28.K28Z028.datum796.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146369)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76211, by decide⟩ ⟨76212, by decide⟩ ⟨76213, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146369) = [(76211, 2), (76212, 2), (76213, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum794 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum795 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum796 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum794 (mem381 Elkies28.K28Z028.datum794 hm0) ⟨76211, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum795 (mem381 Elkies28.K28Z028.datum795 hm1) ⟨76212, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum796 (mem381 Elkies28.K28Z028.datum796 hm2) ⟨76213, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146369

namespace Row146370
local instance : Fact (Nat.Prime 969407) := ⟨Elkies28.K28Z028.datum804.prime⟩
noncomputable def split : SplitData 969407 where
  t0 := Elkies28.K28Z028.datum804.translatedRoot
  t1 := Elkies28.K28Z028.datum805.translatedRoot
  t2 := Elkies28.K28Z028.datum806.translatedRoot
  exponent := Elkies28.K28Z028.datum804.exponent
  root0 := Elkies28.K28Z028.datum804.root
  root1 := Elkies28.K28Z028.datum805.root
  root2 := Elkies28.K28Z028.datum806.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146370)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76221, by decide⟩ ⟨76222, by decide⟩ ⟨76223, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146370) = [(76221, 2), (76222, 2), (76223, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum804 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum805 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum806 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum804 (mem381 Elkies28.K28Z028.datum804 hm0) ⟨76221, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum805 (mem381 Elkies28.K28Z028.datum805 hm1) ⟨76222, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum806 (mem381 Elkies28.K28Z028.datum806 hm2) ⟨76223, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146370

namespace Row146371
local instance : Fact (Nat.Prime 969443) := ⟨Elkies28.K28Z028.datum809.prime⟩
noncomputable def split : SplitData 969443 where
  t0 := Elkies28.K28Z028.datum809.translatedRoot
  t1 := Elkies28.K28Z028.datum810.translatedRoot
  t2 := Elkies28.K28Z028.datum811.translatedRoot
  exponent := Elkies28.K28Z028.datum809.exponent
  root0 := Elkies28.K28Z028.datum809.root
  root1 := Elkies28.K28Z028.datum810.root
  root2 := Elkies28.K28Z028.datum811.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146371)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76226, by decide⟩ ⟨76227, by decide⟩ ⟨76228, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146371) = [(76226, 2), (76227, 2), (76228, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum809 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum810 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum811 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum809 (mem381 Elkies28.K28Z028.datum809 hm0) ⟨76226, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum810 (mem381 Elkies28.K28Z028.datum810 hm1) ⟨76227, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum811 (mem381 Elkies28.K28Z028.datum811 hm2) ⟨76228, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146371

namespace Row146372
local instance : Fact (Nat.Prime 969461) := ⟨Elkies28.K28Z028.datum812.prime⟩
noncomputable def split : SplitData 969461 where
  t0 := Elkies28.K28Z028.datum812.translatedRoot
  t1 := Elkies28.K28Z028.datum813.translatedRoot
  t2 := Elkies28.K28Z028.datum814.translatedRoot
  exponent := Elkies28.K28Z028.datum812.exponent
  root0 := Elkies28.K28Z028.datum812.root
  root1 := Elkies28.K28Z028.datum813.root
  root2 := Elkies28.K28Z028.datum814.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146372)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76229, by decide⟩ ⟨76230, by decide⟩ ⟨76231, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146372) = [(76229, 2), (76230, 2), (76231, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum812 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum813 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum814 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum812 (mem381 Elkies28.K28Z028.datum812 hm0) ⟨76229, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum813 (mem381 Elkies28.K28Z028.datum813 hm1) ⟨76230, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum814 (mem381 Elkies28.K28Z028.datum814 hm2) ⟨76231, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146372

namespace Row146373
local instance : Fact (Nat.Prime 969467) := ⟨Elkies28.K28Z028.datum815.prime⟩
noncomputable def split : SplitData 969467 where
  t0 := Elkies28.K28Z028.datum815.translatedRoot
  t1 := Elkies28.K28Z028.datum816.translatedRoot
  t2 := Elkies28.K28Z028.datum817.translatedRoot
  exponent := Elkies28.K28Z028.datum815.exponent
  root0 := Elkies28.K28Z028.datum815.root
  root1 := Elkies28.K28Z028.datum816.root
  root2 := Elkies28.K28Z028.datum817.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146373)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76232, by decide⟩ ⟨76233, by decide⟩ ⟨76234, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146373) = [(76232, 2), (76233, 2), (76234, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum815 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum816 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum817 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum815 (mem381 Elkies28.K28Z028.datum815 hm0) ⟨76232, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum816 (mem381 Elkies28.K28Z028.datum816 hm1) ⟨76233, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum817 (mem381 Elkies28.K28Z028.datum817 hm2) ⟨76234, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146373

namespace Row146374
local instance : Fact (Nat.Prime 969503) := ⟨Elkies28.K28Z028.datum819.prime⟩
noncomputable def split : SplitData 969503 where
  t0 := Elkies28.K28Z028.datum819.translatedRoot
  t1 := Elkies28.K28Z028.datum820.translatedRoot
  t2 := Elkies28.K28Z028.datum821.translatedRoot
  exponent := Elkies28.K28Z028.datum819.exponent
  root0 := Elkies28.K28Z028.datum819.root
  root1 := Elkies28.K28Z028.datum820.root
  root2 := Elkies28.K28Z028.datum821.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146374)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76236, by decide⟩ ⟨76237, by decide⟩ ⟨76238, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146374) = [(76236, 2), (76237, 2), (76238, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum819 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum820 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum821 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum819 (mem381 Elkies28.K28Z028.datum819 hm0) ⟨76236, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum820 (mem381 Elkies28.K28Z028.datum820 hm1) ⟨76237, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum821 (mem381 Elkies28.K28Z028.datum821 hm2) ⟨76238, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146374

namespace Row146375
local instance : Fact (Nat.Prime 969593) := ⟨Elkies28.K28Z028.datum824.prime⟩
noncomputable def split : SplitData 969593 where
  t0 := Elkies28.K28Z028.datum824.translatedRoot
  t1 := Elkies28.K28Z028.datum825.translatedRoot
  t2 := Elkies28.K28Z028.datum826.translatedRoot
  exponent := Elkies28.K28Z028.datum824.exponent
  root0 := Elkies28.K28Z028.datum824.root
  root1 := Elkies28.K28Z028.datum825.root
  root2 := Elkies28.K28Z028.datum826.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146375)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76241, by decide⟩ ⟨76242, by decide⟩ ⟨76243, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146375) = [(76241, 2), (76242, 2), (76243, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum824 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum825 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum826 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum824 (mem381 Elkies28.K28Z028.datum824 hm0) ⟨76241, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum825 (mem381 Elkies28.K28Z028.datum825 hm1) ⟨76242, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum826 (mem381 Elkies28.K28Z028.datum826 hm2) ⟨76243, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146375

namespace Row146376
local instance : Fact (Nat.Prime 969667) := ⟨Elkies28.K28Z028.datum829.prime⟩
noncomputable def split : SplitData 969667 where
  t0 := Elkies28.K28Z028.datum829.translatedRoot
  t1 := Elkies28.K28Z028.datum830.translatedRoot
  t2 := Elkies28.K28Z028.datum831.translatedRoot
  exponent := Elkies28.K28Z028.datum829.exponent
  root0 := Elkies28.K28Z028.datum829.root
  root1 := Elkies28.K28Z028.datum830.root
  root2 := Elkies28.K28Z028.datum831.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146376)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76246, by decide⟩ ⟨76247, by decide⟩ ⟨76248, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146376) = [(76246, 2), (76247, 2), (76248, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum829 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum830 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum831 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum829 (mem381 Elkies28.K28Z028.datum829 hm0) ⟨76246, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum830 (mem381 Elkies28.K28Z028.datum830 hm1) ⟨76247, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum831 (mem381 Elkies28.K28Z028.datum831 hm2) ⟨76248, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146376

namespace Row146377
local instance : Fact (Nat.Prime 969679) := ⟨Elkies28.K28Z028.datum833.prime⟩
noncomputable def split : SplitData 969679 where
  t0 := Elkies28.K28Z028.datum833.translatedRoot
  t1 := Elkies28.K28Z028.datum834.translatedRoot
  t2 := Elkies28.K28Z028.datum835.translatedRoot
  exponent := Elkies28.K28Z028.datum833.exponent
  root0 := Elkies28.K28Z028.datum833.root
  root1 := Elkies28.K28Z028.datum834.root
  root2 := Elkies28.K28Z028.datum835.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146377)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76250, by decide⟩ ⟨76251, by decide⟩ ⟨76252, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146377) = [(76250, 2), (76251, 2), (76252, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum833 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum834 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum835 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum833 (mem381 Elkies28.K28Z028.datum833 hm0) ⟨76250, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum834 (mem381 Elkies28.K28Z028.datum834 hm1) ⟨76251, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum835 (mem381 Elkies28.K28Z028.datum835 hm2) ⟨76252, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146377

namespace Row146378
local instance : Fact (Nat.Prime 969719) := ⟨Elkies28.K28Z028.datum836.prime⟩
noncomputable def split : SplitData 969719 where
  t0 := Elkies28.K28Z028.datum836.translatedRoot
  t1 := Elkies28.K28Z028.datum837.translatedRoot
  t2 := Elkies28.K28Z028.datum838.translatedRoot
  exponent := Elkies28.K28Z028.datum836.exponent
  root0 := Elkies28.K28Z028.datum836.root
  root1 := Elkies28.K28Z028.datum837.root
  root2 := Elkies28.K28Z028.datum838.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146378)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76253, by decide⟩ ⟨76254, by decide⟩ ⟨76255, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146378) = [(76253, 2), (76254, 2), (76255, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum836 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum837 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum838 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum836 (mem381 Elkies28.K28Z028.datum836 hm0) ⟨76253, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum837 (mem381 Elkies28.K28Z028.datum837 hm1) ⟨76254, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum838 (mem381 Elkies28.K28Z028.datum838 hm2) ⟨76255, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146378

namespace Row146379
local instance : Fact (Nat.Prime 969797) := ⟨Elkies28.K28Z028.datum841.prime⟩
noncomputable def split : SplitData 969797 where
  t0 := Elkies28.K28Z028.datum841.translatedRoot
  t1 := Elkies28.K28Z028.datum842.translatedRoot
  t2 := Elkies28.K28Z028.datum843.translatedRoot
  exponent := Elkies28.K28Z028.datum841.exponent
  root0 := Elkies28.K28Z028.datum841.root
  root1 := Elkies28.K28Z028.datum842.root
  root2 := Elkies28.K28Z028.datum843.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146379)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76258, by decide⟩ ⟨76259, by decide⟩ ⟨76260, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146379) = [(76258, 2), (76259, 2), (76260, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum841 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum842 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum843 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum841 (mem381 Elkies28.K28Z028.datum841 hm0) ⟨76258, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum842 (mem381 Elkies28.K28Z028.datum842 hm1) ⟨76259, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum843 (mem381 Elkies28.K28Z028.datum843 hm2) ⟨76260, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146379

namespace Row146380
local instance : Fact (Nat.Prime 969889) := ⟨Elkies28.K28Z028.datum847.prime⟩
noncomputable def split : SplitData 969889 where
  t0 := Elkies28.K28Z028.datum847.translatedRoot
  t1 := Elkies28.K28Z028.datum848.translatedRoot
  t2 := Elkies28.K28Z028.datum849.translatedRoot
  exponent := Elkies28.K28Z028.datum847.exponent
  root0 := Elkies28.K28Z028.datum847.root
  root1 := Elkies28.K28Z028.datum848.root
  root2 := Elkies28.K28Z028.datum849.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146380)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76264, by decide⟩ ⟨76265, by decide⟩ ⟨76266, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146380) = [(76264, 2), (76265, 2), (76266, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum847 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum848 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum849 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum847 (mem381 Elkies28.K28Z028.datum847 hm0) ⟨76264, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum848 (mem381 Elkies28.K28Z028.datum848 hm1) ⟨76265, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum849 (mem381 Elkies28.K28Z028.datum849 hm2) ⟨76266, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146380

namespace Row146381
local instance : Fact (Nat.Prime 969923) := ⟨Elkies28.K28Z028.datum852.prime⟩
noncomputable def split : SplitData 969923 where
  t0 := Elkies28.K28Z028.datum852.translatedRoot
  t1 := Elkies28.K28Z028.datum853.translatedRoot
  t2 := Elkies28.K28Z028.datum854.translatedRoot
  exponent := Elkies28.K28Z028.datum852.exponent
  root0 := Elkies28.K28Z028.datum852.root
  root1 := Elkies28.K28Z028.datum853.root
  root2 := Elkies28.K28Z028.datum854.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146381)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76269, by decide⟩ ⟨76270, by decide⟩ ⟨76271, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146381) = [(76269, 2), (76270, 2), (76271, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum852 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum853 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum854 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum852 (mem381 Elkies28.K28Z028.datum852 hm0) ⟨76269, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum853 (mem381 Elkies28.K28Z028.datum853 hm1) ⟨76270, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum854 (mem381 Elkies28.K28Z028.datum854 hm2) ⟨76271, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146381

namespace Row146382
local instance : Fact (Nat.Prime 970027) := ⟨Elkies28.K28Z028.datum857.prime⟩
noncomputable def split : SplitData 970027 where
  t0 := Elkies28.K28Z028.datum857.translatedRoot
  t1 := Elkies28.K28Z028.datum858.translatedRoot
  t2 := Elkies28.K28Z028.datum859.translatedRoot
  exponent := Elkies28.K28Z028.datum857.exponent
  root0 := Elkies28.K28Z028.datum857.root
  root1 := Elkies28.K28Z028.datum858.root
  root2 := Elkies28.K28Z028.datum859.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146382)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76274, by decide⟩ ⟨76275, by decide⟩ ⟨76276, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146382) = [(76274, 2), (76275, 2), (76276, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum857 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum858 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum859 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum857 (mem381 Elkies28.K28Z028.datum857 hm0) ⟨76274, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum858 (mem381 Elkies28.K28Z028.datum858 hm1) ⟨76275, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum859 (mem381 Elkies28.K28Z028.datum859 hm2) ⟨76276, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146382

namespace Row146383
local instance : Fact (Nat.Prime 970069) := ⟨Elkies28.K28Z028.datum864.prime⟩
noncomputable def split : SplitData 970069 where
  t0 := Elkies28.K28Z028.datum864.translatedRoot
  t1 := Elkies28.K28Z028.datum865.translatedRoot
  t2 := Elkies28.K28Z028.datum866.translatedRoot
  exponent := Elkies28.K28Z028.datum864.exponent
  root0 := Elkies28.K28Z028.datum864.root
  root1 := Elkies28.K28Z028.datum865.root
  root2 := Elkies28.K28Z028.datum866.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146383)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76281, by decide⟩ ⟨76282, by decide⟩ ⟨76283, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146383) = [(76281, 2), (76282, 2), (76283, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum864 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum865 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum866 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum864 (mem381 Elkies28.K28Z028.datum864 hm0) ⟨76281, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum865 (mem381 Elkies28.K28Z028.datum865 hm1) ⟨76282, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum866 (mem381 Elkies28.K28Z028.datum866 hm2) ⟨76283, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146383

namespace Row146384
local instance : Fact (Nat.Prime 970087) := ⟨Elkies28.K28Z028.datum867.prime⟩
noncomputable def split : SplitData 970087 where
  t0 := Elkies28.K28Z028.datum867.translatedRoot
  t1 := Elkies28.K28Z028.datum868.translatedRoot
  t2 := Elkies28.K28Z028.datum869.translatedRoot
  exponent := Elkies28.K28Z028.datum867.exponent
  root0 := Elkies28.K28Z028.datum867.root
  root1 := Elkies28.K28Z028.datum868.root
  root2 := Elkies28.K28Z028.datum869.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146384)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76284, by decide⟩ ⟨76285, by decide⟩ ⟨76286, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146384) = [(76284, 2), (76285, 2), (76286, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum867 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum868 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum869 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum867 (mem381 Elkies28.K28Z028.datum867 hm0) ⟨76284, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum868 (mem381 Elkies28.K28Z028.datum868 hm1) ⟨76285, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum869 (mem381 Elkies28.K28Z028.datum869 hm2) ⟨76286, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146384

namespace Row146385
local instance : Fact (Nat.Prime 970091) := ⟨Elkies28.K28Z028.datum870.prime⟩
noncomputable def split : SplitData 970091 where
  t0 := Elkies28.K28Z028.datum870.translatedRoot
  t1 := Elkies28.K28Z028.datum871.translatedRoot
  t2 := Elkies28.K28Z028.datum872.translatedRoot
  exponent := Elkies28.K28Z028.datum870.exponent
  root0 := Elkies28.K28Z028.datum870.root
  root1 := Elkies28.K28Z028.datum871.root
  root2 := Elkies28.K28Z028.datum872.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146385)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76287, by decide⟩ ⟨76288, by decide⟩ ⟨76289, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146385) = [(76287, 2), (76288, 2), (76289, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum870 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum871 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum872 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum870 (mem381 Elkies28.K28Z028.datum870 hm0) ⟨76287, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum871 (mem381 Elkies28.K28Z028.datum871 hm1) ⟨76288, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum872 (mem381 Elkies28.K28Z028.datum872 hm2) ⟨76289, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146385

namespace Row146386
local instance : Fact (Nat.Prime 970261) := ⟨Elkies28.K28Z028.datum878.prime⟩
noncomputable def split : SplitData 970261 where
  t0 := Elkies28.K28Z028.datum878.translatedRoot
  t1 := Elkies28.K28Z028.datum879.translatedRoot
  t2 := Elkies28.K28Z028.datum880.translatedRoot
  exponent := Elkies28.K28Z028.datum878.exponent
  root0 := Elkies28.K28Z028.datum878.root
  root1 := Elkies28.K28Z028.datum879.root
  root2 := Elkies28.K28Z028.datum880.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146386)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76295, by decide⟩ ⟨76296, by decide⟩ ⟨76297, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146386) = [(76295, 2), (76296, 2), (76297, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum878 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum879 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum880 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum878 (mem381 Elkies28.K28Z028.datum878 hm0) ⟨76295, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum879 (mem381 Elkies28.K28Z028.datum879 hm1) ⟨76296, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum880 (mem381 Elkies28.K28Z028.datum880 hm2) ⟨76297, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146386

namespace Row146387
local instance : Fact (Nat.Prime 970537) := ⟨Elkies28.K28Z028.datum890.prime⟩
noncomputable def split : SplitData 970537 where
  t0 := Elkies28.K28Z028.datum890.translatedRoot
  t1 := Elkies28.K28Z028.datum891.translatedRoot
  t2 := Elkies28.K28Z028.datum892.translatedRoot
  exponent := Elkies28.K28Z028.datum890.exponent
  root0 := Elkies28.K28Z028.datum890.root
  root1 := Elkies28.K28Z028.datum891.root
  root2 := Elkies28.K28Z028.datum892.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146387)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76307, by decide⟩ ⟨76308, by decide⟩ ⟨76309, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146387) = [(76307, 2), (76308, 2), (76309, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum890 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum891 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum892 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum890 (mem381 Elkies28.K28Z028.datum890 hm0) ⟨76307, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum891 (mem381 Elkies28.K28Z028.datum891 hm1) ⟨76308, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum892 (mem381 Elkies28.K28Z028.datum892 hm2) ⟨76309, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146387

namespace Row146388
local instance : Fact (Nat.Prime 970573) := ⟨Elkies28.K28Z028.datum895.prime⟩
noncomputable def split : SplitData 970573 where
  t0 := Elkies28.K28Z028.datum895.translatedRoot
  t1 := Elkies28.K28Z028.datum896.translatedRoot
  t2 := Elkies28.K28Z028.datum897.translatedRoot
  exponent := Elkies28.K28Z028.datum895.exponent
  root0 := Elkies28.K28Z028.datum895.root
  root1 := Elkies28.K28Z028.datum896.root
  root2 := Elkies28.K28Z028.datum897.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146388)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76312, by decide⟩ ⟨76313, by decide⟩ ⟨76314, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146388) = [(76312, 2), (76313, 2), (76314, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum895 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum896 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum897 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum895 (mem381 Elkies28.K28Z028.datum895 hm0) ⟨76312, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum896 (mem381 Elkies28.K28Z028.datum896 hm1) ⟨76313, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum897 (mem381 Elkies28.K28Z028.datum897 hm2) ⟨76314, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146388

namespace Row146389
local instance : Fact (Nat.Prime 970687) := ⟨Elkies28.K28Z028.datum902.prime⟩
noncomputable def split : SplitData 970687 where
  t0 := Elkies28.K28Z028.datum902.translatedRoot
  t1 := Elkies28.K28Z028.datum903.translatedRoot
  t2 := Elkies28.K28Z028.datum904.translatedRoot
  exponent := Elkies28.K28Z028.datum902.exponent
  root0 := Elkies28.K28Z028.datum902.root
  root1 := Elkies28.K28Z028.datum903.root
  root2 := Elkies28.K28Z028.datum904.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146389)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76319, by decide⟩ ⟨76320, by decide⟩ ⟨76321, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146389) = [(76319, 2), (76320, 2), (76321, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum902 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum903 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum904 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum902 (mem381 Elkies28.K28Z028.datum902 hm0) ⟨76319, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum903 (mem381 Elkies28.K28Z028.datum903 hm1) ⟨76320, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum904 (mem381 Elkies28.K28Z028.datum904 hm2) ⟨76321, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146389

namespace Row146390
local instance : Fact (Nat.Prime 970847) := ⟨Elkies28.K28Z028.datum911.prime⟩
noncomputable def split : SplitData 970847 where
  t0 := Elkies28.K28Z028.datum911.translatedRoot
  t1 := Elkies28.K28Z028.datum912.translatedRoot
  t2 := Elkies28.K28Z028.datum913.translatedRoot
  exponent := Elkies28.K28Z028.datum911.exponent
  root0 := Elkies28.K28Z028.datum911.root
  root1 := Elkies28.K28Z028.datum912.root
  root2 := Elkies28.K28Z028.datum913.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146390)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76328, by decide⟩ ⟨76329, by decide⟩ ⟨76330, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146390) = [(76328, 2), (76329, 2), (76330, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum911 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum912 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum913 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum911 (mem381 Elkies28.K28Z028.datum911 hm0) ⟨76328, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum912 (mem381 Elkies28.K28Z028.datum912 hm1) ⟨76329, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum913 (mem381 Elkies28.K28Z028.datum913 hm2) ⟨76330, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146390

namespace Row146391
local instance : Fact (Nat.Prime 970909) := ⟨Elkies28.K28Z028.datum918.prime⟩
noncomputable def split : SplitData 970909 where
  t0 := Elkies28.K28Z028.datum918.translatedRoot
  t1 := Elkies28.K28Z028.datum919.translatedRoot
  t2 := Elkies28.K28Z028.datum920.translatedRoot
  exponent := Elkies28.K28Z028.datum918.exponent
  root0 := Elkies28.K28Z028.datum918.root
  root1 := Elkies28.K28Z028.datum919.root
  root2 := Elkies28.K28Z028.datum920.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146391)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76335, by decide⟩ ⟨76336, by decide⟩ ⟨76337, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146391) = [(76335, 2), (76336, 2), (76337, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum918 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum919 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum920 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum918 (mem381 Elkies28.K28Z028.datum918 hm0) ⟨76335, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum919 (mem381 Elkies28.K28Z028.datum919 hm1) ⟨76336, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum920 (mem381 Elkies28.K28Z028.datum920 hm2) ⟨76337, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146391

namespace Row146392
local instance : Fact (Nat.Prime 971099) := ⟨Elkies28.K28Z028.datum929.prime⟩
noncomputable def split : SplitData 971099 where
  t0 := Elkies28.K28Z028.datum929.translatedRoot
  t1 := Elkies28.K28Z028.datum930.translatedRoot
  t2 := Elkies28.K28Z028.datum931.translatedRoot
  exponent := Elkies28.K28Z028.datum929.exponent
  root0 := Elkies28.K28Z028.datum929.root
  root1 := Elkies28.K28Z028.datum930.root
  root2 := Elkies28.K28Z028.datum931.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146392)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76346, by decide⟩ ⟨76347, by decide⟩ ⟨76348, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146392) = [(76346, 2), (76347, 2), (76348, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum929 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum930 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum931 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum929 (mem381 Elkies28.K28Z028.datum929 hm0) ⟨76346, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum930 (mem381 Elkies28.K28Z028.datum930 hm1) ⟨76347, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum931 (mem381 Elkies28.K28Z028.datum931 hm2) ⟨76348, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146392

namespace Row146393
local instance : Fact (Nat.Prime 971153) := ⟨Elkies28.K28Z028.datum935.prime⟩
noncomputable def split : SplitData 971153 where
  t0 := Elkies28.K28Z028.datum935.translatedRoot
  t1 := Elkies28.K28Z028.datum936.translatedRoot
  t2 := Elkies28.K28Z028.datum937.translatedRoot
  exponent := Elkies28.K28Z028.datum935.exponent
  root0 := Elkies28.K28Z028.datum935.root
  root1 := Elkies28.K28Z028.datum936.root
  root2 := Elkies28.K28Z028.datum937.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146393)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76352, by decide⟩ ⟨76353, by decide⟩ ⟨76354, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146393) = [(76352, 2), (76353, 2), (76354, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum935 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum936 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum937 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum935 (mem381 Elkies28.K28Z028.datum935 hm0) ⟨76352, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum936 (mem381 Elkies28.K28Z028.datum936 hm1) ⟨76353, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum937 (mem381 Elkies28.K28Z028.datum937 hm2) ⟨76354, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146393

namespace Row146394
local instance : Fact (Nat.Prime 971237) := ⟨Elkies28.K28Z028.datum939.prime⟩
noncomputable def split : SplitData 971237 where
  t0 := Elkies28.K28Z028.datum939.translatedRoot
  t1 := Elkies28.K28Z028.datum940.translatedRoot
  t2 := Elkies28.K28Z028.datum941.translatedRoot
  exponent := Elkies28.K28Z028.datum939.exponent
  root0 := Elkies28.K28Z028.datum939.root
  root1 := Elkies28.K28Z028.datum940.root
  root2 := Elkies28.K28Z028.datum941.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146394)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76356, by decide⟩ ⟨76357, by decide⟩ ⟨76358, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146394) = [(76356, 2), (76357, 2), (76358, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum939 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum940 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum941 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum939 (mem381 Elkies28.K28Z028.datum939 hm0) ⟨76356, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum940 (mem381 Elkies28.K28Z028.datum940 hm1) ⟨76357, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum941 (mem381 Elkies28.K28Z028.datum941 hm2) ⟨76358, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146394

namespace Row146395
local instance : Fact (Nat.Prime 971441) := ⟨Elkies28.K28Z028.datum952.prime⟩
noncomputable def split : SplitData 971441 where
  t0 := Elkies28.K28Z028.datum952.translatedRoot
  t1 := Elkies28.K28Z028.datum953.translatedRoot
  t2 := Elkies28.K28Z028.datum954.translatedRoot
  exponent := Elkies28.K28Z028.datum952.exponent
  root0 := Elkies28.K28Z028.datum952.root
  root1 := Elkies28.K28Z028.datum953.root
  root2 := Elkies28.K28Z028.datum954.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146395)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76369, by decide⟩ ⟨76370, by decide⟩ ⟨76371, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146395) = [(76369, 2), (76370, 2), (76371, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum952 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum953 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum954 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum952 (mem381 Elkies28.K28Z028.datum952 hm0) ⟨76369, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum953 (mem381 Elkies28.K28Z028.datum953 hm1) ⟨76370, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum954 (mem381 Elkies28.K28Z028.datum954 hm2) ⟨76371, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146395

namespace Row146396
local instance : Fact (Nat.Prime 971549) := ⟨Elkies28.K28Z028.datum961.prime⟩
noncomputable def split : SplitData 971549 where
  t0 := Elkies28.K28Z028.datum961.translatedRoot
  t1 := Elkies28.K28Z028.datum962.translatedRoot
  t2 := Elkies28.K28Z028.datum963.translatedRoot
  exponent := Elkies28.K28Z028.datum961.exponent
  root0 := Elkies28.K28Z028.datum961.root
  root1 := Elkies28.K28Z028.datum962.root
  root2 := Elkies28.K28Z028.datum963.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146396)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76378, by decide⟩ ⟨76379, by decide⟩ ⟨76380, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146396) = [(76378, 2), (76379, 2), (76380, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum961 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum962 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum963 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum961 (mem381 Elkies28.K28Z028.datum961 hm0) ⟨76378, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum962 (mem381 Elkies28.K28Z028.datum962 hm1) ⟨76379, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum963 (mem381 Elkies28.K28Z028.datum963 hm2) ⟨76380, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146396

namespace Row146397
local instance : Fact (Nat.Prime 971651) := ⟨Elkies28.K28Z028.datum967.prime⟩
noncomputable def split : SplitData 971651 where
  t0 := Elkies28.K28Z028.datum967.translatedRoot
  t1 := Elkies28.K28Z028.datum968.translatedRoot
  t2 := Elkies28.K28Z028.datum969.translatedRoot
  exponent := Elkies28.K28Z028.datum967.exponent
  root0 := Elkies28.K28Z028.datum967.root
  root1 := Elkies28.K28Z028.datum968.root
  root2 := Elkies28.K28Z028.datum969.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146397)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76384, by decide⟩ ⟨76385, by decide⟩ ⟨76386, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146397) = [(76384, 2), (76385, 2), (76386, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum967 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum968 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum969 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum967 (mem381 Elkies28.K28Z028.datum967 hm0) ⟨76384, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum968 (mem381 Elkies28.K28Z028.datum968 hm1) ⟨76385, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum969 (mem381 Elkies28.K28Z028.datum969 hm2) ⟨76386, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146397

namespace Row146398
local instance : Fact (Nat.Prime 971759) := ⟨Elkies28.K28Z028.datum976.prime⟩
noncomputable def split : SplitData 971759 where
  t0 := Elkies28.K28Z028.datum976.translatedRoot
  t1 := Elkies28.K28Z028.datum977.translatedRoot
  t2 := Elkies28.K28Z028.datum978.translatedRoot
  exponent := Elkies28.K28Z028.datum976.exponent
  root0 := Elkies28.K28Z028.datum976.root
  root1 := Elkies28.K28Z028.datum977.root
  root2 := Elkies28.K28Z028.datum978.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146398)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76393, by decide⟩ ⟨76394, by decide⟩ ⟨76395, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146398) = [(76393, 2), (76394, 2), (76395, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum976 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum977 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum978 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum976 (mem381 Elkies28.K28Z028.datum976 hm0) ⟨76393, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum977 (mem381 Elkies28.K28Z028.datum977 hm1) ⟨76394, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum978 (mem381 Elkies28.K28Z028.datum978 hm2) ⟨76395, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146398

namespace Row146399
local instance : Fact (Nat.Prime 971821) := ⟨Elkies28.K28Z028.datum980.prime⟩
noncomputable def split : SplitData 971821 where
  t0 := Elkies28.K28Z028.datum980.translatedRoot
  t1 := Elkies28.K28Z028.datum981.translatedRoot
  t2 := Elkies28.K28Z028.datum982.translatedRoot
  exponent := Elkies28.K28Z028.datum980.exponent
  root0 := Elkies28.K28Z028.datum980.root
  root1 := Elkies28.K28Z028.datum981.root
  root2 := Elkies28.K28Z028.datum982.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146399)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76397, by decide⟩ ⟨76398, by decide⟩ ⟨76399, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146399) = [(76397, 2), (76398, 2), (76399, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum980 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum981 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum982 ∈ Elkies28.K28C381.rawData := by simp [Elkies28.K28C381.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum980 (mem381 Elkies28.K28Z028.datum980 hm0) ⟨76397, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum981 (mem381 Elkies28.K28Z028.datum981 hm1) ⟨76398, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum982 (mem381 Elkies28.K28Z028.datum982 hm2) ⟨76399, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146399

namespace Row146400
local instance : Fact (Nat.Prime 971863) := ⟨Elkies28.K28Z028.datum985.prime⟩
noncomputable def split : SplitData 971863 where
  t0 := Elkies28.K28Z028.datum985.translatedRoot
  t1 := Elkies28.K28Z028.datum986.translatedRoot
  t2 := Elkies28.K28Z028.datum987.translatedRoot
  exponent := Elkies28.K28Z028.datum985.exponent
  root0 := Elkies28.K28Z028.datum985.root
  root1 := Elkies28.K28Z028.datum986.root
  root2 := Elkies28.K28Z028.datum987.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146400)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76402, by decide⟩ ⟨76403, by decide⟩ ⟨76404, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146400) = [(76402, 2), (76403, 2), (76404, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum985 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum986 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum987 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum985 (mem382 Elkies28.K28Z028.datum985 hm0) ⟨76402, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum986 (mem382 Elkies28.K28Z028.datum986 hm1) ⟨76403, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum987 (mem382 Elkies28.K28Z028.datum987 hm2) ⟨76404, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146400

namespace Row146401
local instance : Fact (Nat.Prime 971903) := ⟨Elkies28.K28Z028.datum989.prime⟩
noncomputable def split : SplitData 971903 where
  t0 := Elkies28.K28Z028.datum989.translatedRoot
  t1 := Elkies28.K28Z028.datum990.translatedRoot
  t2 := Elkies28.K28Z028.datum991.translatedRoot
  exponent := Elkies28.K28Z028.datum989.exponent
  root0 := Elkies28.K28Z028.datum989.root
  root1 := Elkies28.K28Z028.datum990.root
  root2 := Elkies28.K28Z028.datum991.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146401)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76406, by decide⟩ ⟨76407, by decide⟩ ⟨76408, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146401) = [(76406, 2), (76407, 2), (76408, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum989 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum990 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum991 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum989 (mem382 Elkies28.K28Z028.datum989 hm0) ⟨76406, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum990 (mem382 Elkies28.K28Z028.datum990 hm1) ⟨76407, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum991 (mem382 Elkies28.K28Z028.datum991 hm2) ⟨76408, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146401

namespace Row146402
local instance : Fact (Nat.Prime 971921) := ⟨Elkies28.K28Z028.datum992.prime⟩
noncomputable def split : SplitData 971921 where
  t0 := Elkies28.K28Z028.datum992.translatedRoot
  t1 := Elkies28.K28Z028.datum993.translatedRoot
  t2 := Elkies28.K28Z028.datum994.translatedRoot
  exponent := Elkies28.K28Z028.datum992.exponent
  root0 := Elkies28.K28Z028.datum992.root
  root1 := Elkies28.K28Z028.datum993.root
  root2 := Elkies28.K28Z028.datum994.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146402)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76409, by decide⟩ ⟨76410, by decide⟩ ⟨76411, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146402) = [(76409, 2), (76410, 2), (76411, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum992 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum993 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum994 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum992 (mem382 Elkies28.K28Z028.datum992 hm0) ⟨76409, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum993 (mem382 Elkies28.K28Z028.datum993 hm1) ⟨76410, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum994 (mem382 Elkies28.K28Z028.datum994 hm2) ⟨76411, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146402

namespace Row146403
local instance : Fact (Nat.Prime 972029) := ⟨Elkies28.K28Z029.datum001.prime⟩
noncomputable def split : SplitData 972029 where
  t0 := Elkies28.K28Z029.datum001.translatedRoot
  t1 := Elkies28.K28Z029.datum002.translatedRoot
  t2 := Elkies28.K28Z029.datum003.translatedRoot
  exponent := Elkies28.K28Z029.datum001.exponent
  root0 := Elkies28.K28Z029.datum001.root
  root1 := Elkies28.K28Z029.datum002.root
  root2 := Elkies28.K28Z029.datum003.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146403)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76418, by decide⟩ ⟨76419, by decide⟩ ⟨76420, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146403) = [(76418, 2), (76419, 2), (76420, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum001 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum002 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum003 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum001 (mem382 Elkies28.K28Z029.datum001 hm0) ⟨76418, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum002 (mem382 Elkies28.K28Z029.datum002 hm1) ⟨76419, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum003 (mem382 Elkies28.K28Z029.datum003 hm2) ⟨76420, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146403

namespace Row146404
local instance : Fact (Nat.Prime 972091) := ⟨Elkies28.K28Z029.datum007.prime⟩
noncomputable def split : SplitData 972091 where
  t0 := Elkies28.K28Z029.datum007.translatedRoot
  t1 := Elkies28.K28Z029.datum008.translatedRoot
  t2 := Elkies28.K28Z029.datum009.translatedRoot
  exponent := Elkies28.K28Z029.datum007.exponent
  root0 := Elkies28.K28Z029.datum007.root
  root1 := Elkies28.K28Z029.datum008.root
  root2 := Elkies28.K28Z029.datum009.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146404)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76424, by decide⟩ ⟨76425, by decide⟩ ⟨76426, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146404) = [(76424, 2), (76425, 2), (76426, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum007 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum008 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum009 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum007 (mem382 Elkies28.K28Z029.datum007 hm0) ⟨76424, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum008 (mem382 Elkies28.K28Z029.datum008 hm1) ⟨76425, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum009 (mem382 Elkies28.K28Z029.datum009 hm2) ⟨76426, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146404

namespace Row146405
local instance : Fact (Nat.Prime 972313) := ⟨Elkies28.K28Z029.datum022.prime⟩
noncomputable def split : SplitData 972313 where
  t0 := Elkies28.K28Z029.datum022.translatedRoot
  t1 := Elkies28.K28Z029.datum023.translatedRoot
  t2 := Elkies28.K28Z029.datum024.translatedRoot
  exponent := Elkies28.K28Z029.datum022.exponent
  root0 := Elkies28.K28Z029.datum022.root
  root1 := Elkies28.K28Z029.datum023.root
  root2 := Elkies28.K28Z029.datum024.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146405)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76439, by decide⟩ ⟨76440, by decide⟩ ⟨76441, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146405) = [(76439, 2), (76440, 2), (76441, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum022 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum023 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum024 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum022 (mem382 Elkies28.K28Z029.datum022 hm0) ⟨76439, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum023 (mem382 Elkies28.K28Z029.datum023 hm1) ⟨76440, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum024 (mem382 Elkies28.K28Z029.datum024 hm2) ⟨76441, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146405

namespace Row146406
local instance : Fact (Nat.Prime 972329) := ⟨Elkies28.K28Z029.datum026.prime⟩
noncomputable def split : SplitData 972329 where
  t0 := Elkies28.K28Z029.datum026.translatedRoot
  t1 := Elkies28.K28Z029.datum027.translatedRoot
  t2 := Elkies28.K28Z029.datum028.translatedRoot
  exponent := Elkies28.K28Z029.datum026.exponent
  root0 := Elkies28.K28Z029.datum026.root
  root1 := Elkies28.K28Z029.datum027.root
  root2 := Elkies28.K28Z029.datum028.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146406)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76443, by decide⟩ ⟨76444, by decide⟩ ⟨76445, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146406) = [(76443, 2), (76444, 2), (76445, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum026 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum027 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum028 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum026 (mem382 Elkies28.K28Z029.datum026 hm0) ⟨76443, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum027 (mem382 Elkies28.K28Z029.datum027 hm1) ⟨76444, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum028 (mem382 Elkies28.K28Z029.datum028 hm2) ⟨76445, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146406

namespace Row146407
local instance : Fact (Nat.Prime 972407) := ⟨Elkies28.K28Z029.datum034.prime⟩
noncomputable def split : SplitData 972407 where
  t0 := Elkies28.K28Z029.datum034.translatedRoot
  t1 := Elkies28.K28Z029.datum035.translatedRoot
  t2 := Elkies28.K28Z029.datum036.translatedRoot
  exponent := Elkies28.K28Z029.datum034.exponent
  root0 := Elkies28.K28Z029.datum034.root
  root1 := Elkies28.K28Z029.datum035.root
  root2 := Elkies28.K28Z029.datum036.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146407)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76451, by decide⟩ ⟨76452, by decide⟩ ⟨76453, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146407) = [(76451, 2), (76452, 2), (76453, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum034 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum035 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum036 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum034 (mem382 Elkies28.K28Z029.datum034 hm0) ⟨76451, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum035 (mem382 Elkies28.K28Z029.datum035 hm1) ⟨76452, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum036 (mem382 Elkies28.K28Z029.datum036 hm2) ⟨76453, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146407

namespace Row146408
local instance : Fact (Nat.Prime 972409) := ⟨Elkies28.K28Z029.datum037.prime⟩
noncomputable def split : SplitData 972409 where
  t0 := Elkies28.K28Z029.datum037.translatedRoot
  t1 := Elkies28.K28Z029.datum038.translatedRoot
  t2 := Elkies28.K28Z029.datum039.translatedRoot
  exponent := Elkies28.K28Z029.datum037.exponent
  root0 := Elkies28.K28Z029.datum037.root
  root1 := Elkies28.K28Z029.datum038.root
  root2 := Elkies28.K28Z029.datum039.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146408)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76454, by decide⟩ ⟨76455, by decide⟩ ⟨76456, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146408) = [(76454, 2), (76455, 2), (76456, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum037 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum038 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum039 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum037 (mem382 Elkies28.K28Z029.datum037 hm0) ⟨76454, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum038 (mem382 Elkies28.K28Z029.datum038 hm1) ⟨76455, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum039 (mem382 Elkies28.K28Z029.datum039 hm2) ⟨76456, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146408

namespace Row146409
local instance : Fact (Nat.Prime 972577) := ⟨Elkies28.K28Z029.datum046.prime⟩
noncomputable def split : SplitData 972577 where
  t0 := Elkies28.K28Z029.datum046.translatedRoot
  t1 := Elkies28.K28Z029.datum047.translatedRoot
  t2 := Elkies28.K28Z029.datum048.translatedRoot
  exponent := Elkies28.K28Z029.datum046.exponent
  root0 := Elkies28.K28Z029.datum046.root
  root1 := Elkies28.K28Z029.datum047.root
  root2 := Elkies28.K28Z029.datum048.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146409)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76463, by decide⟩ ⟨76464, by decide⟩ ⟨76465, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146409) = [(76463, 2), (76464, 2), (76465, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum046 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum047 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum048 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum046 (mem382 Elkies28.K28Z029.datum046 hm0) ⟨76463, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum047 (mem382 Elkies28.K28Z029.datum047 hm1) ⟨76464, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum048 (mem382 Elkies28.K28Z029.datum048 hm2) ⟨76465, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146409

namespace Row146410
local instance : Fact (Nat.Prime 972581) := ⟨Elkies28.K28Z029.datum049.prime⟩
noncomputable def split : SplitData 972581 where
  t0 := Elkies28.K28Z029.datum049.translatedRoot
  t1 := Elkies28.K28Z029.datum050.translatedRoot
  t2 := Elkies28.K28Z029.datum051.translatedRoot
  exponent := Elkies28.K28Z029.datum049.exponent
  root0 := Elkies28.K28Z029.datum049.root
  root1 := Elkies28.K28Z029.datum050.root
  root2 := Elkies28.K28Z029.datum051.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146410)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76466, by decide⟩ ⟨76467, by decide⟩ ⟨76468, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146410) = [(76466, 2), (76467, 2), (76468, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum049 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum050 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum051 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum049 (mem382 Elkies28.K28Z029.datum049 hm0) ⟨76466, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum050 (mem382 Elkies28.K28Z029.datum050 hm1) ⟨76467, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum051 (mem382 Elkies28.K28Z029.datum051 hm2) ⟨76468, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146410

namespace Row146411
local instance : Fact (Nat.Prime 972623) := ⟨Elkies28.K28Z029.datum054.prime⟩
noncomputable def split : SplitData 972623 where
  t0 := Elkies28.K28Z029.datum054.translatedRoot
  t1 := Elkies28.K28Z029.datum055.translatedRoot
  t2 := Elkies28.K28Z029.datum056.translatedRoot
  exponent := Elkies28.K28Z029.datum054.exponent
  root0 := Elkies28.K28Z029.datum054.root
  root1 := Elkies28.K28Z029.datum055.root
  root2 := Elkies28.K28Z029.datum056.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146411)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76471, by decide⟩ ⟨76472, by decide⟩ ⟨76473, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146411) = [(76471, 2), (76472, 2), (76473, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum054 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum055 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum056 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum054 (mem382 Elkies28.K28Z029.datum054 hm0) ⟨76471, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum055 (mem382 Elkies28.K28Z029.datum055 hm1) ⟨76472, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum056 (mem382 Elkies28.K28Z029.datum056 hm2) ⟨76473, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146411

namespace Row146412
local instance : Fact (Nat.Prime 972649) := ⟨Elkies28.K28Z029.datum058.prime⟩
noncomputable def split : SplitData 972649 where
  t0 := Elkies28.K28Z029.datum058.translatedRoot
  t1 := Elkies28.K28Z029.datum059.translatedRoot
  t2 := Elkies28.K28Z029.datum060.translatedRoot
  exponent := Elkies28.K28Z029.datum058.exponent
  root0 := Elkies28.K28Z029.datum058.root
  root1 := Elkies28.K28Z029.datum059.root
  root2 := Elkies28.K28Z029.datum060.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146412)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76475, by decide⟩ ⟨76476, by decide⟩ ⟨76477, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146412) = [(76475, 2), (76476, 2), (76477, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum058 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum059 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum060 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum058 (mem382 Elkies28.K28Z029.datum058 hm0) ⟨76475, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum059 (mem382 Elkies28.K28Z029.datum059 hm1) ⟨76476, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum060 (mem382 Elkies28.K28Z029.datum060 hm2) ⟨76477, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146412

namespace Row146413
local instance : Fact (Nat.Prime 972827) := ⟨Elkies28.K28Z029.datum067.prime⟩
noncomputable def split : SplitData 972827 where
  t0 := Elkies28.K28Z029.datum067.translatedRoot
  t1 := Elkies28.K28Z029.datum068.translatedRoot
  t2 := Elkies28.K28Z029.datum069.translatedRoot
  exponent := Elkies28.K28Z029.datum067.exponent
  root0 := Elkies28.K28Z029.datum067.root
  root1 := Elkies28.K28Z029.datum068.root
  root2 := Elkies28.K28Z029.datum069.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146413)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76484, by decide⟩ ⟨76485, by decide⟩ ⟨76486, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146413) = [(76484, 2), (76485, 2), (76486, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum067 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum068 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum069 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum067 (mem382 Elkies28.K28Z029.datum067 hm0) ⟨76484, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum068 (mem382 Elkies28.K28Z029.datum068 hm1) ⟨76485, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum069 (mem382 Elkies28.K28Z029.datum069 hm2) ⟨76486, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146413

namespace Row146414
local instance : Fact (Nat.Prime 972899) := ⟨Elkies28.K28Z029.datum071.prime⟩
noncomputable def split : SplitData 972899 where
  t0 := Elkies28.K28Z029.datum071.translatedRoot
  t1 := Elkies28.K28Z029.datum072.translatedRoot
  t2 := Elkies28.K28Z029.datum073.translatedRoot
  exponent := Elkies28.K28Z029.datum071.exponent
  root0 := Elkies28.K28Z029.datum071.root
  root1 := Elkies28.K28Z029.datum072.root
  root2 := Elkies28.K28Z029.datum073.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146414)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76488, by decide⟩ ⟨76489, by decide⟩ ⟨76490, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146414) = [(76488, 2), (76489, 2), (76490, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum071 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum072 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum073 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum071 (mem382 Elkies28.K28Z029.datum071 hm0) ⟨76488, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum072 (mem382 Elkies28.K28Z029.datum072 hm1) ⟨76489, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum073 (mem382 Elkies28.K28Z029.datum073 hm2) ⟨76490, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146414

namespace Row146415
local instance : Fact (Nat.Prime 972991) := ⟨Elkies28.K28Z029.datum078.prime⟩
noncomputable def split : SplitData 972991 where
  t0 := Elkies28.K28Z029.datum078.translatedRoot
  t1 := Elkies28.K28Z029.datum079.translatedRoot
  t2 := Elkies28.K28Z029.datum080.translatedRoot
  exponent := Elkies28.K28Z029.datum078.exponent
  root0 := Elkies28.K28Z029.datum078.root
  root1 := Elkies28.K28Z029.datum079.root
  root2 := Elkies28.K28Z029.datum080.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146415)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76495, by decide⟩ ⟨76496, by decide⟩ ⟨76497, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146415) = [(76495, 2), (76496, 2), (76497, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum078 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum079 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum080 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum078 (mem382 Elkies28.K28Z029.datum078 hm0) ⟨76495, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum079 (mem382 Elkies28.K28Z029.datum079 hm1) ⟨76496, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum080 (mem382 Elkies28.K28Z029.datum080 hm2) ⟨76497, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146415

namespace Row146416
local instance : Fact (Nat.Prime 973033) := ⟨Elkies28.K28Z029.datum082.prime⟩
noncomputable def split : SplitData 973033 where
  t0 := Elkies28.K28Z029.datum082.translatedRoot
  t1 := Elkies28.K28Z029.datum083.translatedRoot
  t2 := Elkies28.K28Z029.datum084.translatedRoot
  exponent := Elkies28.K28Z029.datum082.exponent
  root0 := Elkies28.K28Z029.datum082.root
  root1 := Elkies28.K28Z029.datum083.root
  root2 := Elkies28.K28Z029.datum084.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146416)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76499, by decide⟩ ⟨76500, by decide⟩ ⟨76501, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146416) = [(76499, 2), (76500, 2), (76501, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum082 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum083 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum084 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum082 (mem382 Elkies28.K28Z029.datum082 hm0) ⟨76499, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum083 (mem382 Elkies28.K28Z029.datum083 hm1) ⟨76500, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum084 (mem382 Elkies28.K28Z029.datum084 hm2) ⟨76501, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146416

namespace Row146417
local instance : Fact (Nat.Prime 973057) := ⟨Elkies28.K28Z029.datum085.prime⟩
noncomputable def split : SplitData 973057 where
  t0 := Elkies28.K28Z029.datum085.translatedRoot
  t1 := Elkies28.K28Z029.datum086.translatedRoot
  t2 := Elkies28.K28Z029.datum087.translatedRoot
  exponent := Elkies28.K28Z029.datum085.exponent
  root0 := Elkies28.K28Z029.datum085.root
  root1 := Elkies28.K28Z029.datum086.root
  root2 := Elkies28.K28Z029.datum087.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146417)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76502, by decide⟩ ⟨76503, by decide⟩ ⟨76504, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146417) = [(76502, 2), (76503, 2), (76504, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum085 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum086 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum087 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum085 (mem382 Elkies28.K28Z029.datum085 hm0) ⟨76502, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum086 (mem382 Elkies28.K28Z029.datum086 hm1) ⟨76503, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum087 (mem382 Elkies28.K28Z029.datum087 hm2) ⟨76504, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146417

namespace Row146418
local instance : Fact (Nat.Prime 973067) := ⟨Elkies28.K28Z029.datum088.prime⟩
noncomputable def split : SplitData 973067 where
  t0 := Elkies28.K28Z029.datum088.translatedRoot
  t1 := Elkies28.K28Z029.datum089.translatedRoot
  t2 := Elkies28.K28Z029.datum090.translatedRoot
  exponent := Elkies28.K28Z029.datum088.exponent
  root0 := Elkies28.K28Z029.datum088.root
  root1 := Elkies28.K28Z029.datum089.root
  root2 := Elkies28.K28Z029.datum090.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146418)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76505, by decide⟩ ⟨76506, by decide⟩ ⟨76507, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146418) = [(76505, 2), (76506, 2), (76507, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum088 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum089 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum090 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum088 (mem382 Elkies28.K28Z029.datum088 hm0) ⟨76505, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum089 (mem382 Elkies28.K28Z029.datum089 hm1) ⟨76506, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum090 (mem382 Elkies28.K28Z029.datum090 hm2) ⟨76507, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146418

namespace Row146419
local instance : Fact (Nat.Prime 973069) := ⟨Elkies28.K28Z029.datum091.prime⟩
noncomputable def split : SplitData 973069 where
  t0 := Elkies28.K28Z029.datum091.translatedRoot
  t1 := Elkies28.K28Z029.datum092.translatedRoot
  t2 := Elkies28.K28Z029.datum093.translatedRoot
  exponent := Elkies28.K28Z029.datum091.exponent
  root0 := Elkies28.K28Z029.datum091.root
  root1 := Elkies28.K28Z029.datum092.root
  root2 := Elkies28.K28Z029.datum093.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146419)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76508, by decide⟩ ⟨76509, by decide⟩ ⟨76510, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146419) = [(76508, 2), (76509, 2), (76510, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum091 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum092 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum093 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum091 (mem382 Elkies28.K28Z029.datum091 hm0) ⟨76508, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum092 (mem382 Elkies28.K28Z029.datum092 hm1) ⟨76509, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum093 (mem382 Elkies28.K28Z029.datum093 hm2) ⟨76510, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146419

namespace Row146420
local instance : Fact (Nat.Prime 973439) := ⟨Elkies28.K28Z029.datum110.prime⟩
noncomputable def split : SplitData 973439 where
  t0 := Elkies28.K28Z029.datum110.translatedRoot
  t1 := Elkies28.K28Z029.datum111.translatedRoot
  t2 := Elkies28.K28Z029.datum112.translatedRoot
  exponent := Elkies28.K28Z029.datum110.exponent
  root0 := Elkies28.K28Z029.datum110.root
  root1 := Elkies28.K28Z029.datum111.root
  root2 := Elkies28.K28Z029.datum112.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146420)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76527, by decide⟩ ⟨76528, by decide⟩ ⟨76529, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146420) = [(76527, 2), (76528, 2), (76529, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum110 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum111 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum112 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum110 (mem382 Elkies28.K28Z029.datum110 hm0) ⟨76527, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum111 (mem382 Elkies28.K28Z029.datum111 hm1) ⟨76528, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum112 (mem382 Elkies28.K28Z029.datum112 hm2) ⟨76529, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146420

namespace Row146421
local instance : Fact (Nat.Prime 973459) := ⟨Elkies28.K28Z029.datum113.prime⟩
noncomputable def split : SplitData 973459 where
  t0 := Elkies28.K28Z029.datum113.translatedRoot
  t1 := Elkies28.K28Z029.datum114.translatedRoot
  t2 := Elkies28.K28Z029.datum115.translatedRoot
  exponent := Elkies28.K28Z029.datum113.exponent
  root0 := Elkies28.K28Z029.datum113.root
  root1 := Elkies28.K28Z029.datum114.root
  root2 := Elkies28.K28Z029.datum115.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146421)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76530, by decide⟩ ⟨76531, by decide⟩ ⟨76532, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146421) = [(76530, 2), (76531, 2), (76532, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum113 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum114 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum115 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum113 (mem382 Elkies28.K28Z029.datum113 hm0) ⟨76530, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum114 (mem382 Elkies28.K28Z029.datum114 hm1) ⟨76531, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum115 (mem382 Elkies28.K28Z029.datum115 hm2) ⟨76532, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146421

namespace Row146422
local instance : Fact (Nat.Prime 973529) := ⟨Elkies28.K28Z029.datum118.prime⟩
noncomputable def split : SplitData 973529 where
  t0 := Elkies28.K28Z029.datum118.translatedRoot
  t1 := Elkies28.K28Z029.datum119.translatedRoot
  t2 := Elkies28.K28Z029.datum120.translatedRoot
  exponent := Elkies28.K28Z029.datum118.exponent
  root0 := Elkies28.K28Z029.datum118.root
  root1 := Elkies28.K28Z029.datum119.root
  root2 := Elkies28.K28Z029.datum120.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146422)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76535, by decide⟩ ⟨76536, by decide⟩ ⟨76537, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146422) = [(76535, 2), (76536, 2), (76537, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum118 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum119 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum120 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum118 (mem382 Elkies28.K28Z029.datum118 hm0) ⟨76535, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum119 (mem382 Elkies28.K28Z029.datum119 hm1) ⟨76536, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum120 (mem382 Elkies28.K28Z029.datum120 hm2) ⟨76537, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146422

namespace Row146423
local instance : Fact (Nat.Prime 973537) := ⟨Elkies28.K28Z029.datum121.prime⟩
noncomputable def split : SplitData 973537 where
  t0 := Elkies28.K28Z029.datum121.translatedRoot
  t1 := Elkies28.K28Z029.datum122.translatedRoot
  t2 := Elkies28.K28Z029.datum123.translatedRoot
  exponent := Elkies28.K28Z029.datum121.exponent
  root0 := Elkies28.K28Z029.datum121.root
  root1 := Elkies28.K28Z029.datum122.root
  root2 := Elkies28.K28Z029.datum123.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146423)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76538, by decide⟩ ⟨76539, by decide⟩ ⟨76540, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146423) = [(76538, 2), (76539, 2), (76540, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum121 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum122 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum123 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum121 (mem382 Elkies28.K28Z029.datum121 hm0) ⟨76538, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum122 (mem382 Elkies28.K28Z029.datum122 hm1) ⟨76539, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum123 (mem382 Elkies28.K28Z029.datum123 hm2) ⟨76540, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146423

namespace Row146424
local instance : Fact (Nat.Prime 973657) := ⟨Elkies28.K28Z029.datum128.prime⟩
noncomputable def split : SplitData 973657 where
  t0 := Elkies28.K28Z029.datum128.translatedRoot
  t1 := Elkies28.K28Z029.datum129.translatedRoot
  t2 := Elkies28.K28Z029.datum130.translatedRoot
  exponent := Elkies28.K28Z029.datum128.exponent
  root0 := Elkies28.K28Z029.datum128.root
  root1 := Elkies28.K28Z029.datum129.root
  root2 := Elkies28.K28Z029.datum130.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146424)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76545, by decide⟩ ⟨76546, by decide⟩ ⟨76547, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146424) = [(76545, 2), (76546, 2), (76547, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum128 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum129 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum130 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum128 (mem382 Elkies28.K28Z029.datum128 hm0) ⟨76545, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum129 (mem382 Elkies28.K28Z029.datum129 hm1) ⟨76546, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum130 (mem382 Elkies28.K28Z029.datum130 hm2) ⟨76547, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146424

namespace Row146425
local instance : Fact (Nat.Prime 973727) := ⟨Elkies28.K28Z029.datum133.prime⟩
noncomputable def split : SplitData 973727 where
  t0 := Elkies28.K28Z029.datum133.translatedRoot
  t1 := Elkies28.K28Z029.datum134.translatedRoot
  t2 := Elkies28.K28Z029.datum135.translatedRoot
  exponent := Elkies28.K28Z029.datum133.exponent
  root0 := Elkies28.K28Z029.datum133.root
  root1 := Elkies28.K28Z029.datum134.root
  root2 := Elkies28.K28Z029.datum135.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146425)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76550, by decide⟩ ⟨76551, by decide⟩ ⟨76552, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146425) = [(76550, 2), (76551, 2), (76552, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum133 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum134 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum135 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum133 (mem382 Elkies28.K28Z029.datum133 hm0) ⟨76550, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum134 (mem382 Elkies28.K28Z029.datum134 hm1) ⟨76551, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum135 (mem382 Elkies28.K28Z029.datum135 hm2) ⟨76552, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146425

namespace Row146426
local instance : Fact (Nat.Prime 973757) := ⟨Elkies28.K28Z029.datum136.prime⟩
noncomputable def split : SplitData 973757 where
  t0 := Elkies28.K28Z029.datum136.translatedRoot
  t1 := Elkies28.K28Z029.datum137.translatedRoot
  t2 := Elkies28.K28Z029.datum138.translatedRoot
  exponent := Elkies28.K28Z029.datum136.exponent
  root0 := Elkies28.K28Z029.datum136.root
  root1 := Elkies28.K28Z029.datum137.root
  root2 := Elkies28.K28Z029.datum138.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146426)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76553, by decide⟩ ⟨76554, by decide⟩ ⟨76555, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146426) = [(76553, 2), (76554, 2), (76555, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum136 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum137 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum138 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum136 (mem382 Elkies28.K28Z029.datum136 hm0) ⟨76553, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum137 (mem382 Elkies28.K28Z029.datum137 hm1) ⟨76554, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum138 (mem382 Elkies28.K28Z029.datum138 hm2) ⟨76555, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146426

namespace Row146427
local instance : Fact (Nat.Prime 973837) := ⟨Elkies28.K28Z029.datum142.prime⟩
noncomputable def split : SplitData 973837 where
  t0 := Elkies28.K28Z029.datum142.translatedRoot
  t1 := Elkies28.K28Z029.datum143.translatedRoot
  t2 := Elkies28.K28Z029.datum144.translatedRoot
  exponent := Elkies28.K28Z029.datum142.exponent
  root0 := Elkies28.K28Z029.datum142.root
  root1 := Elkies28.K28Z029.datum143.root
  root2 := Elkies28.K28Z029.datum144.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146427)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76559, by decide⟩ ⟨76560, by decide⟩ ⟨76561, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146427) = [(76559, 2), (76560, 2), (76561, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum142 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum143 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum144 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum142 (mem382 Elkies28.K28Z029.datum142 hm0) ⟨76559, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum143 (mem382 Elkies28.K28Z029.datum143 hm1) ⟨76560, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum144 (mem382 Elkies28.K28Z029.datum144 hm2) ⟨76561, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146427

namespace Row146428
local instance : Fact (Nat.Prime 973853) := ⟨Elkies28.K28Z029.datum145.prime⟩
noncomputable def split : SplitData 973853 where
  t0 := Elkies28.K28Z029.datum145.translatedRoot
  t1 := Elkies28.K28Z029.datum146.translatedRoot
  t2 := Elkies28.K28Z029.datum147.translatedRoot
  exponent := Elkies28.K28Z029.datum145.exponent
  root0 := Elkies28.K28Z029.datum145.root
  root1 := Elkies28.K28Z029.datum146.root
  root2 := Elkies28.K28Z029.datum147.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146428)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76562, by decide⟩ ⟨76563, by decide⟩ ⟨76564, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146428) = [(76562, 2), (76563, 2), (76564, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum145 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum146 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum147 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum145 (mem382 Elkies28.K28Z029.datum145 hm0) ⟨76562, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum146 (mem382 Elkies28.K28Z029.datum146 hm1) ⟨76563, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum147 (mem382 Elkies28.K28Z029.datum147 hm2) ⟨76564, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146428

namespace Row146429
local instance : Fact (Nat.Prime 974009) := ⟨Elkies28.K28Z029.datum151.prime⟩
noncomputable def split : SplitData 974009 where
  t0 := Elkies28.K28Z029.datum151.translatedRoot
  t1 := Elkies28.K28Z029.datum152.translatedRoot
  t2 := Elkies28.K28Z029.datum153.translatedRoot
  exponent := Elkies28.K28Z029.datum151.exponent
  root0 := Elkies28.K28Z029.datum151.root
  root1 := Elkies28.K28Z029.datum152.root
  root2 := Elkies28.K28Z029.datum153.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146429)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76568, by decide⟩ ⟨76569, by decide⟩ ⟨76570, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146429) = [(76568, 2), (76569, 2), (76570, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum151 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum152 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum153 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum151 (mem382 Elkies28.K28Z029.datum151 hm0) ⟨76568, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum152 (mem382 Elkies28.K28Z029.datum152 hm1) ⟨76569, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum153 (mem382 Elkies28.K28Z029.datum153 hm2) ⟨76570, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146429

namespace Row146430
local instance : Fact (Nat.Prime 974033) := ⟨Elkies28.K28Z029.datum154.prime⟩
noncomputable def split : SplitData 974033 where
  t0 := Elkies28.K28Z029.datum154.translatedRoot
  t1 := Elkies28.K28Z029.datum155.translatedRoot
  t2 := Elkies28.K28Z029.datum156.translatedRoot
  exponent := Elkies28.K28Z029.datum154.exponent
  root0 := Elkies28.K28Z029.datum154.root
  root1 := Elkies28.K28Z029.datum155.root
  root2 := Elkies28.K28Z029.datum156.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146430)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76571, by decide⟩ ⟨76572, by decide⟩ ⟨76573, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146430) = [(76571, 2), (76572, 2), (76573, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum154 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum155 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum156 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum154 (mem382 Elkies28.K28Z029.datum154 hm0) ⟨76571, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum155 (mem382 Elkies28.K28Z029.datum155 hm1) ⟨76572, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum156 (mem382 Elkies28.K28Z029.datum156 hm2) ⟨76573, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146430

namespace Row146431
local instance : Fact (Nat.Prime 974041) := ⟨Elkies28.K28Z029.datum157.prime⟩
noncomputable def split : SplitData 974041 where
  t0 := Elkies28.K28Z029.datum157.translatedRoot
  t1 := Elkies28.K28Z029.datum158.translatedRoot
  t2 := Elkies28.K28Z029.datum159.translatedRoot
  exponent := Elkies28.K28Z029.datum157.exponent
  root0 := Elkies28.K28Z029.datum157.root
  root1 := Elkies28.K28Z029.datum158.root
  root2 := Elkies28.K28Z029.datum159.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146431)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76574, by decide⟩ ⟨76575, by decide⟩ ⟨76576, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146431) = [(76574, 2), (76575, 2), (76576, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum157 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum158 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum159 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum157 (mem382 Elkies28.K28Z029.datum157 hm0) ⟨76574, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum158 (mem382 Elkies28.K28Z029.datum158 hm1) ⟨76575, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum159 (mem382 Elkies28.K28Z029.datum159 hm2) ⟨76576, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146431

namespace Row146432
local instance : Fact (Nat.Prime 974273) := ⟨Elkies28.K28Z029.datum172.prime⟩
noncomputable def split : SplitData 974273 where
  t0 := Elkies28.K28Z029.datum172.translatedRoot
  t1 := Elkies28.K28Z029.datum173.translatedRoot
  t2 := Elkies28.K28Z029.datum174.translatedRoot
  exponent := Elkies28.K28Z029.datum172.exponent
  root0 := Elkies28.K28Z029.datum172.root
  root1 := Elkies28.K28Z029.datum173.root
  root2 := Elkies28.K28Z029.datum174.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146432)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76589, by decide⟩ ⟨76590, by decide⟩ ⟨76591, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146432) = [(76589, 2), (76590, 2), (76591, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum172 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum173 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum174 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum172 (mem382 Elkies28.K28Z029.datum172 hm0) ⟨76589, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum173 (mem382 Elkies28.K28Z029.datum173 hm1) ⟨76590, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum174 (mem382 Elkies28.K28Z029.datum174 hm2) ⟨76591, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146432

namespace Row146433
local instance : Fact (Nat.Prime 974329) := ⟨Elkies28.K28Z029.datum177.prime⟩
noncomputable def split : SplitData 974329 where
  t0 := Elkies28.K28Z029.datum177.translatedRoot
  t1 := Elkies28.K28Z029.datum178.translatedRoot
  t2 := Elkies28.K28Z029.datum179.translatedRoot
  exponent := Elkies28.K28Z029.datum177.exponent
  root0 := Elkies28.K28Z029.datum177.root
  root1 := Elkies28.K28Z029.datum178.root
  root2 := Elkies28.K28Z029.datum179.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146433)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76594, by decide⟩ ⟨76595, by decide⟩ ⟨76596, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146433) = [(76594, 2), (76595, 2), (76596, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum177 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum178 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum179 ∈ Elkies28.K28C382.rawData := by simp [Elkies28.K28C382.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum177 (mem382 Elkies28.K28Z029.datum177 hm0) ⟨76594, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum178 (mem382 Elkies28.K28Z029.datum178 hm1) ⟨76595, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum179 (mem382 Elkies28.K28Z029.datum179 hm2) ⟨76596, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146433

namespace Row146434
local instance : Fact (Nat.Prime 974531) := ⟨Elkies28.K28Z029.datum187.prime⟩
noncomputable def split : SplitData 974531 where
  t0 := Elkies28.K28Z029.datum187.translatedRoot
  t1 := Elkies28.K28Z029.datum188.translatedRoot
  t2 := Elkies28.K28Z029.datum189.translatedRoot
  exponent := Elkies28.K28Z029.datum187.exponent
  root0 := Elkies28.K28Z029.datum187.root
  root1 := Elkies28.K28Z029.datum188.root
  root2 := Elkies28.K28Z029.datum189.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146434)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76604, by decide⟩ ⟨76605, by decide⟩ ⟨76606, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146434) = [(76604, 2), (76605, 2), (76606, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum187 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum188 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum189 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum187 (mem383 Elkies28.K28Z029.datum187 hm0) ⟨76604, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum188 (mem383 Elkies28.K28Z029.datum188 hm1) ⟨76605, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum189 (mem383 Elkies28.K28Z029.datum189 hm2) ⟨76606, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146434

namespace Row146435
local instance : Fact (Nat.Prime 974539) := ⟨Elkies28.K28Z029.datum191.prime⟩
noncomputable def split : SplitData 974539 where
  t0 := Elkies28.K28Z029.datum191.translatedRoot
  t1 := Elkies28.K28Z029.datum192.translatedRoot
  t2 := Elkies28.K28Z029.datum193.translatedRoot
  exponent := Elkies28.K28Z029.datum191.exponent
  root0 := Elkies28.K28Z029.datum191.root
  root1 := Elkies28.K28Z029.datum192.root
  root2 := Elkies28.K28Z029.datum193.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146435)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76608, by decide⟩ ⟨76609, by decide⟩ ⟨76610, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146435) = [(76608, 2), (76609, 2), (76610, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum191 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum192 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum193 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum191 (mem383 Elkies28.K28Z029.datum191 hm0) ⟨76608, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum192 (mem383 Elkies28.K28Z029.datum192 hm1) ⟨76609, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum193 (mem383 Elkies28.K28Z029.datum193 hm2) ⟨76610, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146435

namespace Row146436
local instance : Fact (Nat.Prime 974707) := ⟨Elkies28.K28Z029.datum201.prime⟩
noncomputable def split : SplitData 974707 where
  t0 := Elkies28.K28Z029.datum201.translatedRoot
  t1 := Elkies28.K28Z029.datum202.translatedRoot
  t2 := Elkies28.K28Z029.datum203.translatedRoot
  exponent := Elkies28.K28Z029.datum201.exponent
  root0 := Elkies28.K28Z029.datum201.root
  root1 := Elkies28.K28Z029.datum202.root
  root2 := Elkies28.K28Z029.datum203.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146436)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76618, by decide⟩ ⟨76619, by decide⟩ ⟨76620, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146436) = [(76618, 2), (76619, 2), (76620, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum201 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum202 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum203 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum201 (mem383 Elkies28.K28Z029.datum201 hm0) ⟨76618, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum202 (mem383 Elkies28.K28Z029.datum202 hm1) ⟨76619, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum203 (mem383 Elkies28.K28Z029.datum203 hm2) ⟨76620, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146436

namespace Row146437
local instance : Fact (Nat.Prime 974749) := ⟨Elkies28.K28Z029.datum206.prime⟩
noncomputable def split : SplitData 974749 where
  t0 := Elkies28.K28Z029.datum206.translatedRoot
  t1 := Elkies28.K28Z029.datum207.translatedRoot
  t2 := Elkies28.K28Z029.datum208.translatedRoot
  exponent := Elkies28.K28Z029.datum206.exponent
  root0 := Elkies28.K28Z029.datum206.root
  root1 := Elkies28.K28Z029.datum207.root
  root2 := Elkies28.K28Z029.datum208.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146437)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76623, by decide⟩ ⟨76624, by decide⟩ ⟨76625, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146437) = [(76623, 2), (76624, 2), (76625, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum206 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum207 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum208 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum206 (mem383 Elkies28.K28Z029.datum206 hm0) ⟨76623, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum207 (mem383 Elkies28.K28Z029.datum207 hm1) ⟨76624, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum208 (mem383 Elkies28.K28Z029.datum208 hm2) ⟨76625, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146437

namespace Row146438
local instance : Fact (Nat.Prime 974923) := ⟨Elkies28.K28Z029.datum213.prime⟩
noncomputable def split : SplitData 974923 where
  t0 := Elkies28.K28Z029.datum213.translatedRoot
  t1 := Elkies28.K28Z029.datum214.translatedRoot
  t2 := Elkies28.K28Z029.datum215.translatedRoot
  exponent := Elkies28.K28Z029.datum213.exponent
  root0 := Elkies28.K28Z029.datum213.root
  root1 := Elkies28.K28Z029.datum214.root
  root2 := Elkies28.K28Z029.datum215.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146438)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76630, by decide⟩ ⟨76631, by decide⟩ ⟨76632, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146438) = [(76630, 2), (76631, 2), (76632, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum213 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum214 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum215 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum213 (mem383 Elkies28.K28Z029.datum213 hm0) ⟨76630, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum214 (mem383 Elkies28.K28Z029.datum214 hm1) ⟨76631, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum215 (mem383 Elkies28.K28Z029.datum215 hm2) ⟨76632, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146438

namespace Row146439
local instance : Fact (Nat.Prime 974977) := ⟨Elkies28.K28Z029.datum218.prime⟩
noncomputable def split : SplitData 974977 where
  t0 := Elkies28.K28Z029.datum218.translatedRoot
  t1 := Elkies28.K28Z029.datum219.translatedRoot
  t2 := Elkies28.K28Z029.datum220.translatedRoot
  exponent := Elkies28.K28Z029.datum218.exponent
  root0 := Elkies28.K28Z029.datum218.root
  root1 := Elkies28.K28Z029.datum219.root
  root2 := Elkies28.K28Z029.datum220.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146439)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76635, by decide⟩ ⟨76636, by decide⟩ ⟨76637, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146439) = [(76635, 2), (76636, 2), (76637, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum218 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum219 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum220 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum218 (mem383 Elkies28.K28Z029.datum218 hm0) ⟨76635, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum219 (mem383 Elkies28.K28Z029.datum219 hm1) ⟨76636, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum220 (mem383 Elkies28.K28Z029.datum220 hm2) ⟨76637, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146439

namespace Row146440
local instance : Fact (Nat.Prime 974999) := ⟨Elkies28.K28Z029.datum222.prime⟩
noncomputable def split : SplitData 974999 where
  t0 := Elkies28.K28Z029.datum222.translatedRoot
  t1 := Elkies28.K28Z029.datum223.translatedRoot
  t2 := Elkies28.K28Z029.datum224.translatedRoot
  exponent := Elkies28.K28Z029.datum222.exponent
  root0 := Elkies28.K28Z029.datum222.root
  root1 := Elkies28.K28Z029.datum223.root
  root2 := Elkies28.K28Z029.datum224.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146440)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76639, by decide⟩ ⟨76640, by decide⟩ ⟨76641, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146440) = [(76639, 2), (76640, 2), (76641, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum222 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum223 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum224 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum222 (mem383 Elkies28.K28Z029.datum222 hm0) ⟨76639, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum223 (mem383 Elkies28.K28Z029.datum223 hm1) ⟨76640, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum224 (mem383 Elkies28.K28Z029.datum224 hm2) ⟨76641, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146440

namespace Row146441
local instance : Fact (Nat.Prime 975151) := ⟨Elkies28.K28Z029.datum229.prime⟩
noncomputable def split : SplitData 975151 where
  t0 := Elkies28.K28Z029.datum229.translatedRoot
  t1 := Elkies28.K28Z029.datum230.translatedRoot
  t2 := Elkies28.K28Z029.datum231.translatedRoot
  exponent := Elkies28.K28Z029.datum229.exponent
  root0 := Elkies28.K28Z029.datum229.root
  root1 := Elkies28.K28Z029.datum230.root
  root2 := Elkies28.K28Z029.datum231.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146441)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76646, by decide⟩ ⟨76647, by decide⟩ ⟨76648, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146441) = [(76646, 2), (76647, 2), (76648, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum229 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum230 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum231 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum229 (mem383 Elkies28.K28Z029.datum229 hm0) ⟨76646, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum230 (mem383 Elkies28.K28Z029.datum230 hm1) ⟨76647, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum231 (mem383 Elkies28.K28Z029.datum231 hm2) ⟨76648, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146441

namespace Row146442
local instance : Fact (Nat.Prime 975199) := ⟨Elkies28.K28Z029.datum235.prime⟩
noncomputable def split : SplitData 975199 where
  t0 := Elkies28.K28Z029.datum235.translatedRoot
  t1 := Elkies28.K28Z029.datum236.translatedRoot
  t2 := Elkies28.K28Z029.datum237.translatedRoot
  exponent := Elkies28.K28Z029.datum235.exponent
  root0 := Elkies28.K28Z029.datum235.root
  root1 := Elkies28.K28Z029.datum236.root
  root2 := Elkies28.K28Z029.datum237.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146442)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76652, by decide⟩ ⟨76653, by decide⟩ ⟨76654, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146442) = [(76652, 2), (76653, 2), (76654, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum235 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum236 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum237 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum235 (mem383 Elkies28.K28Z029.datum235 hm0) ⟨76652, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum236 (mem383 Elkies28.K28Z029.datum236 hm1) ⟨76653, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum237 (mem383 Elkies28.K28Z029.datum237 hm2) ⟨76654, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146442

namespace Row146443
local instance : Fact (Nat.Prime 975287) := ⟨Elkies28.K28Z029.datum244.prime⟩
noncomputable def split : SplitData 975287 where
  t0 := Elkies28.K28Z029.datum244.translatedRoot
  t1 := Elkies28.K28Z029.datum245.translatedRoot
  t2 := Elkies28.K28Z029.datum246.translatedRoot
  exponent := Elkies28.K28Z029.datum244.exponent
  root0 := Elkies28.K28Z029.datum244.root
  root1 := Elkies28.K28Z029.datum245.root
  root2 := Elkies28.K28Z029.datum246.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146443)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76661, by decide⟩ ⟨76662, by decide⟩ ⟨76663, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146443) = [(76661, 2), (76662, 2), (76663, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum244 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum245 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum246 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum244 (mem383 Elkies28.K28Z029.datum244 hm0) ⟨76661, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum245 (mem383 Elkies28.K28Z029.datum245 hm1) ⟨76662, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum246 (mem383 Elkies28.K28Z029.datum246 hm2) ⟨76663, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146443

namespace Row146444
local instance : Fact (Nat.Prime 975493) := ⟨Elkies28.K28Z029.datum254.prime⟩
noncomputable def split : SplitData 975493 where
  t0 := Elkies28.K28Z029.datum254.translatedRoot
  t1 := Elkies28.K28Z029.datum255.translatedRoot
  t2 := Elkies28.K28Z029.datum256.translatedRoot
  exponent := Elkies28.K28Z029.datum254.exponent
  root0 := Elkies28.K28Z029.datum254.root
  root1 := Elkies28.K28Z029.datum255.root
  root2 := Elkies28.K28Z029.datum256.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146444)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76671, by decide⟩ ⟨76672, by decide⟩ ⟨76673, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146444) = [(76671, 2), (76672, 2), (76673, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum254 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum255 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum256 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum254 (mem383 Elkies28.K28Z029.datum254 hm0) ⟨76671, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum255 (mem383 Elkies28.K28Z029.datum255 hm1) ⟨76672, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum256 (mem383 Elkies28.K28Z029.datum256 hm2) ⟨76673, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146444

namespace Row146445
local instance : Fact (Nat.Prime 975581) := ⟨Elkies28.K28Z029.datum260.prime⟩
noncomputable def split : SplitData 975581 where
  t0 := Elkies28.K28Z029.datum260.translatedRoot
  t1 := Elkies28.K28Z029.datum261.translatedRoot
  t2 := Elkies28.K28Z029.datum262.translatedRoot
  exponent := Elkies28.K28Z029.datum260.exponent
  root0 := Elkies28.K28Z029.datum260.root
  root1 := Elkies28.K28Z029.datum261.root
  root2 := Elkies28.K28Z029.datum262.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146445)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76677, by decide⟩ ⟨76678, by decide⟩ ⟨76679, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146445) = [(76677, 2), (76678, 2), (76679, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum260 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum261 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum262 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum260 (mem383 Elkies28.K28Z029.datum260 hm0) ⟨76677, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum261 (mem383 Elkies28.K28Z029.datum261 hm1) ⟨76678, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum262 (mem383 Elkies28.K28Z029.datum262 hm2) ⟨76679, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146445

namespace Row146446
local instance : Fact (Nat.Prime 975671) := ⟨Elkies28.K28Z029.datum266.prime⟩
noncomputable def split : SplitData 975671 where
  t0 := Elkies28.K28Z029.datum266.translatedRoot
  t1 := Elkies28.K28Z029.datum267.translatedRoot
  t2 := Elkies28.K28Z029.datum268.translatedRoot
  exponent := Elkies28.K28Z029.datum266.exponent
  root0 := Elkies28.K28Z029.datum266.root
  root1 := Elkies28.K28Z029.datum267.root
  root2 := Elkies28.K28Z029.datum268.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146446)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76683, by decide⟩ ⟨76684, by decide⟩ ⟨76685, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146446) = [(76683, 2), (76684, 2), (76685, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum266 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum267 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum268 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum266 (mem383 Elkies28.K28Z029.datum266 hm0) ⟨76683, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum267 (mem383 Elkies28.K28Z029.datum267 hm1) ⟨76684, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum268 (mem383 Elkies28.K28Z029.datum268 hm2) ⟨76685, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146446

namespace Row146447
local instance : Fact (Nat.Prime 975797) := ⟨Elkies28.K28Z029.datum273.prime⟩
noncomputable def split : SplitData 975797 where
  t0 := Elkies28.K28Z029.datum273.translatedRoot
  t1 := Elkies28.K28Z029.datum274.translatedRoot
  t2 := Elkies28.K28Z029.datum275.translatedRoot
  exponent := Elkies28.K28Z029.datum273.exponent
  root0 := Elkies28.K28Z029.datum273.root
  root1 := Elkies28.K28Z029.datum274.root
  root2 := Elkies28.K28Z029.datum275.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146447)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76690, by decide⟩ ⟨76691, by decide⟩ ⟨76692, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146447) = [(76690, 2), (76691, 2), (76692, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum273 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum274 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum275 ∈ Elkies28.K28C383.rawData := by simp [Elkies28.K28C383.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum273 (mem383 Elkies28.K28Z029.datum273 hm0) ⟨76690, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum274 (mem383 Elkies28.K28Z029.datum274 hm1) ⟨76691, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum275 (mem383 Elkies28.K28Z029.datum275 hm2) ⟨76692, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146447

def part000 : List (Fin 149155) := [rowFin 146348, rowFin 146349, rowFin 146350, rowFin 146351, rowFin 146352, rowFin 146353, rowFin 146354, rowFin 146355, rowFin 146356, rowFin 146357]

def part001 : List (Fin 149155) := [rowFin 146358, rowFin 146359, rowFin 146360, rowFin 146361, rowFin 146362, rowFin 146363, rowFin 146364, rowFin 146365, rowFin 146366, rowFin 146367]

def part002 : List (Fin 149155) := [rowFin 146368, rowFin 146369, rowFin 146370, rowFin 146371, rowFin 146372, rowFin 146373, rowFin 146374, rowFin 146375, rowFin 146376, rowFin 146377]

def part003 : List (Fin 149155) := [rowFin 146378, rowFin 146379, rowFin 146380, rowFin 146381, rowFin 146382, rowFin 146383, rowFin 146384, rowFin 146385, rowFin 146386, rowFin 146387]

def part004 : List (Fin 149155) := [rowFin 146388, rowFin 146389, rowFin 146390, rowFin 146391, rowFin 146392, rowFin 146393, rowFin 146394, rowFin 146395, rowFin 146396, rowFin 146397]

def part005 : List (Fin 149155) := [rowFin 146398, rowFin 146399, rowFin 146400, rowFin 146401, rowFin 146402, rowFin 146403, rowFin 146404, rowFin 146405, rowFin 146406, rowFin 146407]

def part006 : List (Fin 149155) := [rowFin 146408, rowFin 146409, rowFin 146410, rowFin 146411, rowFin 146412, rowFin 146413, rowFin 146414, rowFin 146415, rowFin 146416, rowFin 146417]

def part007 : List (Fin 149155) := [rowFin 146418, rowFin 146419, rowFin 146420, rowFin 146421, rowFin 146422, rowFin 146423, rowFin 146424, rowFin 146425, rowFin 146426, rowFin 146427]

def part008 : List (Fin 149155) := [rowFin 146428, rowFin 146429, rowFin 146430, rowFin 146431, rowFin 146432, rowFin 146433, rowFin 146434, rowFin 146435, rowFin 146436, rowFin 146437]

def part009 : List (Fin 149155) := [rowFin 146438, rowFin 146439, rowFin 146440, rowFin 146441, rowFin 146442, rowFin 146443, rowFin 146444, rowFin 146445, rowFin 146446, rowFin 146447]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146348.done (And.intro Row146349.done (And.intro Row146350.done (And.intro Row146351.done (And.intro Row146352.done (And.intro Row146353.done (And.intro Row146354.done (And.intro Row146355.done (And.intro Row146356.done (Row146357.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146358.done (And.intro Row146359.done (And.intro Row146360.done (And.intro Row146361.done (And.intro Row146362.done (And.intro Row146363.done (And.intro Row146364.done (And.intro Row146365.done (And.intro Row146366.done (Row146367.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146368.done (And.intro Row146369.done (And.intro Row146370.done (And.intro Row146371.done (And.intro Row146372.done (And.intro Row146373.done (And.intro Row146374.done (And.intro Row146375.done (And.intro Row146376.done (Row146377.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146378.done (And.intro Row146379.done (And.intro Row146380.done (And.intro Row146381.done (And.intro Row146382.done (And.intro Row146383.done (And.intro Row146384.done (And.intro Row146385.done (And.intro Row146386.done (Row146387.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146388.done (And.intro Row146389.done (And.intro Row146390.done (And.intro Row146391.done (And.intro Row146392.done (And.intro Row146393.done (And.intro Row146394.done (And.intro Row146395.done (And.intro Row146396.done (Row146397.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146398.done (And.intro Row146399.done (And.intro Row146400.done (And.intro Row146401.done (And.intro Row146402.done (And.intro Row146403.done (And.intro Row146404.done (And.intro Row146405.done (And.intro Row146406.done (Row146407.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146408.done (And.intro Row146409.done (And.intro Row146410.done (And.intro Row146411.done (And.intro Row146412.done (And.intro Row146413.done (And.intro Row146414.done (And.intro Row146415.done (And.intro Row146416.done (Row146417.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146418.done (And.intro Row146419.done (And.intro Row146420.done (And.intro Row146421.done (And.intro Row146422.done (And.intro Row146423.done (And.intro Row146424.done (And.intro Row146425.done (And.intro Row146426.done (Row146427.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146428.done (And.intro Row146429.done (And.intro Row146430.done (And.intro Row146431.done (And.intro Row146432.done (And.intro Row146433.done (And.intro Row146434.done (And.intro Row146435.done (And.intro Row146436.done (Row146437.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146438.done (And.intro Row146439.done (And.intro Row146440.done (And.intro Row146441.done (And.intro Row146442.done (And.intro Row146443.done (And.intro Row146444.done (And.intro Row146445.done (And.intro Row146446.done (Row146447.done)))))))))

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
end Elkies28.ScalarShards.G128
