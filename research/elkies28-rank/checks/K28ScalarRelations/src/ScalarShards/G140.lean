import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Z035
import roots.K28Z036

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G140
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem415 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C415.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N006.rawData,
    Elkies28.K28T00N051.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr h)))))))))))

private lemma mem416 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C416.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N006.rawData,
    Elkies28.K28T00N052.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))))))))))))

private lemma mem417 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C417.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N006.rawData,
    Elkies28.K28T00N052.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))

private lemma mem418 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C418.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N006.rawData,
    Elkies28.K28T00N052.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))

namespace Row147548
local instance : Fact (Nat.Prime 1063919) := ⟨Elkies28.K28Z035.datum678.prime⟩
noncomputable def split : SplitData 1063919 where
  t0 := Elkies28.K28Z035.datum678.translatedRoot
  t1 := Elkies28.K28Z035.datum679.translatedRoot
  t2 := Elkies28.K28Z035.datum680.translatedRoot
  exponent := Elkies28.K28Z035.datum678.exponent
  root0 := Elkies28.K28Z035.datum678.root
  root1 := Elkies28.K28Z035.datum679.root
  root2 := Elkies28.K28Z035.datum680.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147548)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83095, by decide⟩ ⟨83096, by decide⟩ ⟨83097, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147548) = [(83095, 2), (83096, 2), (83097, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum678 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum679 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum680 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum678 (mem415 Elkies28.K28Z035.datum678 hm0) ⟨83095, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum679 (mem415 Elkies28.K28Z035.datum679 hm1) ⟨83096, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum680 (mem415 Elkies28.K28Z035.datum680 hm2) ⟨83097, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147548

namespace Row147549
local instance : Fact (Nat.Prime 1063961) := ⟨Elkies28.K28Z035.datum681.prime⟩
noncomputable def split : SplitData 1063961 where
  t0 := Elkies28.K28Z035.datum681.translatedRoot
  t1 := Elkies28.K28Z035.datum682.translatedRoot
  t2 := Elkies28.K28Z035.datum683.translatedRoot
  exponent := Elkies28.K28Z035.datum681.exponent
  root0 := Elkies28.K28Z035.datum681.root
  root1 := Elkies28.K28Z035.datum682.root
  root2 := Elkies28.K28Z035.datum683.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147549)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83098, by decide⟩ ⟨83099, by decide⟩ ⟨83100, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147549) = [(83098, 2), (83099, 2), (83100, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum681 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum682 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum683 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum681 (mem415 Elkies28.K28Z035.datum681 hm0) ⟨83098, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum682 (mem415 Elkies28.K28Z035.datum682 hm1) ⟨83099, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum683 (mem415 Elkies28.K28Z035.datum683 hm2) ⟨83100, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147549

namespace Row147550
local instance : Fact (Nat.Prime 1063963) := ⟨Elkies28.K28Z035.datum684.prime⟩
noncomputable def split : SplitData 1063963 where
  t0 := Elkies28.K28Z035.datum684.translatedRoot
  t1 := Elkies28.K28Z035.datum685.translatedRoot
  t2 := Elkies28.K28Z035.datum686.translatedRoot
  exponent := Elkies28.K28Z035.datum684.exponent
  root0 := Elkies28.K28Z035.datum684.root
  root1 := Elkies28.K28Z035.datum685.root
  root2 := Elkies28.K28Z035.datum686.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147550)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83101, by decide⟩ ⟨83102, by decide⟩ ⟨83103, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147550) = [(83101, 2), (83102, 2), (83103, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum684 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum685 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum686 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum684 (mem415 Elkies28.K28Z035.datum684 hm0) ⟨83101, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum685 (mem415 Elkies28.K28Z035.datum685 hm1) ⟨83102, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum686 (mem415 Elkies28.K28Z035.datum686 hm2) ⟨83103, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147550

namespace Row147551
local instance : Fact (Nat.Prime 1063967) := ⟨Elkies28.K28Z035.datum687.prime⟩
noncomputable def split : SplitData 1063967 where
  t0 := Elkies28.K28Z035.datum687.translatedRoot
  t1 := Elkies28.K28Z035.datum688.translatedRoot
  t2 := Elkies28.K28Z035.datum689.translatedRoot
  exponent := Elkies28.K28Z035.datum687.exponent
  root0 := Elkies28.K28Z035.datum687.root
  root1 := Elkies28.K28Z035.datum688.root
  root2 := Elkies28.K28Z035.datum689.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147551)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83104, by decide⟩ ⟨83105, by decide⟩ ⟨83106, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147551) = [(83104, 2), (83105, 2), (83106, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum687 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum688 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum689 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum687 (mem415 Elkies28.K28Z035.datum687 hm0) ⟨83104, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum688 (mem415 Elkies28.K28Z035.datum688 hm1) ⟨83105, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum689 (mem415 Elkies28.K28Z035.datum689 hm2) ⟨83106, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147551

namespace Row147552
local instance : Fact (Nat.Prime 1064029) := ⟨Elkies28.K28Z035.datum692.prime⟩
noncomputable def split : SplitData 1064029 where
  t0 := Elkies28.K28Z035.datum692.translatedRoot
  t1 := Elkies28.K28Z035.datum693.translatedRoot
  t2 := Elkies28.K28Z035.datum694.translatedRoot
  exponent := Elkies28.K28Z035.datum692.exponent
  root0 := Elkies28.K28Z035.datum692.root
  root1 := Elkies28.K28Z035.datum693.root
  root2 := Elkies28.K28Z035.datum694.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147552)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83109, by decide⟩ ⟨83110, by decide⟩ ⟨83111, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147552) = [(83109, 2), (83110, 2), (83111, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum692 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum693 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum694 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum692 (mem415 Elkies28.K28Z035.datum692 hm0) ⟨83109, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum693 (mem415 Elkies28.K28Z035.datum693 hm1) ⟨83110, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum694 (mem415 Elkies28.K28Z035.datum694 hm2) ⟨83111, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147552

namespace Row147553
local instance : Fact (Nat.Prime 1064153) := ⟨Elkies28.K28Z035.datum698.prime⟩
noncomputable def split : SplitData 1064153 where
  t0 := Elkies28.K28Z035.datum698.translatedRoot
  t1 := Elkies28.K28Z035.datum699.translatedRoot
  t2 := Elkies28.K28Z035.datum700.translatedRoot
  exponent := Elkies28.K28Z035.datum698.exponent
  root0 := Elkies28.K28Z035.datum698.root
  root1 := Elkies28.K28Z035.datum699.root
  root2 := Elkies28.K28Z035.datum700.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147553)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83115, by decide⟩ ⟨83116, by decide⟩ ⟨83117, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147553) = [(83115, 2), (83116, 2), (83117, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum698 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum699 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum700 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum698 (mem415 Elkies28.K28Z035.datum698 hm0) ⟨83115, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum699 (mem415 Elkies28.K28Z035.datum699 hm1) ⟨83116, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum700 (mem415 Elkies28.K28Z035.datum700 hm2) ⟨83117, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147553

namespace Row147554
local instance : Fact (Nat.Prime 1064263) := ⟨Elkies28.K28Z035.datum707.prime⟩
noncomputable def split : SplitData 1064263 where
  t0 := Elkies28.K28Z035.datum707.translatedRoot
  t1 := Elkies28.K28Z035.datum708.translatedRoot
  t2 := Elkies28.K28Z035.datum709.translatedRoot
  exponent := Elkies28.K28Z035.datum707.exponent
  root0 := Elkies28.K28Z035.datum707.root
  root1 := Elkies28.K28Z035.datum708.root
  root2 := Elkies28.K28Z035.datum709.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147554)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83124, by decide⟩ ⟨83125, by decide⟩ ⟨83126, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147554) = [(83124, 2), (83125, 2), (83126, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum707 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum708 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum709 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum707 (mem415 Elkies28.K28Z035.datum707 hm0) ⟨83124, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum708 (mem415 Elkies28.K28Z035.datum708 hm1) ⟨83125, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum709 (mem415 Elkies28.K28Z035.datum709 hm2) ⟨83126, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147554

namespace Row147555
local instance : Fact (Nat.Prime 1064269) := ⟨Elkies28.K28Z035.datum710.prime⟩
noncomputable def split : SplitData 1064269 where
  t0 := Elkies28.K28Z035.datum710.translatedRoot
  t1 := Elkies28.K28Z035.datum711.translatedRoot
  t2 := Elkies28.K28Z035.datum712.translatedRoot
  exponent := Elkies28.K28Z035.datum710.exponent
  root0 := Elkies28.K28Z035.datum710.root
  root1 := Elkies28.K28Z035.datum711.root
  root2 := Elkies28.K28Z035.datum712.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147555)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83127, by decide⟩ ⟨83128, by decide⟩ ⟨83129, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147555) = [(83127, 2), (83128, 2), (83129, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum710 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum711 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum712 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum710 (mem415 Elkies28.K28Z035.datum710 hm0) ⟨83127, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum711 (mem415 Elkies28.K28Z035.datum711 hm1) ⟨83128, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum712 (mem415 Elkies28.K28Z035.datum712 hm2) ⟨83129, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147555

namespace Row147556
local instance : Fact (Nat.Prime 1064359) := ⟨Elkies28.K28Z035.datum717.prime⟩
noncomputable def split : SplitData 1064359 where
  t0 := Elkies28.K28Z035.datum717.translatedRoot
  t1 := Elkies28.K28Z035.datum718.translatedRoot
  t2 := Elkies28.K28Z035.datum719.translatedRoot
  exponent := Elkies28.K28Z035.datum717.exponent
  root0 := Elkies28.K28Z035.datum717.root
  root1 := Elkies28.K28Z035.datum718.root
  root2 := Elkies28.K28Z035.datum719.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147556)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83134, by decide⟩ ⟨83135, by decide⟩ ⟨83136, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147556) = [(83134, 2), (83135, 2), (83136, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum717 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum718 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum719 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum717 (mem415 Elkies28.K28Z035.datum717 hm0) ⟨83134, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum718 (mem415 Elkies28.K28Z035.datum718 hm1) ⟨83135, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum719 (mem415 Elkies28.K28Z035.datum719 hm2) ⟨83136, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147556

namespace Row147557
local instance : Fact (Nat.Prime 1064977) := ⟨Elkies28.K28Z035.datum744.prime⟩
noncomputable def split : SplitData 1064977 where
  t0 := Elkies28.K28Z035.datum744.translatedRoot
  t1 := Elkies28.K28Z035.datum745.translatedRoot
  t2 := Elkies28.K28Z035.datum746.translatedRoot
  exponent := Elkies28.K28Z035.datum744.exponent
  root0 := Elkies28.K28Z035.datum744.root
  root1 := Elkies28.K28Z035.datum745.root
  root2 := Elkies28.K28Z035.datum746.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147557)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83161, by decide⟩ ⟨83162, by decide⟩ ⟨83163, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147557) = [(83161, 2), (83162, 2), (83163, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum744 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum745 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum746 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum744 (mem415 Elkies28.K28Z035.datum744 hm0) ⟨83161, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum745 (mem415 Elkies28.K28Z035.datum745 hm1) ⟨83162, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum746 (mem415 Elkies28.K28Z035.datum746 hm2) ⟨83163, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147557

namespace Row147558
local instance : Fact (Nat.Prime 1065011) := ⟨Elkies28.K28Z035.datum748.prime⟩
noncomputable def split : SplitData 1065011 where
  t0 := Elkies28.K28Z035.datum748.translatedRoot
  t1 := Elkies28.K28Z035.datum749.translatedRoot
  t2 := Elkies28.K28Z035.datum750.translatedRoot
  exponent := Elkies28.K28Z035.datum748.exponent
  root0 := Elkies28.K28Z035.datum748.root
  root1 := Elkies28.K28Z035.datum749.root
  root2 := Elkies28.K28Z035.datum750.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147558)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83165, by decide⟩ ⟨83166, by decide⟩ ⟨83167, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147558) = [(83165, 2), (83166, 2), (83167, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum748 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum749 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum750 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum748 (mem415 Elkies28.K28Z035.datum748 hm0) ⟨83165, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum749 (mem415 Elkies28.K28Z035.datum749 hm1) ⟨83166, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum750 (mem415 Elkies28.K28Z035.datum750 hm2) ⟨83167, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147558

namespace Row147559
local instance : Fact (Nat.Prime 1065073) := ⟨Elkies28.K28Z035.datum756.prime⟩
noncomputable def split : SplitData 1065073 where
  t0 := Elkies28.K28Z035.datum756.translatedRoot
  t1 := Elkies28.K28Z035.datum757.translatedRoot
  t2 := Elkies28.K28Z035.datum758.translatedRoot
  exponent := Elkies28.K28Z035.datum756.exponent
  root0 := Elkies28.K28Z035.datum756.root
  root1 := Elkies28.K28Z035.datum757.root
  root2 := Elkies28.K28Z035.datum758.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147559)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83173, by decide⟩ ⟨83174, by decide⟩ ⟨83175, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147559) = [(83173, 2), (83174, 2), (83175, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum756 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum757 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum758 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum756 (mem415 Elkies28.K28Z035.datum756 hm0) ⟨83173, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum757 (mem415 Elkies28.K28Z035.datum757 hm1) ⟨83174, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum758 (mem415 Elkies28.K28Z035.datum758 hm2) ⟨83175, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147559

namespace Row147560
local instance : Fact (Nat.Prime 1065137) := ⟨Elkies28.K28Z035.datum763.prime⟩
noncomputable def split : SplitData 1065137 where
  t0 := Elkies28.K28Z035.datum763.translatedRoot
  t1 := Elkies28.K28Z035.datum764.translatedRoot
  t2 := Elkies28.K28Z035.datum765.translatedRoot
  exponent := Elkies28.K28Z035.datum763.exponent
  root0 := Elkies28.K28Z035.datum763.root
  root1 := Elkies28.K28Z035.datum764.root
  root2 := Elkies28.K28Z035.datum765.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147560)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83180, by decide⟩ ⟨83181, by decide⟩ ⟨83182, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147560) = [(83180, 2), (83181, 2), (83182, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum763 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum764 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum765 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum763 (mem415 Elkies28.K28Z035.datum763 hm0) ⟨83180, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum764 (mem415 Elkies28.K28Z035.datum764 hm1) ⟨83181, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum765 (mem415 Elkies28.K28Z035.datum765 hm2) ⟨83182, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147560

namespace Row147561
local instance : Fact (Nat.Prime 1065173) := ⟨Elkies28.K28Z035.datum766.prime⟩
noncomputable def split : SplitData 1065173 where
  t0 := Elkies28.K28Z035.datum766.translatedRoot
  t1 := Elkies28.K28Z035.datum767.translatedRoot
  t2 := Elkies28.K28Z035.datum768.translatedRoot
  exponent := Elkies28.K28Z035.datum766.exponent
  root0 := Elkies28.K28Z035.datum766.root
  root1 := Elkies28.K28Z035.datum767.root
  root2 := Elkies28.K28Z035.datum768.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147561)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83183, by decide⟩ ⟨83184, by decide⟩ ⟨83185, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147561) = [(83183, 2), (83184, 2), (83185, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum766 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum767 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum768 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum766 (mem415 Elkies28.K28Z035.datum766 hm0) ⟨83183, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum767 (mem415 Elkies28.K28Z035.datum767 hm1) ⟨83184, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum768 (mem415 Elkies28.K28Z035.datum768 hm2) ⟨83185, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147561

namespace Row147562
local instance : Fact (Nat.Prime 1065217) := ⟨Elkies28.K28Z035.datum769.prime⟩
noncomputable def split : SplitData 1065217 where
  t0 := Elkies28.K28Z035.datum769.translatedRoot
  t1 := Elkies28.K28Z035.datum770.translatedRoot
  t2 := Elkies28.K28Z035.datum771.translatedRoot
  exponent := Elkies28.K28Z035.datum769.exponent
  root0 := Elkies28.K28Z035.datum769.root
  root1 := Elkies28.K28Z035.datum770.root
  root2 := Elkies28.K28Z035.datum771.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147562)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83186, by decide⟩ ⟨83187, by decide⟩ ⟨83188, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147562) = [(83186, 2), (83187, 2), (83188, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum769 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum770 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum771 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum769 (mem415 Elkies28.K28Z035.datum769 hm0) ⟨83186, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum770 (mem415 Elkies28.K28Z035.datum770 hm1) ⟨83187, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum771 (mem415 Elkies28.K28Z035.datum771 hm2) ⟨83188, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147562

namespace Row147563
local instance : Fact (Nat.Prime 1065263) := ⟨Elkies28.K28Z035.datum772.prime⟩
noncomputable def split : SplitData 1065263 where
  t0 := Elkies28.K28Z035.datum772.translatedRoot
  t1 := Elkies28.K28Z035.datum773.translatedRoot
  t2 := Elkies28.K28Z035.datum774.translatedRoot
  exponent := Elkies28.K28Z035.datum772.exponent
  root0 := Elkies28.K28Z035.datum772.root
  root1 := Elkies28.K28Z035.datum773.root
  root2 := Elkies28.K28Z035.datum774.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147563)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83189, by decide⟩ ⟨83190, by decide⟩ ⟨83191, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147563) = [(83189, 2), (83190, 2), (83191, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum772 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum773 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum774 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum772 (mem415 Elkies28.K28Z035.datum772 hm0) ⟨83189, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum773 (mem415 Elkies28.K28Z035.datum773 hm1) ⟨83190, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum774 (mem415 Elkies28.K28Z035.datum774 hm2) ⟨83191, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147563

namespace Row147564
local instance : Fact (Nat.Prime 1065307) := ⟨Elkies28.K28Z035.datum778.prime⟩
noncomputable def split : SplitData 1065307 where
  t0 := Elkies28.K28Z035.datum778.translatedRoot
  t1 := Elkies28.K28Z035.datum779.translatedRoot
  t2 := Elkies28.K28Z035.datum780.translatedRoot
  exponent := Elkies28.K28Z035.datum778.exponent
  root0 := Elkies28.K28Z035.datum778.root
  root1 := Elkies28.K28Z035.datum779.root
  root2 := Elkies28.K28Z035.datum780.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147564)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83195, by decide⟩ ⟨83196, by decide⟩ ⟨83197, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147564) = [(83195, 2), (83196, 2), (83197, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum778 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum779 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum780 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum778 (mem415 Elkies28.K28Z035.datum778 hm0) ⟨83195, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum779 (mem415 Elkies28.K28Z035.datum779 hm1) ⟨83196, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum780 (mem415 Elkies28.K28Z035.datum780 hm2) ⟨83197, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147564

namespace Row147565
local instance : Fact (Nat.Prime 1065313) := ⟨Elkies28.K28Z035.datum781.prime⟩
noncomputable def split : SplitData 1065313 where
  t0 := Elkies28.K28Z035.datum781.translatedRoot
  t1 := Elkies28.K28Z035.datum782.translatedRoot
  t2 := Elkies28.K28Z035.datum783.translatedRoot
  exponent := Elkies28.K28Z035.datum781.exponent
  root0 := Elkies28.K28Z035.datum781.root
  root1 := Elkies28.K28Z035.datum782.root
  root2 := Elkies28.K28Z035.datum783.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147565)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83198, by decide⟩ ⟨83199, by decide⟩ ⟨83200, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147565) = [(83198, 2), (83199, 2), (83200, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum781 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum782 ∈ Elkies28.K28C415.rawData := by simp [Elkies28.K28C415.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum783 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum781 (mem415 Elkies28.K28Z035.datum781 hm0) ⟨83198, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum782 (mem415 Elkies28.K28Z035.datum782 hm1) ⟨83199, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum783 (mem416 Elkies28.K28Z035.datum783 hm2) ⟨83200, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147565

namespace Row147566
local instance : Fact (Nat.Prime 1065469) := ⟨Elkies28.K28Z035.datum788.prime⟩
noncomputable def split : SplitData 1065469 where
  t0 := Elkies28.K28Z035.datum788.translatedRoot
  t1 := Elkies28.K28Z035.datum789.translatedRoot
  t2 := Elkies28.K28Z035.datum790.translatedRoot
  exponent := Elkies28.K28Z035.datum788.exponent
  root0 := Elkies28.K28Z035.datum788.root
  root1 := Elkies28.K28Z035.datum789.root
  root2 := Elkies28.K28Z035.datum790.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147566)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83205, by decide⟩ ⟨83206, by decide⟩ ⟨83207, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147566) = [(83205, 2), (83206, 2), (83207, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum788 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum789 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum790 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum788 (mem416 Elkies28.K28Z035.datum788 hm0) ⟨83205, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum789 (mem416 Elkies28.K28Z035.datum789 hm1) ⟨83206, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum790 (mem416 Elkies28.K28Z035.datum790 hm2) ⟨83207, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147566

namespace Row147567
local instance : Fact (Nat.Prime 1065511) := ⟨Elkies28.K28Z035.datum792.prime⟩
noncomputable def split : SplitData 1065511 where
  t0 := Elkies28.K28Z035.datum792.translatedRoot
  t1 := Elkies28.K28Z035.datum793.translatedRoot
  t2 := Elkies28.K28Z035.datum794.translatedRoot
  exponent := Elkies28.K28Z035.datum792.exponent
  root0 := Elkies28.K28Z035.datum792.root
  root1 := Elkies28.K28Z035.datum793.root
  root2 := Elkies28.K28Z035.datum794.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147567)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83209, by decide⟩ ⟨83210, by decide⟩ ⟨83211, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147567) = [(83209, 2), (83210, 2), (83211, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum792 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum793 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum794 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum792 (mem416 Elkies28.K28Z035.datum792 hm0) ⟨83209, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum793 (mem416 Elkies28.K28Z035.datum793 hm1) ⟨83210, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum794 (mem416 Elkies28.K28Z035.datum794 hm2) ⟨83211, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147567

namespace Row147568
local instance : Fact (Nat.Prime 1065557) := ⟨Elkies28.K28Z035.datum797.prime⟩
noncomputable def split : SplitData 1065557 where
  t0 := Elkies28.K28Z035.datum797.translatedRoot
  t1 := Elkies28.K28Z035.datum798.translatedRoot
  t2 := Elkies28.K28Z035.datum799.translatedRoot
  exponent := Elkies28.K28Z035.datum797.exponent
  root0 := Elkies28.K28Z035.datum797.root
  root1 := Elkies28.K28Z035.datum798.root
  root2 := Elkies28.K28Z035.datum799.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147568)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83214, by decide⟩ ⟨83215, by decide⟩ ⟨83216, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147568) = [(83214, 2), (83215, 2), (83216, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum797 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum798 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum799 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum797 (mem416 Elkies28.K28Z035.datum797 hm0) ⟨83214, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum798 (mem416 Elkies28.K28Z035.datum798 hm1) ⟨83215, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum799 (mem416 Elkies28.K28Z035.datum799 hm2) ⟨83216, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147568

namespace Row147569
local instance : Fact (Nat.Prime 1065569) := ⟨Elkies28.K28Z035.datum800.prime⟩
noncomputable def split : SplitData 1065569 where
  t0 := Elkies28.K28Z035.datum800.translatedRoot
  t1 := Elkies28.K28Z035.datum801.translatedRoot
  t2 := Elkies28.K28Z035.datum802.translatedRoot
  exponent := Elkies28.K28Z035.datum800.exponent
  root0 := Elkies28.K28Z035.datum800.root
  root1 := Elkies28.K28Z035.datum801.root
  root2 := Elkies28.K28Z035.datum802.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147569)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83217, by decide⟩ ⟨83218, by decide⟩ ⟨83219, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147569) = [(83217, 2), (83218, 2), (83219, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum800 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum801 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum802 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum800 (mem416 Elkies28.K28Z035.datum800 hm0) ⟨83217, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum801 (mem416 Elkies28.K28Z035.datum801 hm1) ⟨83218, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum802 (mem416 Elkies28.K28Z035.datum802 hm2) ⟨83219, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147569

namespace Row147570
local instance : Fact (Nat.Prime 1065629) := ⟨Elkies28.K28Z035.datum804.prime⟩
noncomputable def split : SplitData 1065629 where
  t0 := Elkies28.K28Z035.datum804.translatedRoot
  t1 := Elkies28.K28Z035.datum805.translatedRoot
  t2 := Elkies28.K28Z035.datum806.translatedRoot
  exponent := Elkies28.K28Z035.datum804.exponent
  root0 := Elkies28.K28Z035.datum804.root
  root1 := Elkies28.K28Z035.datum805.root
  root2 := Elkies28.K28Z035.datum806.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147570)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83221, by decide⟩ ⟨83222, by decide⟩ ⟨83223, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147570) = [(83221, 2), (83222, 2), (83223, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum804 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum805 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum806 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum804 (mem416 Elkies28.K28Z035.datum804 hm0) ⟨83221, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum805 (mem416 Elkies28.K28Z035.datum805 hm1) ⟨83222, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum806 (mem416 Elkies28.K28Z035.datum806 hm2) ⟨83223, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147570

namespace Row147571
local instance : Fact (Nat.Prime 1065677) := ⟨Elkies28.K28Z035.datum808.prime⟩
noncomputable def split : SplitData 1065677 where
  t0 := Elkies28.K28Z035.datum808.translatedRoot
  t1 := Elkies28.K28Z035.datum809.translatedRoot
  t2 := Elkies28.K28Z035.datum810.translatedRoot
  exponent := Elkies28.K28Z035.datum808.exponent
  root0 := Elkies28.K28Z035.datum808.root
  root1 := Elkies28.K28Z035.datum809.root
  root2 := Elkies28.K28Z035.datum810.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147571)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83225, by decide⟩ ⟨83226, by decide⟩ ⟨83227, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147571) = [(83225, 2), (83226, 2), (83227, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum808 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum809 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum810 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum808 (mem416 Elkies28.K28Z035.datum808 hm0) ⟨83225, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum809 (mem416 Elkies28.K28Z035.datum809 hm1) ⟨83226, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum810 (mem416 Elkies28.K28Z035.datum810 hm2) ⟨83227, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147571

namespace Row147572
local instance : Fact (Nat.Prime 1065791) := ⟨Elkies28.K28Z035.datum814.prime⟩
noncomputable def split : SplitData 1065791 where
  t0 := Elkies28.K28Z035.datum814.translatedRoot
  t1 := Elkies28.K28Z035.datum815.translatedRoot
  t2 := Elkies28.K28Z035.datum816.translatedRoot
  exponent := Elkies28.K28Z035.datum814.exponent
  root0 := Elkies28.K28Z035.datum814.root
  root1 := Elkies28.K28Z035.datum815.root
  root2 := Elkies28.K28Z035.datum816.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147572)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83231, by decide⟩ ⟨83232, by decide⟩ ⟨83233, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147572) = [(83231, 2), (83232, 2), (83233, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum814 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum815 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum816 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum814 (mem416 Elkies28.K28Z035.datum814 hm0) ⟨83231, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum815 (mem416 Elkies28.K28Z035.datum815 hm1) ⟨83232, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum816 (mem416 Elkies28.K28Z035.datum816 hm2) ⟨83233, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147572

namespace Row147573
local instance : Fact (Nat.Prime 1065851) := ⟨Elkies28.K28Z035.datum823.prime⟩
noncomputable def split : SplitData 1065851 where
  t0 := Elkies28.K28Z035.datum823.translatedRoot
  t1 := Elkies28.K28Z035.datum824.translatedRoot
  t2 := Elkies28.K28Z035.datum825.translatedRoot
  exponent := Elkies28.K28Z035.datum823.exponent
  root0 := Elkies28.K28Z035.datum823.root
  root1 := Elkies28.K28Z035.datum824.root
  root2 := Elkies28.K28Z035.datum825.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147573)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83240, by decide⟩ ⟨83241, by decide⟩ ⟨83242, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147573) = [(83240, 2), (83241, 2), (83242, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum823 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum824 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum825 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum823 (mem416 Elkies28.K28Z035.datum823 hm0) ⟨83240, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum824 (mem416 Elkies28.K28Z035.datum824 hm1) ⟨83241, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum825 (mem416 Elkies28.K28Z035.datum825 hm2) ⟨83242, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147573

namespace Row147574
local instance : Fact (Nat.Prime 1065893) := ⟨Elkies28.K28Z035.datum826.prime⟩
noncomputable def split : SplitData 1065893 where
  t0 := Elkies28.K28Z035.datum826.translatedRoot
  t1 := Elkies28.K28Z035.datum827.translatedRoot
  t2 := Elkies28.K28Z035.datum828.translatedRoot
  exponent := Elkies28.K28Z035.datum826.exponent
  root0 := Elkies28.K28Z035.datum826.root
  root1 := Elkies28.K28Z035.datum827.root
  root2 := Elkies28.K28Z035.datum828.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147574)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83243, by decide⟩ ⟨83244, by decide⟩ ⟨83245, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147574) = [(83243, 2), (83244, 2), (83245, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum826 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum827 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum828 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum826 (mem416 Elkies28.K28Z035.datum826 hm0) ⟨83243, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum827 (mem416 Elkies28.K28Z035.datum827 hm1) ⟨83244, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum828 (mem416 Elkies28.K28Z035.datum828 hm2) ⟨83245, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147574

namespace Row147575
local instance : Fact (Nat.Prime 1065949) := ⟨Elkies28.K28Z035.datum832.prime⟩
noncomputable def split : SplitData 1065949 where
  t0 := Elkies28.K28Z035.datum832.translatedRoot
  t1 := Elkies28.K28Z035.datum833.translatedRoot
  t2 := Elkies28.K28Z035.datum834.translatedRoot
  exponent := Elkies28.K28Z035.datum832.exponent
  root0 := Elkies28.K28Z035.datum832.root
  root1 := Elkies28.K28Z035.datum833.root
  root2 := Elkies28.K28Z035.datum834.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147575)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83249, by decide⟩ ⟨83250, by decide⟩ ⟨83251, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147575) = [(83249, 2), (83250, 2), (83251, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum832 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum833 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum834 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum832 (mem416 Elkies28.K28Z035.datum832 hm0) ⟨83249, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum833 (mem416 Elkies28.K28Z035.datum833 hm1) ⟨83250, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum834 (mem416 Elkies28.K28Z035.datum834 hm2) ⟨83251, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147575

namespace Row147576
local instance : Fact (Nat.Prime 1065979) := ⟨Elkies28.K28Z035.datum836.prime⟩
noncomputable def split : SplitData 1065979 where
  t0 := Elkies28.K28Z035.datum836.translatedRoot
  t1 := Elkies28.K28Z035.datum837.translatedRoot
  t2 := Elkies28.K28Z035.datum838.translatedRoot
  exponent := Elkies28.K28Z035.datum836.exponent
  root0 := Elkies28.K28Z035.datum836.root
  root1 := Elkies28.K28Z035.datum837.root
  root2 := Elkies28.K28Z035.datum838.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147576)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83253, by decide⟩ ⟨83254, by decide⟩ ⟨83255, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147576) = [(83253, 2), (83254, 2), (83255, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum836 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum837 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum838 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum836 (mem416 Elkies28.K28Z035.datum836 hm0) ⟨83253, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum837 (mem416 Elkies28.K28Z035.datum837 hm1) ⟨83254, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum838 (mem416 Elkies28.K28Z035.datum838 hm2) ⟨83255, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147576

namespace Row147577
local instance : Fact (Nat.Prime 1066111) := ⟨Elkies28.K28Z035.datum843.prime⟩
noncomputable def split : SplitData 1066111 where
  t0 := Elkies28.K28Z035.datum843.translatedRoot
  t1 := Elkies28.K28Z035.datum844.translatedRoot
  t2 := Elkies28.K28Z035.datum845.translatedRoot
  exponent := Elkies28.K28Z035.datum843.exponent
  root0 := Elkies28.K28Z035.datum843.root
  root1 := Elkies28.K28Z035.datum844.root
  root2 := Elkies28.K28Z035.datum845.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147577)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83260, by decide⟩ ⟨83261, by decide⟩ ⟨83262, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147577) = [(83260, 2), (83261, 2), (83262, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum843 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum844 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum845 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum843 (mem416 Elkies28.K28Z035.datum843 hm0) ⟨83260, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum844 (mem416 Elkies28.K28Z035.datum844 hm1) ⟨83261, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum845 (mem416 Elkies28.K28Z035.datum845 hm2) ⟨83262, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147577

namespace Row147578
local instance : Fact (Nat.Prime 1066141) := ⟨Elkies28.K28Z035.datum847.prime⟩
noncomputable def split : SplitData 1066141 where
  t0 := Elkies28.K28Z035.datum847.translatedRoot
  t1 := Elkies28.K28Z035.datum848.translatedRoot
  t2 := Elkies28.K28Z035.datum849.translatedRoot
  exponent := Elkies28.K28Z035.datum847.exponent
  root0 := Elkies28.K28Z035.datum847.root
  root1 := Elkies28.K28Z035.datum848.root
  root2 := Elkies28.K28Z035.datum849.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147578)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83264, by decide⟩ ⟨83265, by decide⟩ ⟨83266, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147578) = [(83264, 2), (83265, 2), (83266, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum847 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum848 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum849 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum847 (mem416 Elkies28.K28Z035.datum847 hm0) ⟨83264, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum848 (mem416 Elkies28.K28Z035.datum848 hm1) ⟨83265, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum849 (mem416 Elkies28.K28Z035.datum849 hm2) ⟨83266, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147578

namespace Row147579
local instance : Fact (Nat.Prime 1066157) := ⟨Elkies28.K28Z035.datum850.prime⟩
noncomputable def split : SplitData 1066157 where
  t0 := Elkies28.K28Z035.datum850.translatedRoot
  t1 := Elkies28.K28Z035.datum851.translatedRoot
  t2 := Elkies28.K28Z035.datum852.translatedRoot
  exponent := Elkies28.K28Z035.datum850.exponent
  root0 := Elkies28.K28Z035.datum850.root
  root1 := Elkies28.K28Z035.datum851.root
  root2 := Elkies28.K28Z035.datum852.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147579)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83267, by decide⟩ ⟨83268, by decide⟩ ⟨83269, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147579) = [(83267, 2), (83268, 2), (83269, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum850 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum851 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum852 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum850 (mem416 Elkies28.K28Z035.datum850 hm0) ⟨83267, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum851 (mem416 Elkies28.K28Z035.datum851 hm1) ⟨83268, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum852 (mem416 Elkies28.K28Z035.datum852 hm2) ⟨83269, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147579

namespace Row147580
local instance : Fact (Nat.Prime 1066231) := ⟨Elkies28.K28Z035.datum855.prime⟩
noncomputable def split : SplitData 1066231 where
  t0 := Elkies28.K28Z035.datum855.translatedRoot
  t1 := Elkies28.K28Z035.datum856.translatedRoot
  t2 := Elkies28.K28Z035.datum857.translatedRoot
  exponent := Elkies28.K28Z035.datum855.exponent
  root0 := Elkies28.K28Z035.datum855.root
  root1 := Elkies28.K28Z035.datum856.root
  root2 := Elkies28.K28Z035.datum857.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147580)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83272, by decide⟩ ⟨83273, by decide⟩ ⟨83274, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147580) = [(83272, 2), (83273, 2), (83274, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum855 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum856 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum857 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum855 (mem416 Elkies28.K28Z035.datum855 hm0) ⟨83272, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum856 (mem416 Elkies28.K28Z035.datum856 hm1) ⟨83273, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum857 (mem416 Elkies28.K28Z035.datum857 hm2) ⟨83274, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147580

namespace Row147581
local instance : Fact (Nat.Prime 1066327) := ⟨Elkies28.K28Z035.datum864.prime⟩
noncomputable def split : SplitData 1066327 where
  t0 := Elkies28.K28Z035.datum864.translatedRoot
  t1 := Elkies28.K28Z035.datum865.translatedRoot
  t2 := Elkies28.K28Z035.datum866.translatedRoot
  exponent := Elkies28.K28Z035.datum864.exponent
  root0 := Elkies28.K28Z035.datum864.root
  root1 := Elkies28.K28Z035.datum865.root
  root2 := Elkies28.K28Z035.datum866.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147581)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83281, by decide⟩ ⟨83282, by decide⟩ ⟨83283, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147581) = [(83281, 2), (83282, 2), (83283, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum864 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum865 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum866 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum864 (mem416 Elkies28.K28Z035.datum864 hm0) ⟨83281, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum865 (mem416 Elkies28.K28Z035.datum865 hm1) ⟨83282, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum866 (mem416 Elkies28.K28Z035.datum866 hm2) ⟨83283, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147581

namespace Row147582
local instance : Fact (Nat.Prime 1066523) := ⟨Elkies28.K28Z035.datum875.prime⟩
noncomputable def split : SplitData 1066523 where
  t0 := Elkies28.K28Z035.datum875.translatedRoot
  t1 := Elkies28.K28Z035.datum876.translatedRoot
  t2 := Elkies28.K28Z035.datum877.translatedRoot
  exponent := Elkies28.K28Z035.datum875.exponent
  root0 := Elkies28.K28Z035.datum875.root
  root1 := Elkies28.K28Z035.datum876.root
  root2 := Elkies28.K28Z035.datum877.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147582)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83292, by decide⟩ ⟨83293, by decide⟩ ⟨83294, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147582) = [(83292, 2), (83293, 2), (83294, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum875 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum876 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum877 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum875 (mem416 Elkies28.K28Z035.datum875 hm0) ⟨83292, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum876 (mem416 Elkies28.K28Z035.datum876 hm1) ⟨83293, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum877 (mem416 Elkies28.K28Z035.datum877 hm2) ⟨83294, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147582

namespace Row147583
local instance : Fact (Nat.Prime 1066577) := ⟨Elkies28.K28Z035.datum879.prime⟩
noncomputable def split : SplitData 1066577 where
  t0 := Elkies28.K28Z035.datum879.translatedRoot
  t1 := Elkies28.K28Z035.datum880.translatedRoot
  t2 := Elkies28.K28Z035.datum881.translatedRoot
  exponent := Elkies28.K28Z035.datum879.exponent
  root0 := Elkies28.K28Z035.datum879.root
  root1 := Elkies28.K28Z035.datum880.root
  root2 := Elkies28.K28Z035.datum881.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147583)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83296, by decide⟩ ⟨83297, by decide⟩ ⟨83298, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147583) = [(83296, 2), (83297, 2), (83298, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum879 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum880 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum881 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum879 (mem416 Elkies28.K28Z035.datum879 hm0) ⟨83296, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum880 (mem416 Elkies28.K28Z035.datum880 hm1) ⟨83297, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum881 (mem416 Elkies28.K28Z035.datum881 hm2) ⟨83298, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147583

namespace Row147584
local instance : Fact (Nat.Prime 1066619) := ⟨Elkies28.K28Z035.datum882.prime⟩
noncomputable def split : SplitData 1066619 where
  t0 := Elkies28.K28Z035.datum882.translatedRoot
  t1 := Elkies28.K28Z035.datum883.translatedRoot
  t2 := Elkies28.K28Z035.datum884.translatedRoot
  exponent := Elkies28.K28Z035.datum882.exponent
  root0 := Elkies28.K28Z035.datum882.root
  root1 := Elkies28.K28Z035.datum883.root
  root2 := Elkies28.K28Z035.datum884.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147584)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83299, by decide⟩ ⟨83300, by decide⟩ ⟨83301, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147584) = [(83299, 2), (83300, 2), (83301, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum882 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum883 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum884 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum882 (mem416 Elkies28.K28Z035.datum882 hm0) ⟨83299, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum883 (mem416 Elkies28.K28Z035.datum883 hm1) ⟨83300, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum884 (mem416 Elkies28.K28Z035.datum884 hm2) ⟨83301, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147584

namespace Row147585
local instance : Fact (Nat.Prime 1066651) := ⟨Elkies28.K28Z035.datum887.prime⟩
noncomputable def split : SplitData 1066651 where
  t0 := Elkies28.K28Z035.datum887.translatedRoot
  t1 := Elkies28.K28Z035.datum888.translatedRoot
  t2 := Elkies28.K28Z035.datum889.translatedRoot
  exponent := Elkies28.K28Z035.datum887.exponent
  root0 := Elkies28.K28Z035.datum887.root
  root1 := Elkies28.K28Z035.datum888.root
  root2 := Elkies28.K28Z035.datum889.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147585)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83304, by decide⟩ ⟨83305, by decide⟩ ⟨83306, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147585) = [(83304, 2), (83305, 2), (83306, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum887 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum888 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum889 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum887 (mem416 Elkies28.K28Z035.datum887 hm0) ⟨83304, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum888 (mem416 Elkies28.K28Z035.datum888 hm1) ⟨83305, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum889 (mem416 Elkies28.K28Z035.datum889 hm2) ⟨83306, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147585

namespace Row147586
local instance : Fact (Nat.Prime 1066721) := ⟨Elkies28.K28Z035.datum891.prime⟩
noncomputable def split : SplitData 1066721 where
  t0 := Elkies28.K28Z035.datum891.translatedRoot
  t1 := Elkies28.K28Z035.datum892.translatedRoot
  t2 := Elkies28.K28Z035.datum893.translatedRoot
  exponent := Elkies28.K28Z035.datum891.exponent
  root0 := Elkies28.K28Z035.datum891.root
  root1 := Elkies28.K28Z035.datum892.root
  root2 := Elkies28.K28Z035.datum893.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147586)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83308, by decide⟩ ⟨83309, by decide⟩ ⟨83310, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147586) = [(83308, 2), (83309, 2), (83310, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum891 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum892 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum893 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum891 (mem416 Elkies28.K28Z035.datum891 hm0) ⟨83308, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum892 (mem416 Elkies28.K28Z035.datum892 hm1) ⟨83309, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum893 (mem416 Elkies28.K28Z035.datum893 hm2) ⟨83310, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147586

namespace Row147587
local instance : Fact (Nat.Prime 1066757) := ⟨Elkies28.K28Z035.datum895.prime⟩
noncomputable def split : SplitData 1066757 where
  t0 := Elkies28.K28Z035.datum895.translatedRoot
  t1 := Elkies28.K28Z035.datum896.translatedRoot
  t2 := Elkies28.K28Z035.datum897.translatedRoot
  exponent := Elkies28.K28Z035.datum895.exponent
  root0 := Elkies28.K28Z035.datum895.root
  root1 := Elkies28.K28Z035.datum896.root
  root2 := Elkies28.K28Z035.datum897.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147587)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83312, by decide⟩ ⟨83313, by decide⟩ ⟨83314, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147587) = [(83312, 2), (83313, 2), (83314, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum895 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum896 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum897 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum895 (mem416 Elkies28.K28Z035.datum895 hm0) ⟨83312, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum896 (mem416 Elkies28.K28Z035.datum896 hm1) ⟨83313, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum897 (mem416 Elkies28.K28Z035.datum897 hm2) ⟨83314, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147587

namespace Row147588
local instance : Fact (Nat.Prime 1066777) := ⟨Elkies28.K28Z035.datum898.prime⟩
noncomputable def split : SplitData 1066777 where
  t0 := Elkies28.K28Z035.datum898.translatedRoot
  t1 := Elkies28.K28Z035.datum899.translatedRoot
  t2 := Elkies28.K28Z035.datum900.translatedRoot
  exponent := Elkies28.K28Z035.datum898.exponent
  root0 := Elkies28.K28Z035.datum898.root
  root1 := Elkies28.K28Z035.datum899.root
  root2 := Elkies28.K28Z035.datum900.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147588)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83315, by decide⟩ ⟨83316, by decide⟩ ⟨83317, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147588) = [(83315, 2), (83316, 2), (83317, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum898 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum899 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum900 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum898 (mem416 Elkies28.K28Z035.datum898 hm0) ⟨83315, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum899 (mem416 Elkies28.K28Z035.datum899 hm1) ⟨83316, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum900 (mem416 Elkies28.K28Z035.datum900 hm2) ⟨83317, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147588

namespace Row147589
local instance : Fact (Nat.Prime 1066889) := ⟨Elkies28.K28Z035.datum905.prime⟩
noncomputable def split : SplitData 1066889 where
  t0 := Elkies28.K28Z035.datum905.translatedRoot
  t1 := Elkies28.K28Z035.datum906.translatedRoot
  t2 := Elkies28.K28Z035.datum907.translatedRoot
  exponent := Elkies28.K28Z035.datum905.exponent
  root0 := Elkies28.K28Z035.datum905.root
  root1 := Elkies28.K28Z035.datum906.root
  root2 := Elkies28.K28Z035.datum907.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147589)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83322, by decide⟩ ⟨83323, by decide⟩ ⟨83324, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147589) = [(83322, 2), (83323, 2), (83324, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum905 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum906 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum907 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum905 (mem416 Elkies28.K28Z035.datum905 hm0) ⟨83322, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum906 (mem416 Elkies28.K28Z035.datum906 hm1) ⟨83323, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum907 (mem416 Elkies28.K28Z035.datum907 hm2) ⟨83324, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147589

namespace Row147590
local instance : Fact (Nat.Prime 1067159) := ⟨Elkies28.K28Z035.datum922.prime⟩
noncomputable def split : SplitData 1067159 where
  t0 := Elkies28.K28Z035.datum922.translatedRoot
  t1 := Elkies28.K28Z035.datum923.translatedRoot
  t2 := Elkies28.K28Z035.datum924.translatedRoot
  exponent := Elkies28.K28Z035.datum922.exponent
  root0 := Elkies28.K28Z035.datum922.root
  root1 := Elkies28.K28Z035.datum923.root
  root2 := Elkies28.K28Z035.datum924.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147590)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83339, by decide⟩ ⟨83340, by decide⟩ ⟨83341, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147590) = [(83339, 2), (83340, 2), (83341, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum922 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum923 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum924 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum922 (mem416 Elkies28.K28Z035.datum922 hm0) ⟨83339, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum923 (mem416 Elkies28.K28Z035.datum923 hm1) ⟨83340, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum924 (mem416 Elkies28.K28Z035.datum924 hm2) ⟨83341, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147590

namespace Row147591
local instance : Fact (Nat.Prime 1067293) := ⟨Elkies28.K28Z035.datum928.prime⟩
noncomputable def split : SplitData 1067293 where
  t0 := Elkies28.K28Z035.datum928.translatedRoot
  t1 := Elkies28.K28Z035.datum929.translatedRoot
  t2 := Elkies28.K28Z035.datum930.translatedRoot
  exponent := Elkies28.K28Z035.datum928.exponent
  root0 := Elkies28.K28Z035.datum928.root
  root1 := Elkies28.K28Z035.datum929.root
  root2 := Elkies28.K28Z035.datum930.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147591)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83345, by decide⟩ ⟨83346, by decide⟩ ⟨83347, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147591) = [(83345, 2), (83346, 2), (83347, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum928 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum929 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum930 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum928 (mem416 Elkies28.K28Z035.datum928 hm0) ⟨83345, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum929 (mem416 Elkies28.K28Z035.datum929 hm1) ⟨83346, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum930 (mem416 Elkies28.K28Z035.datum930 hm2) ⟨83347, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147591

namespace Row147592
local instance : Fact (Nat.Prime 1067471) := ⟨Elkies28.K28Z035.datum942.prime⟩
noncomputable def split : SplitData 1067471 where
  t0 := Elkies28.K28Z035.datum942.translatedRoot
  t1 := Elkies28.K28Z035.datum943.translatedRoot
  t2 := Elkies28.K28Z035.datum944.translatedRoot
  exponent := Elkies28.K28Z035.datum942.exponent
  root0 := Elkies28.K28Z035.datum942.root
  root1 := Elkies28.K28Z035.datum943.root
  root2 := Elkies28.K28Z035.datum944.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147592)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83359, by decide⟩ ⟨83360, by decide⟩ ⟨83361, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147592) = [(83359, 2), (83360, 2), (83361, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum942 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum943 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum944 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum942 (mem416 Elkies28.K28Z035.datum942 hm0) ⟨83359, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum943 (mem416 Elkies28.K28Z035.datum943 hm1) ⟨83360, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum944 (mem416 Elkies28.K28Z035.datum944 hm2) ⟨83361, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147592

namespace Row147593
local instance : Fact (Nat.Prime 1067611) := ⟨Elkies28.K28Z035.datum952.prime⟩
noncomputable def split : SplitData 1067611 where
  t0 := Elkies28.K28Z035.datum952.translatedRoot
  t1 := Elkies28.K28Z035.datum953.translatedRoot
  t2 := Elkies28.K28Z035.datum954.translatedRoot
  exponent := Elkies28.K28Z035.datum952.exponent
  root0 := Elkies28.K28Z035.datum952.root
  root1 := Elkies28.K28Z035.datum953.root
  root2 := Elkies28.K28Z035.datum954.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147593)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83369, by decide⟩ ⟨83370, by decide⟩ ⟨83371, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147593) = [(83369, 2), (83370, 2), (83371, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum952 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum953 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum954 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum952 (mem416 Elkies28.K28Z035.datum952 hm0) ⟨83369, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum953 (mem416 Elkies28.K28Z035.datum953 hm1) ⟨83370, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum954 (mem416 Elkies28.K28Z035.datum954 hm2) ⟨83371, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147593

namespace Row147594
local instance : Fact (Nat.Prime 1067639) := ⟨Elkies28.K28Z035.datum956.prime⟩
noncomputable def split : SplitData 1067639 where
  t0 := Elkies28.K28Z035.datum956.translatedRoot
  t1 := Elkies28.K28Z035.datum957.translatedRoot
  t2 := Elkies28.K28Z035.datum958.translatedRoot
  exponent := Elkies28.K28Z035.datum956.exponent
  root0 := Elkies28.K28Z035.datum956.root
  root1 := Elkies28.K28Z035.datum957.root
  root2 := Elkies28.K28Z035.datum958.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147594)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83373, by decide⟩ ⟨83374, by decide⟩ ⟨83375, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147594) = [(83373, 2), (83374, 2), (83375, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum956 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum957 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum958 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum956 (mem416 Elkies28.K28Z035.datum956 hm0) ⟨83373, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum957 (mem416 Elkies28.K28Z035.datum957 hm1) ⟨83374, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum958 (mem416 Elkies28.K28Z035.datum958 hm2) ⟨83375, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147594

namespace Row147595
local instance : Fact (Nat.Prime 1067669) := ⟨Elkies28.K28Z035.datum959.prime⟩
noncomputable def split : SplitData 1067669 where
  t0 := Elkies28.K28Z035.datum959.translatedRoot
  t1 := Elkies28.K28Z035.datum960.translatedRoot
  t2 := Elkies28.K28Z035.datum961.translatedRoot
  exponent := Elkies28.K28Z035.datum959.exponent
  root0 := Elkies28.K28Z035.datum959.root
  root1 := Elkies28.K28Z035.datum960.root
  root2 := Elkies28.K28Z035.datum961.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147595)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83376, by decide⟩ ⟨83377, by decide⟩ ⟨83378, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147595) = [(83376, 2), (83377, 2), (83378, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum959 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum960 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum961 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum959 (mem416 Elkies28.K28Z035.datum959 hm0) ⟨83376, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum960 (mem416 Elkies28.K28Z035.datum960 hm1) ⟨83377, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum961 (mem416 Elkies28.K28Z035.datum961 hm2) ⟨83378, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147595

namespace Row147596
local instance : Fact (Nat.Prime 1067837) := ⟨Elkies28.K28Z035.datum967.prime⟩
noncomputable def split : SplitData 1067837 where
  t0 := Elkies28.K28Z035.datum967.translatedRoot
  t1 := Elkies28.K28Z035.datum968.translatedRoot
  t2 := Elkies28.K28Z035.datum969.translatedRoot
  exponent := Elkies28.K28Z035.datum967.exponent
  root0 := Elkies28.K28Z035.datum967.root
  root1 := Elkies28.K28Z035.datum968.root
  root2 := Elkies28.K28Z035.datum969.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147596)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83384, by decide⟩ ⟨83385, by decide⟩ ⟨83386, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147596) = [(83384, 2), (83385, 2), (83386, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum967 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum968 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum969 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum967 (mem416 Elkies28.K28Z035.datum967 hm0) ⟨83384, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum968 (mem416 Elkies28.K28Z035.datum968 hm1) ⟨83385, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum969 (mem416 Elkies28.K28Z035.datum969 hm2) ⟨83386, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147596

namespace Row147597
local instance : Fact (Nat.Prime 1068247) := ⟨Elkies28.K28Z035.datum981.prime⟩
noncomputable def split : SplitData 1068247 where
  t0 := Elkies28.K28Z035.datum981.translatedRoot
  t1 := Elkies28.K28Z035.datum982.translatedRoot
  t2 := Elkies28.K28Z035.datum983.translatedRoot
  exponent := Elkies28.K28Z035.datum981.exponent
  root0 := Elkies28.K28Z035.datum981.root
  root1 := Elkies28.K28Z035.datum982.root
  root2 := Elkies28.K28Z035.datum983.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147597)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83398, by decide⟩ ⟨83399, by decide⟩ ⟨83400, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147597) = [(83398, 2), (83399, 2), (83400, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum981 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum982 ∈ Elkies28.K28C416.rawData := by simp [Elkies28.K28C416.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum983 ∈ Elkies28.K28C417.rawData := by simp [Elkies28.K28C417.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum981 (mem416 Elkies28.K28Z035.datum981 hm0) ⟨83398, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum982 (mem416 Elkies28.K28Z035.datum982 hm1) ⟨83399, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum983 (mem417 Elkies28.K28Z035.datum983 hm2) ⟨83400, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147597

namespace Row147598
local instance : Fact (Nat.Prime 1068329) := ⟨Elkies28.K28Z035.datum989.prime⟩
noncomputable def split : SplitData 1068329 where
  t0 := Elkies28.K28Z035.datum989.translatedRoot
  t1 := Elkies28.K28Z035.datum990.translatedRoot
  t2 := Elkies28.K28Z035.datum991.translatedRoot
  exponent := Elkies28.K28Z035.datum989.exponent
  root0 := Elkies28.K28Z035.datum989.root
  root1 := Elkies28.K28Z035.datum990.root
  root2 := Elkies28.K28Z035.datum991.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147598)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83406, by decide⟩ ⟨83407, by decide⟩ ⟨83408, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147598) = [(83406, 2), (83407, 2), (83408, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum989 ∈ Elkies28.K28C417.rawData := by simp [Elkies28.K28C417.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum990 ∈ Elkies28.K28C417.rawData := by simp [Elkies28.K28C417.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum991 ∈ Elkies28.K28C417.rawData := by simp [Elkies28.K28C417.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum989 (mem417 Elkies28.K28Z035.datum989 hm0) ⟨83406, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum990 (mem417 Elkies28.K28Z035.datum990 hm1) ⟨83407, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum991 (mem417 Elkies28.K28Z035.datum991 hm2) ⟨83408, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147598

namespace Row147599
local instance : Fact (Nat.Prime 1068497) := ⟨Elkies28.K28Z035.datum996.prime⟩
noncomputable def split : SplitData 1068497 where
  t0 := Elkies28.K28Z035.datum996.translatedRoot
  t1 := Elkies28.K28Z035.datum997.translatedRoot
  t2 := Elkies28.K28Z035.datum998.translatedRoot
  exponent := Elkies28.K28Z035.datum996.exponent
  root0 := Elkies28.K28Z035.datum996.root
  root1 := Elkies28.K28Z035.datum997.root
  root2 := Elkies28.K28Z035.datum998.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147599)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83413, by decide⟩ ⟨83414, by decide⟩ ⟨83415, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147599) = [(83413, 2), (83414, 2), (83415, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum996 ∈ Elkies28.K28C417.rawData := by simp [Elkies28.K28C417.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum997 ∈ Elkies28.K28C417.rawData := by simp [Elkies28.K28C417.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum998 ∈ Elkies28.K28C417.rawData := by simp [Elkies28.K28C417.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum996 (mem417 Elkies28.K28Z035.datum996 hm0) ⟨83413, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum997 (mem417 Elkies28.K28Z035.datum997 hm1) ⟨83414, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z035.datum998 (mem417 Elkies28.K28Z035.datum998 hm2) ⟨83415, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147599

namespace Row147600
local instance : Fact (Nat.Prime 1068499) := ⟨Elkies28.K28Z035.datum999.prime⟩
noncomputable def split : SplitData 1068499 where
  t0 := Elkies28.K28Z035.datum999.translatedRoot
  t1 := Elkies28.K28Z036.datum000.translatedRoot
  t2 := Elkies28.K28Z036.datum001.translatedRoot
  exponent := Elkies28.K28Z035.datum999.exponent
  root0 := Elkies28.K28Z035.datum999.root
  root1 := Elkies28.K28Z036.datum000.root
  root2 := Elkies28.K28Z036.datum001.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147600)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83416, by decide⟩ ⟨83417, by decide⟩ ⟨83418, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147600) = [(83416, 2), (83417, 2), (83418, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum999 ∈ Elkies28.K28C417.rawData := by simp [Elkies28.K28C417.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum000 ∈ Elkies28.K28C417.rawData := by simp [Elkies28.K28C417.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum001 ∈ Elkies28.K28C417.rawData := by simp [Elkies28.K28C417.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z035.datum999 (mem417 Elkies28.K28Z035.datum999 hm0) ⟨83416, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum000 (mem417 Elkies28.K28Z036.datum000 hm1) ⟨83417, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum001 (mem417 Elkies28.K28Z036.datum001 hm2) ⟨83418, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147600

namespace Row147601
local instance : Fact (Nat.Prime 1068631) := ⟨Elkies28.K28Z036.datum007.prime⟩
noncomputable def split : SplitData 1068631 where
  t0 := Elkies28.K28Z036.datum007.translatedRoot
  t1 := Elkies28.K28Z036.datum008.translatedRoot
  t2 := Elkies28.K28Z036.datum009.translatedRoot
  exponent := Elkies28.K28Z036.datum007.exponent
  root0 := Elkies28.K28Z036.datum007.root
  root1 := Elkies28.K28Z036.datum008.root
  root2 := Elkies28.K28Z036.datum009.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147601)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83424, by decide⟩ ⟨83425, by decide⟩ ⟨83426, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147601) = [(83424, 2), (83425, 2), (83426, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum007 ∈ Elkies28.K28C417.rawData := by simp [Elkies28.K28C417.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum008 ∈ Elkies28.K28C417.rawData := by simp [Elkies28.K28C417.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum009 ∈ Elkies28.K28C417.rawData := by simp [Elkies28.K28C417.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum007 (mem417 Elkies28.K28Z036.datum007 hm0) ⟨83424, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum008 (mem417 Elkies28.K28Z036.datum008 hm1) ⟨83425, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum009 (mem417 Elkies28.K28Z036.datum009 hm2) ⟨83426, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147601

namespace Row147602
local instance : Fact (Nat.Prime 1068701) := ⟨Elkies28.K28Z036.datum010.prime⟩
noncomputable def split : SplitData 1068701 where
  t0 := Elkies28.K28Z036.datum010.translatedRoot
  t1 := Elkies28.K28Z036.datum011.translatedRoot
  t2 := Elkies28.K28Z036.datum012.translatedRoot
  exponent := Elkies28.K28Z036.datum010.exponent
  root0 := Elkies28.K28Z036.datum010.root
  root1 := Elkies28.K28Z036.datum011.root
  root2 := Elkies28.K28Z036.datum012.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147602)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83427, by decide⟩ ⟨83428, by decide⟩ ⟨83429, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147602) = [(83427, 2), (83428, 2), (83429, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum010 ∈ Elkies28.K28C417.rawData := by simp [Elkies28.K28C417.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum011 ∈ Elkies28.K28C417.rawData := by simp [Elkies28.K28C417.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum012 ∈ Elkies28.K28C417.rawData := by simp [Elkies28.K28C417.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum010 (mem417 Elkies28.K28Z036.datum010 hm0) ⟨83427, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum011 (mem417 Elkies28.K28Z036.datum011 hm1) ⟨83428, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum012 (mem417 Elkies28.K28Z036.datum012 hm2) ⟨83429, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147602

namespace Row147603
local instance : Fact (Nat.Prime 1068871) := ⟨Elkies28.K28Z036.datum025.prime⟩
noncomputable def split : SplitData 1068871 where
  t0 := Elkies28.K28Z036.datum025.translatedRoot
  t1 := Elkies28.K28Z036.datum026.translatedRoot
  t2 := Elkies28.K28Z036.datum027.translatedRoot
  exponent := Elkies28.K28Z036.datum025.exponent
  root0 := Elkies28.K28Z036.datum025.root
  root1 := Elkies28.K28Z036.datum026.root
  root2 := Elkies28.K28Z036.datum027.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147603)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83442, by decide⟩ ⟨83443, by decide⟩ ⟨83444, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147603) = [(83442, 2), (83443, 2), (83444, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum025 ∈ Elkies28.K28C417.rawData := by simp [Elkies28.K28C417.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum026 ∈ Elkies28.K28C417.rawData := by simp [Elkies28.K28C417.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum027 ∈ Elkies28.K28C417.rawData := by simp [Elkies28.K28C417.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum025 (mem417 Elkies28.K28Z036.datum025 hm0) ⟨83442, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum026 (mem417 Elkies28.K28Z036.datum026 hm1) ⟨83443, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum027 (mem417 Elkies28.K28Z036.datum027 hm2) ⟨83444, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147603

namespace Row147604
local instance : Fact (Nat.Prime 1069099) := ⟨Elkies28.K28Z036.datum035.prime⟩
noncomputable def split : SplitData 1069099 where
  t0 := Elkies28.K28Z036.datum035.translatedRoot
  t1 := Elkies28.K28Z036.datum036.translatedRoot
  t2 := Elkies28.K28Z036.datum037.translatedRoot
  exponent := Elkies28.K28Z036.datum035.exponent
  root0 := Elkies28.K28Z036.datum035.root
  root1 := Elkies28.K28Z036.datum036.root
  root2 := Elkies28.K28Z036.datum037.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147604)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83452, by decide⟩ ⟨83453, by decide⟩ ⟨83454, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147604) = [(83452, 2), (83453, 2), (83454, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum035 ∈ Elkies28.K28C417.rawData := by simp [Elkies28.K28C417.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum036 ∈ Elkies28.K28C417.rawData := by simp [Elkies28.K28C417.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum037 ∈ Elkies28.K28C417.rawData := by simp [Elkies28.K28C417.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum035 (mem417 Elkies28.K28Z036.datum035 hm0) ⟨83452, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum036 (mem417 Elkies28.K28Z036.datum036 hm1) ⟨83453, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum037 (mem417 Elkies28.K28Z036.datum037 hm2) ⟨83454, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147604

namespace Row147605
local instance : Fact (Nat.Prime 1069127) := ⟨Elkies28.K28Z036.datum038.prime⟩
noncomputable def split : SplitData 1069127 where
  t0 := Elkies28.K28Z036.datum038.translatedRoot
  t1 := Elkies28.K28Z036.datum039.translatedRoot
  t2 := Elkies28.K28Z036.datum040.translatedRoot
  exponent := Elkies28.K28Z036.datum038.exponent
  root0 := Elkies28.K28Z036.datum038.root
  root1 := Elkies28.K28Z036.datum039.root
  root2 := Elkies28.K28Z036.datum040.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147605)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83455, by decide⟩ ⟨83456, by decide⟩ ⟨83457, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147605) = [(83455, 2), (83456, 2), (83457, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum038 ∈ Elkies28.K28C417.rawData := by simp [Elkies28.K28C417.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum039 ∈ Elkies28.K28C417.rawData := by simp [Elkies28.K28C417.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum040 ∈ Elkies28.K28C417.rawData := by simp [Elkies28.K28C417.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum038 (mem417 Elkies28.K28Z036.datum038 hm0) ⟨83455, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum039 (mem417 Elkies28.K28Z036.datum039 hm1) ⟨83456, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum040 (mem417 Elkies28.K28Z036.datum040 hm2) ⟨83457, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147605

namespace Row147606
local instance : Fact (Nat.Prime 1069171) := ⟨Elkies28.K28Z036.datum042.prime⟩
noncomputable def split : SplitData 1069171 where
  t0 := Elkies28.K28Z036.datum042.translatedRoot
  t1 := Elkies28.K28Z036.datum043.translatedRoot
  t2 := Elkies28.K28Z036.datum044.translatedRoot
  exponent := Elkies28.K28Z036.datum042.exponent
  root0 := Elkies28.K28Z036.datum042.root
  root1 := Elkies28.K28Z036.datum043.root
  root2 := Elkies28.K28Z036.datum044.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147606)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83459, by decide⟩ ⟨83460, by decide⟩ ⟨83461, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147606) = [(83459, 2), (83460, 2), (83461, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum042 ∈ Elkies28.K28C417.rawData := by simp [Elkies28.K28C417.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum043 ∈ Elkies28.K28C417.rawData := by simp [Elkies28.K28C417.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum044 ∈ Elkies28.K28C417.rawData := by simp [Elkies28.K28C417.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum042 (mem417 Elkies28.K28Z036.datum042 hm0) ⟨83459, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum043 (mem417 Elkies28.K28Z036.datum043 hm1) ⟨83460, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum044 (mem417 Elkies28.K28Z036.datum044 hm2) ⟨83461, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147606

namespace Row147607
local instance : Fact (Nat.Prime 1069303) := ⟨Elkies28.K28Z036.datum052.prime⟩
noncomputable def split : SplitData 1069303 where
  t0 := Elkies28.K28Z036.datum052.translatedRoot
  t1 := Elkies28.K28Z036.datum053.translatedRoot
  t2 := Elkies28.K28Z036.datum054.translatedRoot
  exponent := Elkies28.K28Z036.datum052.exponent
  root0 := Elkies28.K28Z036.datum052.root
  root1 := Elkies28.K28Z036.datum053.root
  root2 := Elkies28.K28Z036.datum054.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147607)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83469, by decide⟩ ⟨83470, by decide⟩ ⟨83471, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147607) = [(83469, 2), (83470, 2), (83471, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum052 ∈ Elkies28.K28C417.rawData := by simp [Elkies28.K28C417.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum053 ∈ Elkies28.K28C417.rawData := by simp [Elkies28.K28C417.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum054 ∈ Elkies28.K28C417.rawData := by simp [Elkies28.K28C417.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum052 (mem417 Elkies28.K28Z036.datum052 hm0) ⟨83469, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum053 (mem417 Elkies28.K28Z036.datum053 hm1) ⟨83470, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum054 (mem417 Elkies28.K28Z036.datum054 hm2) ⟨83471, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147607

namespace Row147608
local instance : Fact (Nat.Prime 1069379) := ⟨Elkies28.K28Z036.datum057.prime⟩
noncomputable def split : SplitData 1069379 where
  t0 := Elkies28.K28Z036.datum057.translatedRoot
  t1 := Elkies28.K28Z036.datum058.translatedRoot
  t2 := Elkies28.K28Z036.datum059.translatedRoot
  exponent := Elkies28.K28Z036.datum057.exponent
  root0 := Elkies28.K28Z036.datum057.root
  root1 := Elkies28.K28Z036.datum058.root
  root2 := Elkies28.K28Z036.datum059.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147608)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83474, by decide⟩ ⟨83475, by decide⟩ ⟨83476, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147608) = [(83474, 2), (83475, 2), (83476, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum057 ∈ Elkies28.K28C417.rawData := by simp [Elkies28.K28C417.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum058 ∈ Elkies28.K28C417.rawData := by simp [Elkies28.K28C417.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum059 ∈ Elkies28.K28C417.rawData := by simp [Elkies28.K28C417.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum057 (mem417 Elkies28.K28Z036.datum057 hm0) ⟨83474, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum058 (mem417 Elkies28.K28Z036.datum058 hm1) ⟨83475, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum059 (mem417 Elkies28.K28Z036.datum059 hm2) ⟨83476, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147608

namespace Row147609
local instance : Fact (Nat.Prime 1069561) := ⟨Elkies28.K28Z036.datum072.prime⟩
noncomputable def split : SplitData 1069561 where
  t0 := Elkies28.K28Z036.datum072.translatedRoot
  t1 := Elkies28.K28Z036.datum073.translatedRoot
  t2 := Elkies28.K28Z036.datum074.translatedRoot
  exponent := Elkies28.K28Z036.datum072.exponent
  root0 := Elkies28.K28Z036.datum072.root
  root1 := Elkies28.K28Z036.datum073.root
  root2 := Elkies28.K28Z036.datum074.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147609)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83489, by decide⟩ ⟨83490, by decide⟩ ⟨83491, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147609) = [(83489, 2), (83490, 2), (83491, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum072 ∈ Elkies28.K28C417.rawData := by simp [Elkies28.K28C417.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum073 ∈ Elkies28.K28C417.rawData := by simp [Elkies28.K28C417.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum074 ∈ Elkies28.K28C417.rawData := by simp [Elkies28.K28C417.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum072 (mem417 Elkies28.K28Z036.datum072 hm0) ⟨83489, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum073 (mem417 Elkies28.K28Z036.datum073 hm1) ⟨83490, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum074 (mem417 Elkies28.K28Z036.datum074 hm2) ⟨83491, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147609

namespace Row147610
local instance : Fact (Nat.Prime 1069573) := ⟨Elkies28.K28Z036.datum076.prime⟩
noncomputable def split : SplitData 1069573 where
  t0 := Elkies28.K28Z036.datum076.translatedRoot
  t1 := Elkies28.K28Z036.datum077.translatedRoot
  t2 := Elkies28.K28Z036.datum078.translatedRoot
  exponent := Elkies28.K28Z036.datum076.exponent
  root0 := Elkies28.K28Z036.datum076.root
  root1 := Elkies28.K28Z036.datum077.root
  root2 := Elkies28.K28Z036.datum078.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147610)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83493, by decide⟩ ⟨83494, by decide⟩ ⟨83495, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147610) = [(83493, 2), (83494, 2), (83495, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum076 ∈ Elkies28.K28C417.rawData := by simp [Elkies28.K28C417.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum077 ∈ Elkies28.K28C417.rawData := by simp [Elkies28.K28C417.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum078 ∈ Elkies28.K28C417.rawData := by simp [Elkies28.K28C417.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum076 (mem417 Elkies28.K28Z036.datum076 hm0) ⟨83493, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum077 (mem417 Elkies28.K28Z036.datum077 hm1) ⟨83494, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum078 (mem417 Elkies28.K28Z036.datum078 hm2) ⟨83495, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147610

namespace Row147611
local instance : Fact (Nat.Prime 1069639) := ⟨Elkies28.K28Z036.datum084.prime⟩
noncomputable def split : SplitData 1069639 where
  t0 := Elkies28.K28Z036.datum084.translatedRoot
  t1 := Elkies28.K28Z036.datum085.translatedRoot
  t2 := Elkies28.K28Z036.datum086.translatedRoot
  exponent := Elkies28.K28Z036.datum084.exponent
  root0 := Elkies28.K28Z036.datum084.root
  root1 := Elkies28.K28Z036.datum085.root
  root2 := Elkies28.K28Z036.datum086.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147611)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83501, by decide⟩ ⟨83502, by decide⟩ ⟨83503, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147611) = [(83501, 2), (83502, 2), (83503, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum084 ∈ Elkies28.K28C417.rawData := by simp [Elkies28.K28C417.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum085 ∈ Elkies28.K28C417.rawData := by simp [Elkies28.K28C417.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum086 ∈ Elkies28.K28C417.rawData := by simp [Elkies28.K28C417.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum084 (mem417 Elkies28.K28Z036.datum084 hm0) ⟨83501, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum085 (mem417 Elkies28.K28Z036.datum085 hm1) ⟨83502, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum086 (mem417 Elkies28.K28Z036.datum086 hm2) ⟨83503, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147611

namespace Row147612
local instance : Fact (Nat.Prime 1069697) := ⟨Elkies28.K28Z036.datum089.prime⟩
noncomputable def split : SplitData 1069697 where
  t0 := Elkies28.K28Z036.datum089.translatedRoot
  t1 := Elkies28.K28Z036.datum090.translatedRoot
  t2 := Elkies28.K28Z036.datum091.translatedRoot
  exponent := Elkies28.K28Z036.datum089.exponent
  root0 := Elkies28.K28Z036.datum089.root
  root1 := Elkies28.K28Z036.datum090.root
  root2 := Elkies28.K28Z036.datum091.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147612)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83506, by decide⟩ ⟨83507, by decide⟩ ⟨83508, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147612) = [(83506, 2), (83507, 2), (83508, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum089 ∈ Elkies28.K28C417.rawData := by simp [Elkies28.K28C417.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum090 ∈ Elkies28.K28C417.rawData := by simp [Elkies28.K28C417.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum091 ∈ Elkies28.K28C417.rawData := by simp [Elkies28.K28C417.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum089 (mem417 Elkies28.K28Z036.datum089 hm0) ⟨83506, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum090 (mem417 Elkies28.K28Z036.datum090 hm1) ⟨83507, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum091 (mem417 Elkies28.K28Z036.datum091 hm2) ⟨83508, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147612

namespace Row147613
local instance : Fact (Nat.Prime 1069811) := ⟨Elkies28.K28Z036.datum094.prime⟩
noncomputable def split : SplitData 1069811 where
  t0 := Elkies28.K28Z036.datum094.translatedRoot
  t1 := Elkies28.K28Z036.datum095.translatedRoot
  t2 := Elkies28.K28Z036.datum096.translatedRoot
  exponent := Elkies28.K28Z036.datum094.exponent
  root0 := Elkies28.K28Z036.datum094.root
  root1 := Elkies28.K28Z036.datum095.root
  root2 := Elkies28.K28Z036.datum096.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147613)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83511, by decide⟩ ⟨83512, by decide⟩ ⟨83513, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147613) = [(83511, 2), (83512, 2), (83513, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum094 ∈ Elkies28.K28C417.rawData := by simp [Elkies28.K28C417.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum095 ∈ Elkies28.K28C417.rawData := by simp [Elkies28.K28C417.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum096 ∈ Elkies28.K28C417.rawData := by simp [Elkies28.K28C417.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum094 (mem417 Elkies28.K28Z036.datum094 hm0) ⟨83511, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum095 (mem417 Elkies28.K28Z036.datum095 hm1) ⟨83512, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum096 (mem417 Elkies28.K28Z036.datum096 hm2) ⟨83513, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147613

namespace Row147614
local instance : Fact (Nat.Prime 1069927) := ⟨Elkies28.K28Z036.datum100.prime⟩
noncomputable def split : SplitData 1069927 where
  t0 := Elkies28.K28Z036.datum100.translatedRoot
  t1 := Elkies28.K28Z036.datum101.translatedRoot
  t2 := Elkies28.K28Z036.datum102.translatedRoot
  exponent := Elkies28.K28Z036.datum100.exponent
  root0 := Elkies28.K28Z036.datum100.root
  root1 := Elkies28.K28Z036.datum101.root
  root2 := Elkies28.K28Z036.datum102.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147614)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83517, by decide⟩ ⟨83518, by decide⟩ ⟨83519, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147614) = [(83517, 2), (83518, 2), (83519, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum100 ∈ Elkies28.K28C417.rawData := by simp [Elkies28.K28C417.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum101 ∈ Elkies28.K28C417.rawData := by simp [Elkies28.K28C417.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum102 ∈ Elkies28.K28C417.rawData := by simp [Elkies28.K28C417.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum100 (mem417 Elkies28.K28Z036.datum100 hm0) ⟨83517, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum101 (mem417 Elkies28.K28Z036.datum101 hm1) ⟨83518, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum102 (mem417 Elkies28.K28Z036.datum102 hm2) ⟨83519, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147614

namespace Row147615
local instance : Fact (Nat.Prime 1070081) := ⟨Elkies28.K28Z036.datum112.prime⟩
noncomputable def split : SplitData 1070081 where
  t0 := Elkies28.K28Z036.datum112.translatedRoot
  t1 := Elkies28.K28Z036.datum113.translatedRoot
  t2 := Elkies28.K28Z036.datum114.translatedRoot
  exponent := Elkies28.K28Z036.datum112.exponent
  root0 := Elkies28.K28Z036.datum112.root
  root1 := Elkies28.K28Z036.datum113.root
  root2 := Elkies28.K28Z036.datum114.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147615)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83529, by decide⟩ ⟨83530, by decide⟩ ⟨83531, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147615) = [(83529, 2), (83530, 2), (83531, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum112 ∈ Elkies28.K28C417.rawData := by simp [Elkies28.K28C417.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum113 ∈ Elkies28.K28C417.rawData := by simp [Elkies28.K28C417.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum114 ∈ Elkies28.K28C417.rawData := by simp [Elkies28.K28C417.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum112 (mem417 Elkies28.K28Z036.datum112 hm0) ⟨83529, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum113 (mem417 Elkies28.K28Z036.datum113 hm1) ⟨83530, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum114 (mem417 Elkies28.K28Z036.datum114 hm2) ⟨83531, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147615

namespace Row147616
local instance : Fact (Nat.Prime 1070093) := ⟨Elkies28.K28Z036.datum115.prime⟩
noncomputable def split : SplitData 1070093 where
  t0 := Elkies28.K28Z036.datum115.translatedRoot
  t1 := Elkies28.K28Z036.datum116.translatedRoot
  t2 := Elkies28.K28Z036.datum117.translatedRoot
  exponent := Elkies28.K28Z036.datum115.exponent
  root0 := Elkies28.K28Z036.datum115.root
  root1 := Elkies28.K28Z036.datum116.root
  root2 := Elkies28.K28Z036.datum117.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147616)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83532, by decide⟩ ⟨83533, by decide⟩ ⟨83534, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147616) = [(83532, 2), (83533, 2), (83534, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum115 ∈ Elkies28.K28C417.rawData := by simp [Elkies28.K28C417.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum116 ∈ Elkies28.K28C417.rawData := by simp [Elkies28.K28C417.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum117 ∈ Elkies28.K28C417.rawData := by simp [Elkies28.K28C417.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum115 (mem417 Elkies28.K28Z036.datum115 hm0) ⟨83532, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum116 (mem417 Elkies28.K28Z036.datum116 hm1) ⟨83533, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum117 (mem417 Elkies28.K28Z036.datum117 hm2) ⟨83534, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147616

namespace Row147617
local instance : Fact (Nat.Prime 1070131) := ⟨Elkies28.K28Z036.datum118.prime⟩
noncomputable def split : SplitData 1070131 where
  t0 := Elkies28.K28Z036.datum118.translatedRoot
  t1 := Elkies28.K28Z036.datum119.translatedRoot
  t2 := Elkies28.K28Z036.datum120.translatedRoot
  exponent := Elkies28.K28Z036.datum118.exponent
  root0 := Elkies28.K28Z036.datum118.root
  root1 := Elkies28.K28Z036.datum119.root
  root2 := Elkies28.K28Z036.datum120.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147617)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83535, by decide⟩ ⟨83536, by decide⟩ ⟨83537, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147617) = [(83535, 2), (83536, 2), (83537, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum118 ∈ Elkies28.K28C417.rawData := by simp [Elkies28.K28C417.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum119 ∈ Elkies28.K28C417.rawData := by simp [Elkies28.K28C417.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum120 ∈ Elkies28.K28C417.rawData := by simp [Elkies28.K28C417.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum118 (mem417 Elkies28.K28Z036.datum118 hm0) ⟨83535, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum119 (mem417 Elkies28.K28Z036.datum119 hm1) ⟨83536, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum120 (mem417 Elkies28.K28Z036.datum120 hm2) ⟨83537, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147617

namespace Row147618
local instance : Fact (Nat.Prime 1070323) := ⟨Elkies28.K28Z036.datum130.prime⟩
noncomputable def split : SplitData 1070323 where
  t0 := Elkies28.K28Z036.datum130.translatedRoot
  t1 := Elkies28.K28Z036.datum131.translatedRoot
  t2 := Elkies28.K28Z036.datum132.translatedRoot
  exponent := Elkies28.K28Z036.datum130.exponent
  root0 := Elkies28.K28Z036.datum130.root
  root1 := Elkies28.K28Z036.datum131.root
  root2 := Elkies28.K28Z036.datum132.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147618)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83547, by decide⟩ ⟨83548, by decide⟩ ⟨83549, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147618) = [(83547, 2), (83548, 2), (83549, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum130 ∈ Elkies28.K28C417.rawData := by simp [Elkies28.K28C417.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum131 ∈ Elkies28.K28C417.rawData := by simp [Elkies28.K28C417.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum132 ∈ Elkies28.K28C417.rawData := by simp [Elkies28.K28C417.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum130 (mem417 Elkies28.K28Z036.datum130 hm0) ⟨83547, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum131 (mem417 Elkies28.K28Z036.datum131 hm1) ⟨83548, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum132 (mem417 Elkies28.K28Z036.datum132 hm2) ⟨83549, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147618

namespace Row147619
local instance : Fact (Nat.Prime 1070621) := ⟨Elkies28.K28Z036.datum151.prime⟩
noncomputable def split : SplitData 1070621 where
  t0 := Elkies28.K28Z036.datum151.translatedRoot
  t1 := Elkies28.K28Z036.datum152.translatedRoot
  t2 := Elkies28.K28Z036.datum153.translatedRoot
  exponent := Elkies28.K28Z036.datum151.exponent
  root0 := Elkies28.K28Z036.datum151.root
  root1 := Elkies28.K28Z036.datum152.root
  root2 := Elkies28.K28Z036.datum153.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147619)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83568, by decide⟩ ⟨83569, by decide⟩ ⟨83570, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147619) = [(83568, 2), (83569, 2), (83570, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum151 ∈ Elkies28.K28C417.rawData := by simp [Elkies28.K28C417.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum152 ∈ Elkies28.K28C417.rawData := by simp [Elkies28.K28C417.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum153 ∈ Elkies28.K28C417.rawData := by simp [Elkies28.K28C417.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum151 (mem417 Elkies28.K28Z036.datum151 hm0) ⟨83568, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum152 (mem417 Elkies28.K28Z036.datum152 hm1) ⟨83569, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum153 (mem417 Elkies28.K28Z036.datum153 hm2) ⟨83570, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147619

namespace Row147620
local instance : Fact (Nat.Prime 1070753) := ⟨Elkies28.K28Z036.datum157.prime⟩
noncomputable def split : SplitData 1070753 where
  t0 := Elkies28.K28Z036.datum157.translatedRoot
  t1 := Elkies28.K28Z036.datum158.translatedRoot
  t2 := Elkies28.K28Z036.datum159.translatedRoot
  exponent := Elkies28.K28Z036.datum157.exponent
  root0 := Elkies28.K28Z036.datum157.root
  root1 := Elkies28.K28Z036.datum158.root
  root2 := Elkies28.K28Z036.datum159.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147620)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83574, by decide⟩ ⟨83575, by decide⟩ ⟨83576, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147620) = [(83574, 2), (83575, 2), (83576, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum157 ∈ Elkies28.K28C417.rawData := by simp [Elkies28.K28C417.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum158 ∈ Elkies28.K28C417.rawData := by simp [Elkies28.K28C417.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum159 ∈ Elkies28.K28C417.rawData := by simp [Elkies28.K28C417.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum157 (mem417 Elkies28.K28Z036.datum157 hm0) ⟨83574, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum158 (mem417 Elkies28.K28Z036.datum158 hm1) ⟨83575, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum159 (mem417 Elkies28.K28Z036.datum159 hm2) ⟨83576, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147620

namespace Row147621
local instance : Fact (Nat.Prime 1070843) := ⟨Elkies28.K28Z036.datum164.prime⟩
noncomputable def split : SplitData 1070843 where
  t0 := Elkies28.K28Z036.datum164.translatedRoot
  t1 := Elkies28.K28Z036.datum165.translatedRoot
  t2 := Elkies28.K28Z036.datum166.translatedRoot
  exponent := Elkies28.K28Z036.datum164.exponent
  root0 := Elkies28.K28Z036.datum164.root
  root1 := Elkies28.K28Z036.datum165.root
  root2 := Elkies28.K28Z036.datum166.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147621)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83581, by decide⟩ ⟨83582, by decide⟩ ⟨83583, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147621) = [(83581, 2), (83582, 2), (83583, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum164 ∈ Elkies28.K28C417.rawData := by simp [Elkies28.K28C417.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum165 ∈ Elkies28.K28C417.rawData := by simp [Elkies28.K28C417.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum166 ∈ Elkies28.K28C417.rawData := by simp [Elkies28.K28C417.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum164 (mem417 Elkies28.K28Z036.datum164 hm0) ⟨83581, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum165 (mem417 Elkies28.K28Z036.datum165 hm1) ⟨83582, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum166 (mem417 Elkies28.K28Z036.datum166 hm2) ⟨83583, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147621

namespace Row147622
local instance : Fact (Nat.Prime 1070933) := ⟨Elkies28.K28Z036.datum170.prime⟩
noncomputable def split : SplitData 1070933 where
  t0 := Elkies28.K28Z036.datum170.translatedRoot
  t1 := Elkies28.K28Z036.datum171.translatedRoot
  t2 := Elkies28.K28Z036.datum172.translatedRoot
  exponent := Elkies28.K28Z036.datum170.exponent
  root0 := Elkies28.K28Z036.datum170.root
  root1 := Elkies28.K28Z036.datum171.root
  root2 := Elkies28.K28Z036.datum172.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147622)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83587, by decide⟩ ⟨83588, by decide⟩ ⟨83589, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147622) = [(83587, 2), (83588, 2), (83589, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum170 ∈ Elkies28.K28C417.rawData := by simp [Elkies28.K28C417.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum171 ∈ Elkies28.K28C417.rawData := by simp [Elkies28.K28C417.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum172 ∈ Elkies28.K28C417.rawData := by simp [Elkies28.K28C417.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum170 (mem417 Elkies28.K28Z036.datum170 hm0) ⟨83587, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum171 (mem417 Elkies28.K28Z036.datum171 hm1) ⟨83588, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum172 (mem417 Elkies28.K28Z036.datum172 hm2) ⟨83589, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147622

namespace Row147623
local instance : Fact (Nat.Prime 1070947) := ⟨Elkies28.K28Z036.datum173.prime⟩
noncomputable def split : SplitData 1070947 where
  t0 := Elkies28.K28Z036.datum173.translatedRoot
  t1 := Elkies28.K28Z036.datum174.translatedRoot
  t2 := Elkies28.K28Z036.datum175.translatedRoot
  exponent := Elkies28.K28Z036.datum173.exponent
  root0 := Elkies28.K28Z036.datum173.root
  root1 := Elkies28.K28Z036.datum174.root
  root2 := Elkies28.K28Z036.datum175.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147623)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83590, by decide⟩ ⟨83591, by decide⟩ ⟨83592, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147623) = [(83590, 2), (83591, 2), (83592, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum173 ∈ Elkies28.K28C417.rawData := by simp [Elkies28.K28C417.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum174 ∈ Elkies28.K28C417.rawData := by simp [Elkies28.K28C417.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum175 ∈ Elkies28.K28C417.rawData := by simp [Elkies28.K28C417.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum173 (mem417 Elkies28.K28Z036.datum173 hm0) ⟨83590, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum174 (mem417 Elkies28.K28Z036.datum174 hm1) ⟨83591, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum175 (mem417 Elkies28.K28Z036.datum175 hm2) ⟨83592, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147623

namespace Row147624
local instance : Fact (Nat.Prime 1071067) := ⟨Elkies28.K28Z036.datum179.prime⟩
noncomputable def split : SplitData 1071067 where
  t0 := Elkies28.K28Z036.datum179.translatedRoot
  t1 := Elkies28.K28Z036.datum180.translatedRoot
  t2 := Elkies28.K28Z036.datum181.translatedRoot
  exponent := Elkies28.K28Z036.datum179.exponent
  root0 := Elkies28.K28Z036.datum179.root
  root1 := Elkies28.K28Z036.datum180.root
  root2 := Elkies28.K28Z036.datum181.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147624)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83596, by decide⟩ ⟨83597, by decide⟩ ⟨83598, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147624) = [(83596, 2), (83597, 2), (83598, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum179 ∈ Elkies28.K28C417.rawData := by simp [Elkies28.K28C417.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum180 ∈ Elkies28.K28C417.rawData := by simp [Elkies28.K28C417.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum181 ∈ Elkies28.K28C417.rawData := by simp [Elkies28.K28C417.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum179 (mem417 Elkies28.K28Z036.datum179 hm0) ⟨83596, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum180 (mem417 Elkies28.K28Z036.datum180 hm1) ⟨83597, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum181 (mem417 Elkies28.K28Z036.datum181 hm2) ⟨83598, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147624

namespace Row147625
local instance : Fact (Nat.Prime 1071139) := ⟨Elkies28.K28Z036.datum183.prime⟩
noncomputable def split : SplitData 1071139 where
  t0 := Elkies28.K28Z036.datum183.translatedRoot
  t1 := Elkies28.K28Z036.datum184.translatedRoot
  t2 := Elkies28.K28Z036.datum185.translatedRoot
  exponent := Elkies28.K28Z036.datum183.exponent
  root0 := Elkies28.K28Z036.datum183.root
  root1 := Elkies28.K28Z036.datum184.root
  root2 := Elkies28.K28Z036.datum185.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147625)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83600, by decide⟩ ⟨83601, by decide⟩ ⟨83602, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147625) = [(83600, 2), (83601, 2), (83602, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum183 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum184 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum185 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum183 (mem418 Elkies28.K28Z036.datum183 hm0) ⟨83600, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum184 (mem418 Elkies28.K28Z036.datum184 hm1) ⟨83601, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum185 (mem418 Elkies28.K28Z036.datum185 hm2) ⟨83602, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147625

namespace Row147626
local instance : Fact (Nat.Prime 1071181) := ⟨Elkies28.K28Z036.datum189.prime⟩
noncomputable def split : SplitData 1071181 where
  t0 := Elkies28.K28Z036.datum189.translatedRoot
  t1 := Elkies28.K28Z036.datum190.translatedRoot
  t2 := Elkies28.K28Z036.datum191.translatedRoot
  exponent := Elkies28.K28Z036.datum189.exponent
  root0 := Elkies28.K28Z036.datum189.root
  root1 := Elkies28.K28Z036.datum190.root
  root2 := Elkies28.K28Z036.datum191.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147626)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83606, by decide⟩ ⟨83607, by decide⟩ ⟨83608, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147626) = [(83606, 2), (83607, 2), (83608, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum189 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum190 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum191 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum189 (mem418 Elkies28.K28Z036.datum189 hm0) ⟨83606, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum190 (mem418 Elkies28.K28Z036.datum190 hm1) ⟨83607, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum191 (mem418 Elkies28.K28Z036.datum191 hm2) ⟨83608, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147626

namespace Row147627
local instance : Fact (Nat.Prime 1071601) := ⟨Elkies28.K28Z036.datum214.prime⟩
noncomputable def split : SplitData 1071601 where
  t0 := Elkies28.K28Z036.datum214.translatedRoot
  t1 := Elkies28.K28Z036.datum215.translatedRoot
  t2 := Elkies28.K28Z036.datum216.translatedRoot
  exponent := Elkies28.K28Z036.datum214.exponent
  root0 := Elkies28.K28Z036.datum214.root
  root1 := Elkies28.K28Z036.datum215.root
  root2 := Elkies28.K28Z036.datum216.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147627)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83631, by decide⟩ ⟨83632, by decide⟩ ⟨83633, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147627) = [(83631, 2), (83632, 2), (83633, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum214 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum215 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum216 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum214 (mem418 Elkies28.K28Z036.datum214 hm0) ⟨83631, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum215 (mem418 Elkies28.K28Z036.datum215 hm1) ⟨83632, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum216 (mem418 Elkies28.K28Z036.datum216 hm2) ⟨83633, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147627

namespace Row147628
local instance : Fact (Nat.Prime 1071659) := ⟨Elkies28.K28Z036.datum218.prime⟩
noncomputable def split : SplitData 1071659 where
  t0 := Elkies28.K28Z036.datum218.translatedRoot
  t1 := Elkies28.K28Z036.datum219.translatedRoot
  t2 := Elkies28.K28Z036.datum220.translatedRoot
  exponent := Elkies28.K28Z036.datum218.exponent
  root0 := Elkies28.K28Z036.datum218.root
  root1 := Elkies28.K28Z036.datum219.root
  root2 := Elkies28.K28Z036.datum220.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147628)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83635, by decide⟩ ⟨83636, by decide⟩ ⟨83637, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147628) = [(83635, 2), (83636, 2), (83637, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum218 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum219 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum220 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum218 (mem418 Elkies28.K28Z036.datum218 hm0) ⟨83635, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum219 (mem418 Elkies28.K28Z036.datum219 hm1) ⟨83636, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum220 (mem418 Elkies28.K28Z036.datum220 hm2) ⟨83637, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147628

namespace Row147629
local instance : Fact (Nat.Prime 1071761) := ⟨Elkies28.K28Z036.datum225.prime⟩
noncomputable def split : SplitData 1071761 where
  t0 := Elkies28.K28Z036.datum225.translatedRoot
  t1 := Elkies28.K28Z036.datum226.translatedRoot
  t2 := Elkies28.K28Z036.datum227.translatedRoot
  exponent := Elkies28.K28Z036.datum225.exponent
  root0 := Elkies28.K28Z036.datum225.root
  root1 := Elkies28.K28Z036.datum226.root
  root2 := Elkies28.K28Z036.datum227.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147629)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83642, by decide⟩ ⟨83643, by decide⟩ ⟨83644, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147629) = [(83642, 2), (83643, 2), (83644, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum225 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum226 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum227 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum225 (mem418 Elkies28.K28Z036.datum225 hm0) ⟨83642, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum226 (mem418 Elkies28.K28Z036.datum226 hm1) ⟨83643, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum227 (mem418 Elkies28.K28Z036.datum227 hm2) ⟨83644, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147629

namespace Row147630
local instance : Fact (Nat.Prime 1071943) := ⟨Elkies28.K28Z036.datum236.prime⟩
noncomputable def split : SplitData 1071943 where
  t0 := Elkies28.K28Z036.datum236.translatedRoot
  t1 := Elkies28.K28Z036.datum237.translatedRoot
  t2 := Elkies28.K28Z036.datum238.translatedRoot
  exponent := Elkies28.K28Z036.datum236.exponent
  root0 := Elkies28.K28Z036.datum236.root
  root1 := Elkies28.K28Z036.datum237.root
  root2 := Elkies28.K28Z036.datum238.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147630)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83653, by decide⟩ ⟨83654, by decide⟩ ⟨83655, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147630) = [(83653, 2), (83654, 2), (83655, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum236 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum237 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum238 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum236 (mem418 Elkies28.K28Z036.datum236 hm0) ⟨83653, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum237 (mem418 Elkies28.K28Z036.datum237 hm1) ⟨83654, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum238 (mem418 Elkies28.K28Z036.datum238 hm2) ⟨83655, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147630

namespace Row147631
local instance : Fact (Nat.Prime 1072009) := ⟨Elkies28.K28Z036.datum242.prime⟩
noncomputable def split : SplitData 1072009 where
  t0 := Elkies28.K28Z036.datum242.translatedRoot
  t1 := Elkies28.K28Z036.datum243.translatedRoot
  t2 := Elkies28.K28Z036.datum244.translatedRoot
  exponent := Elkies28.K28Z036.datum242.exponent
  root0 := Elkies28.K28Z036.datum242.root
  root1 := Elkies28.K28Z036.datum243.root
  root2 := Elkies28.K28Z036.datum244.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147631)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83659, by decide⟩ ⟨83660, by decide⟩ ⟨83661, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147631) = [(83659, 2), (83660, 2), (83661, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum242 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum243 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum244 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum242 (mem418 Elkies28.K28Z036.datum242 hm0) ⟨83659, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum243 (mem418 Elkies28.K28Z036.datum243 hm1) ⟨83660, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum244 (mem418 Elkies28.K28Z036.datum244 hm2) ⟨83661, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147631

namespace Row147632
local instance : Fact (Nat.Prime 1072039) := ⟨Elkies28.K28Z036.datum245.prime⟩
noncomputable def split : SplitData 1072039 where
  t0 := Elkies28.K28Z036.datum245.translatedRoot
  t1 := Elkies28.K28Z036.datum246.translatedRoot
  t2 := Elkies28.K28Z036.datum247.translatedRoot
  exponent := Elkies28.K28Z036.datum245.exponent
  root0 := Elkies28.K28Z036.datum245.root
  root1 := Elkies28.K28Z036.datum246.root
  root2 := Elkies28.K28Z036.datum247.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147632)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83662, by decide⟩ ⟨83663, by decide⟩ ⟨83664, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147632) = [(83662, 2), (83663, 2), (83664, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum245 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum246 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum247 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum245 (mem418 Elkies28.K28Z036.datum245 hm0) ⟨83662, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum246 (mem418 Elkies28.K28Z036.datum246 hm1) ⟨83663, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum247 (mem418 Elkies28.K28Z036.datum247 hm2) ⟨83664, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147632

namespace Row147633
local instance : Fact (Nat.Prime 1072163) := ⟨Elkies28.K28Z036.datum250.prime⟩
noncomputable def split : SplitData 1072163 where
  t0 := Elkies28.K28Z036.datum250.translatedRoot
  t1 := Elkies28.K28Z036.datum251.translatedRoot
  t2 := Elkies28.K28Z036.datum252.translatedRoot
  exponent := Elkies28.K28Z036.datum250.exponent
  root0 := Elkies28.K28Z036.datum250.root
  root1 := Elkies28.K28Z036.datum251.root
  root2 := Elkies28.K28Z036.datum252.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147633)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83667, by decide⟩ ⟨83668, by decide⟩ ⟨83669, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147633) = [(83667, 2), (83668, 2), (83669, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum250 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum251 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum252 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum250 (mem418 Elkies28.K28Z036.datum250 hm0) ⟨83667, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum251 (mem418 Elkies28.K28Z036.datum251 hm1) ⟨83668, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum252 (mem418 Elkies28.K28Z036.datum252 hm2) ⟨83669, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147633

namespace Row147634
local instance : Fact (Nat.Prime 1072187) := ⟨Elkies28.K28Z036.datum253.prime⟩
noncomputable def split : SplitData 1072187 where
  t0 := Elkies28.K28Z036.datum253.translatedRoot
  t1 := Elkies28.K28Z036.datum254.translatedRoot
  t2 := Elkies28.K28Z036.datum255.translatedRoot
  exponent := Elkies28.K28Z036.datum253.exponent
  root0 := Elkies28.K28Z036.datum253.root
  root1 := Elkies28.K28Z036.datum254.root
  root2 := Elkies28.K28Z036.datum255.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147634)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83670, by decide⟩ ⟨83671, by decide⟩ ⟨83672, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147634) = [(83670, 2), (83671, 2), (83672, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum253 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum254 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum255 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum253 (mem418 Elkies28.K28Z036.datum253 hm0) ⟨83670, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum254 (mem418 Elkies28.K28Z036.datum254 hm1) ⟨83671, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum255 (mem418 Elkies28.K28Z036.datum255 hm2) ⟨83672, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147634

namespace Row147635
local instance : Fact (Nat.Prime 1072213) := ⟨Elkies28.K28Z036.datum257.prime⟩
noncomputable def split : SplitData 1072213 where
  t0 := Elkies28.K28Z036.datum257.translatedRoot
  t1 := Elkies28.K28Z036.datum258.translatedRoot
  t2 := Elkies28.K28Z036.datum259.translatedRoot
  exponent := Elkies28.K28Z036.datum257.exponent
  root0 := Elkies28.K28Z036.datum257.root
  root1 := Elkies28.K28Z036.datum258.root
  root2 := Elkies28.K28Z036.datum259.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147635)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83674, by decide⟩ ⟨83675, by decide⟩ ⟨83676, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147635) = [(83674, 2), (83675, 2), (83676, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum257 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum258 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum259 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum257 (mem418 Elkies28.K28Z036.datum257 hm0) ⟨83674, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum258 (mem418 Elkies28.K28Z036.datum258 hm1) ⟨83675, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum259 (mem418 Elkies28.K28Z036.datum259 hm2) ⟨83676, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147635

namespace Row147636
local instance : Fact (Nat.Prime 1072339) := ⟨Elkies28.K28Z036.datum262.prime⟩
noncomputable def split : SplitData 1072339 where
  t0 := Elkies28.K28Z036.datum262.translatedRoot
  t1 := Elkies28.K28Z036.datum263.translatedRoot
  t2 := Elkies28.K28Z036.datum264.translatedRoot
  exponent := Elkies28.K28Z036.datum262.exponent
  root0 := Elkies28.K28Z036.datum262.root
  root1 := Elkies28.K28Z036.datum263.root
  root2 := Elkies28.K28Z036.datum264.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147636)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83679, by decide⟩ ⟨83680, by decide⟩ ⟨83681, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147636) = [(83679, 2), (83680, 2), (83681, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum262 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum263 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum264 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum262 (mem418 Elkies28.K28Z036.datum262 hm0) ⟨83679, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum263 (mem418 Elkies28.K28Z036.datum263 hm1) ⟨83680, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum264 (mem418 Elkies28.K28Z036.datum264 hm2) ⟨83681, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147636

namespace Row147637
local instance : Fact (Nat.Prime 1072373) := ⟨Elkies28.K28Z036.datum267.prime⟩
noncomputable def split : SplitData 1072373 where
  t0 := Elkies28.K28Z036.datum267.translatedRoot
  t1 := Elkies28.K28Z036.datum268.translatedRoot
  t2 := Elkies28.K28Z036.datum269.translatedRoot
  exponent := Elkies28.K28Z036.datum267.exponent
  root0 := Elkies28.K28Z036.datum267.root
  root1 := Elkies28.K28Z036.datum268.root
  root2 := Elkies28.K28Z036.datum269.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147637)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83684, by decide⟩ ⟨83685, by decide⟩ ⟨83686, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147637) = [(83684, 2), (83685, 2), (83686, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum267 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum268 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum269 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum267 (mem418 Elkies28.K28Z036.datum267 hm0) ⟨83684, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum268 (mem418 Elkies28.K28Z036.datum268 hm1) ⟨83685, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum269 (mem418 Elkies28.K28Z036.datum269 hm2) ⟨83686, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147637

namespace Row147638
local instance : Fact (Nat.Prime 1072429) := ⟨Elkies28.K28Z036.datum270.prime⟩
noncomputable def split : SplitData 1072429 where
  t0 := Elkies28.K28Z036.datum270.translatedRoot
  t1 := Elkies28.K28Z036.datum271.translatedRoot
  t2 := Elkies28.K28Z036.datum272.translatedRoot
  exponent := Elkies28.K28Z036.datum270.exponent
  root0 := Elkies28.K28Z036.datum270.root
  root1 := Elkies28.K28Z036.datum271.root
  root2 := Elkies28.K28Z036.datum272.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147638)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83687, by decide⟩ ⟨83688, by decide⟩ ⟨83689, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147638) = [(83687, 2), (83688, 2), (83689, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum270 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum271 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum272 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum270 (mem418 Elkies28.K28Z036.datum270 hm0) ⟨83687, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum271 (mem418 Elkies28.K28Z036.datum271 hm1) ⟨83688, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum272 (mem418 Elkies28.K28Z036.datum272 hm2) ⟨83689, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147638

namespace Row147639
local instance : Fact (Nat.Prime 1072471) := ⟨Elkies28.K28Z036.datum275.prime⟩
noncomputable def split : SplitData 1072471 where
  t0 := Elkies28.K28Z036.datum275.translatedRoot
  t1 := Elkies28.K28Z036.datum276.translatedRoot
  t2 := Elkies28.K28Z036.datum277.translatedRoot
  exponent := Elkies28.K28Z036.datum275.exponent
  root0 := Elkies28.K28Z036.datum275.root
  root1 := Elkies28.K28Z036.datum276.root
  root2 := Elkies28.K28Z036.datum277.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147639)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83692, by decide⟩ ⟨83693, by decide⟩ ⟨83694, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147639) = [(83692, 2), (83693, 2), (83694, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum275 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum276 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum277 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum275 (mem418 Elkies28.K28Z036.datum275 hm0) ⟨83692, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum276 (mem418 Elkies28.K28Z036.datum276 hm1) ⟨83693, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum277 (mem418 Elkies28.K28Z036.datum277 hm2) ⟨83694, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147639

namespace Row147640
local instance : Fact (Nat.Prime 1072517) := ⟨Elkies28.K28Z036.datum278.prime⟩
noncomputable def split : SplitData 1072517 where
  t0 := Elkies28.K28Z036.datum278.translatedRoot
  t1 := Elkies28.K28Z036.datum279.translatedRoot
  t2 := Elkies28.K28Z036.datum280.translatedRoot
  exponent := Elkies28.K28Z036.datum278.exponent
  root0 := Elkies28.K28Z036.datum278.root
  root1 := Elkies28.K28Z036.datum279.root
  root2 := Elkies28.K28Z036.datum280.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147640)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83695, by decide⟩ ⟨83696, by decide⟩ ⟨83697, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147640) = [(83695, 2), (83696, 2), (83697, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum278 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum279 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum280 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum278 (mem418 Elkies28.K28Z036.datum278 hm0) ⟨83695, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum279 (mem418 Elkies28.K28Z036.datum279 hm1) ⟨83696, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum280 (mem418 Elkies28.K28Z036.datum280 hm2) ⟨83697, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147640

namespace Row147641
local instance : Fact (Nat.Prime 1072957) := ⟨Elkies28.K28Z036.datum298.prime⟩
noncomputable def split : SplitData 1072957 where
  t0 := Elkies28.K28Z036.datum298.translatedRoot
  t1 := Elkies28.K28Z036.datum299.translatedRoot
  t2 := Elkies28.K28Z036.datum300.translatedRoot
  exponent := Elkies28.K28Z036.datum298.exponent
  root0 := Elkies28.K28Z036.datum298.root
  root1 := Elkies28.K28Z036.datum299.root
  root2 := Elkies28.K28Z036.datum300.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147641)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83715, by decide⟩ ⟨83716, by decide⟩ ⟨83717, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147641) = [(83715, 2), (83716, 2), (83717, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum298 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum299 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum300 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum298 (mem418 Elkies28.K28Z036.datum298 hm0) ⟨83715, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum299 (mem418 Elkies28.K28Z036.datum299 hm1) ⟨83716, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum300 (mem418 Elkies28.K28Z036.datum300 hm2) ⟨83717, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147641

namespace Row147642
local instance : Fact (Nat.Prime 1072969) := ⟨Elkies28.K28Z036.datum302.prime⟩
noncomputable def split : SplitData 1072969 where
  t0 := Elkies28.K28Z036.datum302.translatedRoot
  t1 := Elkies28.K28Z036.datum303.translatedRoot
  t2 := Elkies28.K28Z036.datum304.translatedRoot
  exponent := Elkies28.K28Z036.datum302.exponent
  root0 := Elkies28.K28Z036.datum302.root
  root1 := Elkies28.K28Z036.datum303.root
  root2 := Elkies28.K28Z036.datum304.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147642)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83719, by decide⟩ ⟨83720, by decide⟩ ⟨83721, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147642) = [(83719, 2), (83720, 2), (83721, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum302 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum303 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum304 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum302 (mem418 Elkies28.K28Z036.datum302 hm0) ⟨83719, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum303 (mem418 Elkies28.K28Z036.datum303 hm1) ⟨83720, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum304 (mem418 Elkies28.K28Z036.datum304 hm2) ⟨83721, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147642

namespace Row147643
local instance : Fact (Nat.Prime 1073089) := ⟨Elkies28.K28Z036.datum308.prime⟩
noncomputable def split : SplitData 1073089 where
  t0 := Elkies28.K28Z036.datum308.translatedRoot
  t1 := Elkies28.K28Z036.datum309.translatedRoot
  t2 := Elkies28.K28Z036.datum310.translatedRoot
  exponent := Elkies28.K28Z036.datum308.exponent
  root0 := Elkies28.K28Z036.datum308.root
  root1 := Elkies28.K28Z036.datum309.root
  root2 := Elkies28.K28Z036.datum310.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147643)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83725, by decide⟩ ⟨83726, by decide⟩ ⟨83727, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147643) = [(83725, 2), (83726, 2), (83727, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum308 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum309 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum310 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum308 (mem418 Elkies28.K28Z036.datum308 hm0) ⟨83725, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum309 (mem418 Elkies28.K28Z036.datum309 hm1) ⟨83726, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum310 (mem418 Elkies28.K28Z036.datum310 hm2) ⟨83727, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147643

namespace Row147644
local instance : Fact (Nat.Prime 1073143) := ⟨Elkies28.K28Z036.datum312.prime⟩
noncomputable def split : SplitData 1073143 where
  t0 := Elkies28.K28Z036.datum312.translatedRoot
  t1 := Elkies28.K28Z036.datum313.translatedRoot
  t2 := Elkies28.K28Z036.datum314.translatedRoot
  exponent := Elkies28.K28Z036.datum312.exponent
  root0 := Elkies28.K28Z036.datum312.root
  root1 := Elkies28.K28Z036.datum313.root
  root2 := Elkies28.K28Z036.datum314.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147644)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83729, by decide⟩ ⟨83730, by decide⟩ ⟨83731, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147644) = [(83729, 2), (83730, 2), (83731, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum312 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum313 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum314 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum312 (mem418 Elkies28.K28Z036.datum312 hm0) ⟨83729, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum313 (mem418 Elkies28.K28Z036.datum313 hm1) ⟨83730, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum314 (mem418 Elkies28.K28Z036.datum314 hm2) ⟨83731, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147644

namespace Row147645
local instance : Fact (Nat.Prime 1073209) := ⟨Elkies28.K28Z036.datum317.prime⟩
noncomputable def split : SplitData 1073209 where
  t0 := Elkies28.K28Z036.datum317.translatedRoot
  t1 := Elkies28.K28Z036.datum318.translatedRoot
  t2 := Elkies28.K28Z036.datum319.translatedRoot
  exponent := Elkies28.K28Z036.datum317.exponent
  root0 := Elkies28.K28Z036.datum317.root
  root1 := Elkies28.K28Z036.datum318.root
  root2 := Elkies28.K28Z036.datum319.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147645)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83734, by decide⟩ ⟨83735, by decide⟩ ⟨83736, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147645) = [(83734, 2), (83735, 2), (83736, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum317 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum318 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum319 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum317 (mem418 Elkies28.K28Z036.datum317 hm0) ⟨83734, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum318 (mem418 Elkies28.K28Z036.datum318 hm1) ⟨83735, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum319 (mem418 Elkies28.K28Z036.datum319 hm2) ⟨83736, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147645

namespace Row147646
local instance : Fact (Nat.Prime 1073239) := ⟨Elkies28.K28Z036.datum321.prime⟩
noncomputable def split : SplitData 1073239 where
  t0 := Elkies28.K28Z036.datum321.translatedRoot
  t1 := Elkies28.K28Z036.datum322.translatedRoot
  t2 := Elkies28.K28Z036.datum323.translatedRoot
  exponent := Elkies28.K28Z036.datum321.exponent
  root0 := Elkies28.K28Z036.datum321.root
  root1 := Elkies28.K28Z036.datum322.root
  root2 := Elkies28.K28Z036.datum323.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147646)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83738, by decide⟩ ⟨83739, by decide⟩ ⟨83740, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147646) = [(83738, 2), (83739, 2), (83740, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum321 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum322 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum323 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum321 (mem418 Elkies28.K28Z036.datum321 hm0) ⟨83738, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum322 (mem418 Elkies28.K28Z036.datum322 hm1) ⟨83739, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum323 (mem418 Elkies28.K28Z036.datum323 hm2) ⟨83740, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147646

namespace Row147647
local instance : Fact (Nat.Prime 1073263) := ⟨Elkies28.K28Z036.datum325.prime⟩
noncomputable def split : SplitData 1073263 where
  t0 := Elkies28.K28Z036.datum325.translatedRoot
  t1 := Elkies28.K28Z036.datum326.translatedRoot
  t2 := Elkies28.K28Z036.datum327.translatedRoot
  exponent := Elkies28.K28Z036.datum325.exponent
  root0 := Elkies28.K28Z036.datum325.root
  root1 := Elkies28.K28Z036.datum326.root
  root2 := Elkies28.K28Z036.datum327.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147647)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83742, by decide⟩ ⟨83743, by decide⟩ ⟨83744, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147647) = [(83742, 2), (83743, 2), (83744, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum325 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum326 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum327 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum325 (mem418 Elkies28.K28Z036.datum325 hm0) ⟨83742, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum326 (mem418 Elkies28.K28Z036.datum326 hm1) ⟨83743, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum327 (mem418 Elkies28.K28Z036.datum327 hm2) ⟨83744, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147647

def part000 : List (Fin 149155) := [rowFin 147548, rowFin 147549, rowFin 147550, rowFin 147551, rowFin 147552, rowFin 147553, rowFin 147554, rowFin 147555, rowFin 147556, rowFin 147557]

def part001 : List (Fin 149155) := [rowFin 147558, rowFin 147559, rowFin 147560, rowFin 147561, rowFin 147562, rowFin 147563, rowFin 147564, rowFin 147565, rowFin 147566, rowFin 147567]

def part002 : List (Fin 149155) := [rowFin 147568, rowFin 147569, rowFin 147570, rowFin 147571, rowFin 147572, rowFin 147573, rowFin 147574, rowFin 147575, rowFin 147576, rowFin 147577]

def part003 : List (Fin 149155) := [rowFin 147578, rowFin 147579, rowFin 147580, rowFin 147581, rowFin 147582, rowFin 147583, rowFin 147584, rowFin 147585, rowFin 147586, rowFin 147587]

def part004 : List (Fin 149155) := [rowFin 147588, rowFin 147589, rowFin 147590, rowFin 147591, rowFin 147592, rowFin 147593, rowFin 147594, rowFin 147595, rowFin 147596, rowFin 147597]

def part005 : List (Fin 149155) := [rowFin 147598, rowFin 147599, rowFin 147600, rowFin 147601, rowFin 147602, rowFin 147603, rowFin 147604, rowFin 147605, rowFin 147606, rowFin 147607]

def part006 : List (Fin 149155) := [rowFin 147608, rowFin 147609, rowFin 147610, rowFin 147611, rowFin 147612, rowFin 147613, rowFin 147614, rowFin 147615, rowFin 147616, rowFin 147617]

def part007 : List (Fin 149155) := [rowFin 147618, rowFin 147619, rowFin 147620, rowFin 147621, rowFin 147622, rowFin 147623, rowFin 147624, rowFin 147625, rowFin 147626, rowFin 147627]

def part008 : List (Fin 149155) := [rowFin 147628, rowFin 147629, rowFin 147630, rowFin 147631, rowFin 147632, rowFin 147633, rowFin 147634, rowFin 147635, rowFin 147636, rowFin 147637]

def part009 : List (Fin 149155) := [rowFin 147638, rowFin 147639, rowFin 147640, rowFin 147641, rowFin 147642, rowFin 147643, rowFin 147644, rowFin 147645, rowFin 147646, rowFin 147647]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147548.done (And.intro Row147549.done (And.intro Row147550.done (And.intro Row147551.done (And.intro Row147552.done (And.intro Row147553.done (And.intro Row147554.done (And.intro Row147555.done (And.intro Row147556.done (Row147557.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147558.done (And.intro Row147559.done (And.intro Row147560.done (And.intro Row147561.done (And.intro Row147562.done (And.intro Row147563.done (And.intro Row147564.done (And.intro Row147565.done (And.intro Row147566.done (Row147567.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147568.done (And.intro Row147569.done (And.intro Row147570.done (And.intro Row147571.done (And.intro Row147572.done (And.intro Row147573.done (And.intro Row147574.done (And.intro Row147575.done (And.intro Row147576.done (Row147577.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147578.done (And.intro Row147579.done (And.intro Row147580.done (And.intro Row147581.done (And.intro Row147582.done (And.intro Row147583.done (And.intro Row147584.done (And.intro Row147585.done (And.intro Row147586.done (Row147587.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147588.done (And.intro Row147589.done (And.intro Row147590.done (And.intro Row147591.done (And.intro Row147592.done (And.intro Row147593.done (And.intro Row147594.done (And.intro Row147595.done (And.intro Row147596.done (Row147597.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147598.done (And.intro Row147599.done (And.intro Row147600.done (And.intro Row147601.done (And.intro Row147602.done (And.intro Row147603.done (And.intro Row147604.done (And.intro Row147605.done (And.intro Row147606.done (Row147607.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147608.done (And.intro Row147609.done (And.intro Row147610.done (And.intro Row147611.done (And.intro Row147612.done (And.intro Row147613.done (And.intro Row147614.done (And.intro Row147615.done (And.intro Row147616.done (Row147617.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147618.done (And.intro Row147619.done (And.intro Row147620.done (And.intro Row147621.done (And.intro Row147622.done (And.intro Row147623.done (And.intro Row147624.done (And.intro Row147625.done (And.intro Row147626.done (Row147627.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147628.done (And.intro Row147629.done (And.intro Row147630.done (And.intro Row147631.done (And.intro Row147632.done (And.intro Row147633.done (And.intro Row147634.done (And.intro Row147635.done (And.intro Row147636.done (Row147637.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147638.done (And.intro Row147639.done (And.intro Row147640.done (And.intro Row147641.done (And.intro Row147642.done (And.intro Row147643.done (And.intro Row147644.done (And.intro Row147645.done (And.intro Row147646.done (Row147647.done)))))))))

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
end Elkies28.ScalarShards.G140
