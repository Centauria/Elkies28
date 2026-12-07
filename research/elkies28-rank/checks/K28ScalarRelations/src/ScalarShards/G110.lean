import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Z018

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G110
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem327 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C327.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N005.rawData,
    Elkies28.K28T00N040.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))

private lemma mem328 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C328.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N005.rawData,
    Elkies28.K28T00N041.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))))))))))))))))

private lemma mem329 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C329.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N005.rawData,
    Elkies28.K28T00N041.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))))

private lemma mem330 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C330.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N005.rawData,
    Elkies28.K28T00N041.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))

namespace Row144548
local instance : Fact (Nat.Prime 822607) := ⟨Elkies28.K28Z018.datum009.prime⟩
noncomputable def split : SplitData 822607 where
  t0 := Elkies28.K28Z018.datum009.translatedRoot
  t1 := Elkies28.K28Z018.datum010.translatedRoot
  t2 := Elkies28.K28Z018.datum011.translatedRoot
  exponent := Elkies28.K28Z018.datum009.exponent
  root0 := Elkies28.K28Z018.datum009.root
  root1 := Elkies28.K28Z018.datum010.root
  root2 := Elkies28.K28Z018.datum011.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144548)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65426, by decide⟩ ⟨65427, by decide⟩ ⟨65428, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144548) = [(65426, 2), (65427, 2), (65428, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum009 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum010 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum011 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum009 (mem327 Elkies28.K28Z018.datum009 hm0) ⟨65426, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum010 (mem327 Elkies28.K28Z018.datum010 hm1) ⟨65427, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum011 (mem327 Elkies28.K28Z018.datum011 hm2) ⟨65428, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144548

namespace Row144549
local instance : Fact (Nat.Prime 822611) := ⟨Elkies28.K28Z018.datum012.prime⟩
noncomputable def split : SplitData 822611 where
  t0 := Elkies28.K28Z018.datum012.translatedRoot
  t1 := Elkies28.K28Z018.datum013.translatedRoot
  t2 := Elkies28.K28Z018.datum014.translatedRoot
  exponent := Elkies28.K28Z018.datum012.exponent
  root0 := Elkies28.K28Z018.datum012.root
  root1 := Elkies28.K28Z018.datum013.root
  root2 := Elkies28.K28Z018.datum014.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144549)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65429, by decide⟩ ⟨65430, by decide⟩ ⟨65431, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144549) = [(65429, 2), (65430, 2), (65431, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum012 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum013 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum014 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum012 (mem327 Elkies28.K28Z018.datum012 hm0) ⟨65429, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum013 (mem327 Elkies28.K28Z018.datum013 hm1) ⟨65430, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum014 (mem327 Elkies28.K28Z018.datum014 hm2) ⟨65431, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144549

namespace Row144550
local instance : Fact (Nat.Prime 822673) := ⟨Elkies28.K28Z018.datum018.prime⟩
noncomputable def split : SplitData 822673 where
  t0 := Elkies28.K28Z018.datum018.translatedRoot
  t1 := Elkies28.K28Z018.datum019.translatedRoot
  t2 := Elkies28.K28Z018.datum020.translatedRoot
  exponent := Elkies28.K28Z018.datum018.exponent
  root0 := Elkies28.K28Z018.datum018.root
  root1 := Elkies28.K28Z018.datum019.root
  root2 := Elkies28.K28Z018.datum020.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144550)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65435, by decide⟩ ⟨65436, by decide⟩ ⟨65437, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144550) = [(65435, 2), (65436, 2), (65437, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum018 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum019 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum020 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum018 (mem327 Elkies28.K28Z018.datum018 hm0) ⟨65435, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum019 (mem327 Elkies28.K28Z018.datum019 hm1) ⟨65436, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum020 (mem327 Elkies28.K28Z018.datum020 hm2) ⟨65437, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144550

namespace Row144551
local instance : Fact (Nat.Prime 822683) := ⟨Elkies28.K28Z018.datum021.prime⟩
noncomputable def split : SplitData 822683 where
  t0 := Elkies28.K28Z018.datum021.translatedRoot
  t1 := Elkies28.K28Z018.datum022.translatedRoot
  t2 := Elkies28.K28Z018.datum023.translatedRoot
  exponent := Elkies28.K28Z018.datum021.exponent
  root0 := Elkies28.K28Z018.datum021.root
  root1 := Elkies28.K28Z018.datum022.root
  root2 := Elkies28.K28Z018.datum023.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144551)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65438, by decide⟩ ⟨65439, by decide⟩ ⟨65440, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144551) = [(65438, 2), (65439, 2), (65440, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum021 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum022 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum023 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum021 (mem327 Elkies28.K28Z018.datum021 hm0) ⟨65438, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum022 (mem327 Elkies28.K28Z018.datum022 hm1) ⟨65439, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum023 (mem327 Elkies28.K28Z018.datum023 hm2) ⟨65440, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144551

namespace Row144552
local instance : Fact (Nat.Prime 822721) := ⟨Elkies28.K28Z018.datum025.prime⟩
noncomputable def split : SplitData 822721 where
  t0 := Elkies28.K28Z018.datum025.translatedRoot
  t1 := Elkies28.K28Z018.datum026.translatedRoot
  t2 := Elkies28.K28Z018.datum027.translatedRoot
  exponent := Elkies28.K28Z018.datum025.exponent
  root0 := Elkies28.K28Z018.datum025.root
  root1 := Elkies28.K28Z018.datum026.root
  root2 := Elkies28.K28Z018.datum027.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144552)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65442, by decide⟩ ⟨65443, by decide⟩ ⟨65444, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144552) = [(65442, 2), (65443, 2), (65444, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum025 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum026 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum027 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum025 (mem327 Elkies28.K28Z018.datum025 hm0) ⟨65442, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum026 (mem327 Elkies28.K28Z018.datum026 hm1) ⟨65443, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum027 (mem327 Elkies28.K28Z018.datum027 hm2) ⟨65444, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144552

namespace Row144553
local instance : Fact (Nat.Prime 822791) := ⟨Elkies28.K28Z018.datum030.prime⟩
noncomputable def split : SplitData 822791 where
  t0 := Elkies28.K28Z018.datum030.translatedRoot
  t1 := Elkies28.K28Z018.datum031.translatedRoot
  t2 := Elkies28.K28Z018.datum032.translatedRoot
  exponent := Elkies28.K28Z018.datum030.exponent
  root0 := Elkies28.K28Z018.datum030.root
  root1 := Elkies28.K28Z018.datum031.root
  root2 := Elkies28.K28Z018.datum032.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144553)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65447, by decide⟩ ⟨65448, by decide⟩ ⟨65449, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144553) = [(65447, 2), (65448, 2), (65449, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum030 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum031 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum032 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum030 (mem327 Elkies28.K28Z018.datum030 hm0) ⟨65447, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum031 (mem327 Elkies28.K28Z018.datum031 hm1) ⟨65448, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum032 (mem327 Elkies28.K28Z018.datum032 hm2) ⟨65449, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144553

namespace Row144554
local instance : Fact (Nat.Prime 822803) := ⟨Elkies28.K28Z018.datum033.prime⟩
noncomputable def split : SplitData 822803 where
  t0 := Elkies28.K28Z018.datum033.translatedRoot
  t1 := Elkies28.K28Z018.datum034.translatedRoot
  t2 := Elkies28.K28Z018.datum035.translatedRoot
  exponent := Elkies28.K28Z018.datum033.exponent
  root0 := Elkies28.K28Z018.datum033.root
  root1 := Elkies28.K28Z018.datum034.root
  root2 := Elkies28.K28Z018.datum035.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144554)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65450, by decide⟩ ⟨65451, by decide⟩ ⟨65452, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144554) = [(65450, 2), (65451, 2), (65452, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum033 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum034 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum035 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum033 (mem327 Elkies28.K28Z018.datum033 hm0) ⟨65450, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum034 (mem327 Elkies28.K28Z018.datum034 hm1) ⟨65451, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum035 (mem327 Elkies28.K28Z018.datum035 hm2) ⟨65452, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144554

namespace Row144555
local instance : Fact (Nat.Prime 822823) := ⟨Elkies28.K28Z018.datum036.prime⟩
noncomputable def split : SplitData 822823 where
  t0 := Elkies28.K28Z018.datum036.translatedRoot
  t1 := Elkies28.K28Z018.datum037.translatedRoot
  t2 := Elkies28.K28Z018.datum038.translatedRoot
  exponent := Elkies28.K28Z018.datum036.exponent
  root0 := Elkies28.K28Z018.datum036.root
  root1 := Elkies28.K28Z018.datum037.root
  root2 := Elkies28.K28Z018.datum038.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144555)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65453, by decide⟩ ⟨65454, by decide⟩ ⟨65455, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144555) = [(65453, 2), (65454, 2), (65455, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum036 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum037 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum038 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum036 (mem327 Elkies28.K28Z018.datum036 hm0) ⟨65453, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum037 (mem327 Elkies28.K28Z018.datum037 hm1) ⟨65454, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum038 (mem327 Elkies28.K28Z018.datum038 hm2) ⟨65455, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144555

namespace Row144556
local instance : Fact (Nat.Prime 822839) := ⟨Elkies28.K28Z018.datum039.prime⟩
noncomputable def split : SplitData 822839 where
  t0 := Elkies28.K28Z018.datum039.translatedRoot
  t1 := Elkies28.K28Z018.datum040.translatedRoot
  t2 := Elkies28.K28Z018.datum041.translatedRoot
  exponent := Elkies28.K28Z018.datum039.exponent
  root0 := Elkies28.K28Z018.datum039.root
  root1 := Elkies28.K28Z018.datum040.root
  root2 := Elkies28.K28Z018.datum041.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144556)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65456, by decide⟩ ⟨65457, by decide⟩ ⟨65458, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144556) = [(65456, 2), (65457, 2), (65458, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum039 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum040 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum041 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum039 (mem327 Elkies28.K28Z018.datum039 hm0) ⟨65456, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum040 (mem327 Elkies28.K28Z018.datum040 hm1) ⟨65457, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum041 (mem327 Elkies28.K28Z018.datum041 hm2) ⟨65458, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144556

namespace Row144557
local instance : Fact (Nat.Prime 822881) := ⟨Elkies28.K28Z018.datum043.prime⟩
noncomputable def split : SplitData 822881 where
  t0 := Elkies28.K28Z018.datum043.translatedRoot
  t1 := Elkies28.K28Z018.datum044.translatedRoot
  t2 := Elkies28.K28Z018.datum045.translatedRoot
  exponent := Elkies28.K28Z018.datum043.exponent
  root0 := Elkies28.K28Z018.datum043.root
  root1 := Elkies28.K28Z018.datum044.root
  root2 := Elkies28.K28Z018.datum045.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144557)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65460, by decide⟩ ⟨65461, by decide⟩ ⟨65462, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144557) = [(65460, 2), (65461, 2), (65462, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum043 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum044 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum045 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum043 (mem327 Elkies28.K28Z018.datum043 hm0) ⟨65460, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum044 (mem327 Elkies28.K28Z018.datum044 hm1) ⟨65461, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum045 (mem327 Elkies28.K28Z018.datum045 hm2) ⟨65462, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144557

namespace Row144558
local instance : Fact (Nat.Prime 822973) := ⟨Elkies28.K28Z018.datum049.prime⟩
noncomputable def split : SplitData 822973 where
  t0 := Elkies28.K28Z018.datum049.translatedRoot
  t1 := Elkies28.K28Z018.datum050.translatedRoot
  t2 := Elkies28.K28Z018.datum051.translatedRoot
  exponent := Elkies28.K28Z018.datum049.exponent
  root0 := Elkies28.K28Z018.datum049.root
  root1 := Elkies28.K28Z018.datum050.root
  root2 := Elkies28.K28Z018.datum051.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144558)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65466, by decide⟩ ⟨65467, by decide⟩ ⟨65468, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144558) = [(65466, 2), (65467, 2), (65468, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum049 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum050 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum051 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum049 (mem327 Elkies28.K28Z018.datum049 hm0) ⟨65466, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum050 (mem327 Elkies28.K28Z018.datum050 hm1) ⟨65467, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum051 (mem327 Elkies28.K28Z018.datum051 hm2) ⟨65468, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144558

namespace Row144559
local instance : Fact (Nat.Prime 823169) := ⟨Elkies28.K28Z018.datum058.prime⟩
noncomputable def split : SplitData 823169 where
  t0 := Elkies28.K28Z018.datum058.translatedRoot
  t1 := Elkies28.K28Z018.datum059.translatedRoot
  t2 := Elkies28.K28Z018.datum060.translatedRoot
  exponent := Elkies28.K28Z018.datum058.exponent
  root0 := Elkies28.K28Z018.datum058.root
  root1 := Elkies28.K28Z018.datum059.root
  root2 := Elkies28.K28Z018.datum060.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144559)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65475, by decide⟩ ⟨65476, by decide⟩ ⟨65477, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144559) = [(65475, 2), (65476, 2), (65477, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum058 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum059 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum060 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum058 (mem327 Elkies28.K28Z018.datum058 hm0) ⟨65475, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum059 (mem327 Elkies28.K28Z018.datum059 hm1) ⟨65476, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum060 (mem327 Elkies28.K28Z018.datum060 hm2) ⟨65477, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144559

namespace Row144560
local instance : Fact (Nat.Prime 823231) := ⟨Elkies28.K28Z018.datum064.prime⟩
noncomputable def split : SplitData 823231 where
  t0 := Elkies28.K28Z018.datum064.translatedRoot
  t1 := Elkies28.K28Z018.datum065.translatedRoot
  t2 := Elkies28.K28Z018.datum066.translatedRoot
  exponent := Elkies28.K28Z018.datum064.exponent
  root0 := Elkies28.K28Z018.datum064.root
  root1 := Elkies28.K28Z018.datum065.root
  root2 := Elkies28.K28Z018.datum066.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144560)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65481, by decide⟩ ⟨65482, by decide⟩ ⟨65483, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144560) = [(65481, 2), (65482, 2), (65483, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum064 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum065 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum066 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum064 (mem327 Elkies28.K28Z018.datum064 hm0) ⟨65481, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum065 (mem327 Elkies28.K28Z018.datum065 hm1) ⟨65482, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum066 (mem327 Elkies28.K28Z018.datum066 hm2) ⟨65483, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144560

namespace Row144561
local instance : Fact (Nat.Prime 823243) := ⟨Elkies28.K28Z018.datum068.prime⟩
noncomputable def split : SplitData 823243 where
  t0 := Elkies28.K28Z018.datum068.translatedRoot
  t1 := Elkies28.K28Z018.datum069.translatedRoot
  t2 := Elkies28.K28Z018.datum070.translatedRoot
  exponent := Elkies28.K28Z018.datum068.exponent
  root0 := Elkies28.K28Z018.datum068.root
  root1 := Elkies28.K28Z018.datum069.root
  root2 := Elkies28.K28Z018.datum070.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144561)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65485, by decide⟩ ⟨65486, by decide⟩ ⟨65487, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144561) = [(65485, 2), (65486, 2), (65487, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum068 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum069 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum070 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum068 (mem327 Elkies28.K28Z018.datum068 hm0) ⟨65485, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum069 (mem327 Elkies28.K28Z018.datum069 hm1) ⟨65486, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum070 (mem327 Elkies28.K28Z018.datum070 hm2) ⟨65487, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144561

namespace Row144562
local instance : Fact (Nat.Prime 823399) := ⟨Elkies28.K28Z018.datum080.prime⟩
noncomputable def split : SplitData 823399 where
  t0 := Elkies28.K28Z018.datum080.translatedRoot
  t1 := Elkies28.K28Z018.datum081.translatedRoot
  t2 := Elkies28.K28Z018.datum082.translatedRoot
  exponent := Elkies28.K28Z018.datum080.exponent
  root0 := Elkies28.K28Z018.datum080.root
  root1 := Elkies28.K28Z018.datum081.root
  root2 := Elkies28.K28Z018.datum082.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144562)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65497, by decide⟩ ⟨65498, by decide⟩ ⟨65499, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144562) = [(65497, 2), (65498, 2), (65499, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum080 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum081 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum082 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum080 (mem327 Elkies28.K28Z018.datum080 hm0) ⟨65497, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum081 (mem327 Elkies28.K28Z018.datum081 hm1) ⟨65498, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum082 (mem327 Elkies28.K28Z018.datum082 hm2) ⟨65499, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144562

namespace Row144563
local instance : Fact (Nat.Prime 823481) := ⟨Elkies28.K28Z018.datum083.prime⟩
noncomputable def split : SplitData 823481 where
  t0 := Elkies28.K28Z018.datum083.translatedRoot
  t1 := Elkies28.K28Z018.datum084.translatedRoot
  t2 := Elkies28.K28Z018.datum085.translatedRoot
  exponent := Elkies28.K28Z018.datum083.exponent
  root0 := Elkies28.K28Z018.datum083.root
  root1 := Elkies28.K28Z018.datum084.root
  root2 := Elkies28.K28Z018.datum085.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144563)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65500, by decide⟩ ⟨65501, by decide⟩ ⟨65502, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144563) = [(65500, 2), (65501, 2), (65502, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum083 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum084 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum085 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum083 (mem327 Elkies28.K28Z018.datum083 hm0) ⟨65500, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum084 (mem327 Elkies28.K28Z018.datum084 hm1) ⟨65501, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum085 (mem327 Elkies28.K28Z018.datum085 hm2) ⟨65502, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144563

namespace Row144564
local instance : Fact (Nat.Prime 823483) := ⟨Elkies28.K28Z018.datum086.prime⟩
noncomputable def split : SplitData 823483 where
  t0 := Elkies28.K28Z018.datum086.translatedRoot
  t1 := Elkies28.K28Z018.datum087.translatedRoot
  t2 := Elkies28.K28Z018.datum088.translatedRoot
  exponent := Elkies28.K28Z018.datum086.exponent
  root0 := Elkies28.K28Z018.datum086.root
  root1 := Elkies28.K28Z018.datum087.root
  root2 := Elkies28.K28Z018.datum088.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144564)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65503, by decide⟩ ⟨65504, by decide⟩ ⟨65505, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144564) = [(65503, 2), (65504, 2), (65505, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum086 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum087 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum088 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum086 (mem327 Elkies28.K28Z018.datum086 hm0) ⟨65503, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum087 (mem327 Elkies28.K28Z018.datum087 hm1) ⟨65504, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum088 (mem327 Elkies28.K28Z018.datum088 hm2) ⟨65505, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144564

namespace Row144565
local instance : Fact (Nat.Prime 823499) := ⟨Elkies28.K28Z018.datum090.prime⟩
noncomputable def split : SplitData 823499 where
  t0 := Elkies28.K28Z018.datum090.translatedRoot
  t1 := Elkies28.K28Z018.datum091.translatedRoot
  t2 := Elkies28.K28Z018.datum092.translatedRoot
  exponent := Elkies28.K28Z018.datum090.exponent
  root0 := Elkies28.K28Z018.datum090.root
  root1 := Elkies28.K28Z018.datum091.root
  root2 := Elkies28.K28Z018.datum092.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144565)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65507, by decide⟩ ⟨65508, by decide⟩ ⟨65509, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144565) = [(65507, 2), (65508, 2), (65509, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum090 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum091 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum092 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum090 (mem327 Elkies28.K28Z018.datum090 hm0) ⟨65507, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum091 (mem327 Elkies28.K28Z018.datum091 hm1) ⟨65508, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum092 (mem327 Elkies28.K28Z018.datum092 hm2) ⟨65509, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144565

namespace Row144566
local instance : Fact (Nat.Prime 823637) := ⟨Elkies28.K28Z018.datum100.prime⟩
noncomputable def split : SplitData 823637 where
  t0 := Elkies28.K28Z018.datum100.translatedRoot
  t1 := Elkies28.K28Z018.datum101.translatedRoot
  t2 := Elkies28.K28Z018.datum102.translatedRoot
  exponent := Elkies28.K28Z018.datum100.exponent
  root0 := Elkies28.K28Z018.datum100.root
  root1 := Elkies28.K28Z018.datum101.root
  root2 := Elkies28.K28Z018.datum102.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144566)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65517, by decide⟩ ⟨65518, by decide⟩ ⟨65519, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144566) = [(65517, 2), (65518, 2), (65519, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum100 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum101 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum102 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum100 (mem327 Elkies28.K28Z018.datum100 hm0) ⟨65517, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum101 (mem327 Elkies28.K28Z018.datum101 hm1) ⟨65518, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum102 (mem327 Elkies28.K28Z018.datum102 hm2) ⟨65519, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144566

namespace Row144567
local instance : Fact (Nat.Prime 823759) := ⟨Elkies28.K28Z018.datum110.prime⟩
noncomputable def split : SplitData 823759 where
  t0 := Elkies28.K28Z018.datum110.translatedRoot
  t1 := Elkies28.K28Z018.datum111.translatedRoot
  t2 := Elkies28.K28Z018.datum112.translatedRoot
  exponent := Elkies28.K28Z018.datum110.exponent
  root0 := Elkies28.K28Z018.datum110.root
  root1 := Elkies28.K28Z018.datum111.root
  root2 := Elkies28.K28Z018.datum112.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144567)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65527, by decide⟩ ⟨65528, by decide⟩ ⟨65529, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144567) = [(65527, 2), (65528, 2), (65529, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum110 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum111 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum112 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum110 (mem327 Elkies28.K28Z018.datum110 hm0) ⟨65527, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum111 (mem327 Elkies28.K28Z018.datum111 hm1) ⟨65528, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum112 (mem327 Elkies28.K28Z018.datum112 hm2) ⟨65529, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144567

namespace Row144568
local instance : Fact (Nat.Prime 823789) := ⟨Elkies28.K28Z018.datum115.prime⟩
noncomputable def split : SplitData 823789 where
  t0 := Elkies28.K28Z018.datum115.translatedRoot
  t1 := Elkies28.K28Z018.datum116.translatedRoot
  t2 := Elkies28.K28Z018.datum117.translatedRoot
  exponent := Elkies28.K28Z018.datum115.exponent
  root0 := Elkies28.K28Z018.datum115.root
  root1 := Elkies28.K28Z018.datum116.root
  root2 := Elkies28.K28Z018.datum117.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144568)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65532, by decide⟩ ⟨65533, by decide⟩ ⟨65534, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144568) = [(65532, 2), (65533, 2), (65534, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum115 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum116 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum117 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum115 (mem327 Elkies28.K28Z018.datum115 hm0) ⟨65532, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum116 (mem327 Elkies28.K28Z018.datum116 hm1) ⟨65533, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum117 (mem327 Elkies28.K28Z018.datum117 hm2) ⟨65534, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144568

namespace Row144569
local instance : Fact (Nat.Prime 823843) := ⟨Elkies28.K28Z018.datum121.prime⟩
noncomputable def split : SplitData 823843 where
  t0 := Elkies28.K28Z018.datum121.translatedRoot
  t1 := Elkies28.K28Z018.datum122.translatedRoot
  t2 := Elkies28.K28Z018.datum123.translatedRoot
  exponent := Elkies28.K28Z018.datum121.exponent
  root0 := Elkies28.K28Z018.datum121.root
  root1 := Elkies28.K28Z018.datum122.root
  root2 := Elkies28.K28Z018.datum123.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144569)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65538, by decide⟩ ⟨65539, by decide⟩ ⟨65540, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144569) = [(65538, 2), (65539, 2), (65540, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum121 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum122 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum123 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum121 (mem327 Elkies28.K28Z018.datum121 hm0) ⟨65538, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum122 (mem327 Elkies28.K28Z018.datum122 hm1) ⟨65539, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum123 (mem327 Elkies28.K28Z018.datum123 hm2) ⟨65540, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144569

namespace Row144570
local instance : Fact (Nat.Prime 823981) := ⟨Elkies28.K28Z018.datum128.prime⟩
noncomputable def split : SplitData 823981 where
  t0 := Elkies28.K28Z018.datum128.translatedRoot
  t1 := Elkies28.K28Z018.datum129.translatedRoot
  t2 := Elkies28.K28Z018.datum130.translatedRoot
  exponent := Elkies28.K28Z018.datum128.exponent
  root0 := Elkies28.K28Z018.datum128.root
  root1 := Elkies28.K28Z018.datum129.root
  root2 := Elkies28.K28Z018.datum130.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144570)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65545, by decide⟩ ⟨65546, by decide⟩ ⟨65547, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144570) = [(65545, 2), (65546, 2), (65547, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum128 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum129 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum130 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum128 (mem327 Elkies28.K28Z018.datum128 hm0) ⟨65545, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum129 (mem327 Elkies28.K28Z018.datum129 hm1) ⟨65546, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum130 (mem327 Elkies28.K28Z018.datum130 hm2) ⟨65547, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144570

namespace Row144571
local instance : Fact (Nat.Prime 824017) := ⟨Elkies28.K28Z018.datum132.prime⟩
noncomputable def split : SplitData 824017 where
  t0 := Elkies28.K28Z018.datum132.translatedRoot
  t1 := Elkies28.K28Z018.datum133.translatedRoot
  t2 := Elkies28.K28Z018.datum134.translatedRoot
  exponent := Elkies28.K28Z018.datum132.exponent
  root0 := Elkies28.K28Z018.datum132.root
  root1 := Elkies28.K28Z018.datum133.root
  root2 := Elkies28.K28Z018.datum134.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144571)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65549, by decide⟩ ⟨65550, by decide⟩ ⟨65551, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144571) = [(65549, 2), (65550, 2), (65551, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum132 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum133 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum134 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum132 (mem327 Elkies28.K28Z018.datum132 hm0) ⟨65549, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum133 (mem327 Elkies28.K28Z018.datum133 hm1) ⟨65550, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum134 (mem327 Elkies28.K28Z018.datum134 hm2) ⟨65551, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144571

namespace Row144572
local instance : Fact (Nat.Prime 824029) := ⟨Elkies28.K28Z018.datum135.prime⟩
noncomputable def split : SplitData 824029 where
  t0 := Elkies28.K28Z018.datum135.translatedRoot
  t1 := Elkies28.K28Z018.datum136.translatedRoot
  t2 := Elkies28.K28Z018.datum137.translatedRoot
  exponent := Elkies28.K28Z018.datum135.exponent
  root0 := Elkies28.K28Z018.datum135.root
  root1 := Elkies28.K28Z018.datum136.root
  root2 := Elkies28.K28Z018.datum137.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144572)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65552, by decide⟩ ⟨65553, by decide⟩ ⟨65554, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144572) = [(65552, 2), (65553, 2), (65554, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum135 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum136 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum137 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum135 (mem327 Elkies28.K28Z018.datum135 hm0) ⟨65552, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum136 (mem327 Elkies28.K28Z018.datum136 hm1) ⟨65553, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum137 (mem327 Elkies28.K28Z018.datum137 hm2) ⟨65554, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144572

namespace Row144573
local instance : Fact (Nat.Prime 824231) := ⟨Elkies28.K28Z018.datum146.prime⟩
noncomputable def split : SplitData 824231 where
  t0 := Elkies28.K28Z018.datum146.translatedRoot
  t1 := Elkies28.K28Z018.datum147.translatedRoot
  t2 := Elkies28.K28Z018.datum148.translatedRoot
  exponent := Elkies28.K28Z018.datum146.exponent
  root0 := Elkies28.K28Z018.datum146.root
  root1 := Elkies28.K28Z018.datum147.root
  root2 := Elkies28.K28Z018.datum148.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144573)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65563, by decide⟩ ⟨65564, by decide⟩ ⟨65565, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144573) = [(65563, 2), (65564, 2), (65565, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum146 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum147 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum148 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum146 (mem327 Elkies28.K28Z018.datum146 hm0) ⟨65563, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum147 (mem327 Elkies28.K28Z018.datum147 hm1) ⟨65564, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum148 (mem327 Elkies28.K28Z018.datum148 hm2) ⟨65565, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144573

namespace Row144574
local instance : Fact (Nat.Prime 824233) := ⟨Elkies28.K28Z018.datum149.prime⟩
noncomputable def split : SplitData 824233 where
  t0 := Elkies28.K28Z018.datum149.translatedRoot
  t1 := Elkies28.K28Z018.datum150.translatedRoot
  t2 := Elkies28.K28Z018.datum151.translatedRoot
  exponent := Elkies28.K28Z018.datum149.exponent
  root0 := Elkies28.K28Z018.datum149.root
  root1 := Elkies28.K28Z018.datum150.root
  root2 := Elkies28.K28Z018.datum151.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144574)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65566, by decide⟩ ⟨65567, by decide⟩ ⟨65568, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144574) = [(65566, 2), (65567, 2), (65568, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum149 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum150 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum151 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum149 (mem327 Elkies28.K28Z018.datum149 hm0) ⟨65566, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum150 (mem327 Elkies28.K28Z018.datum150 hm1) ⟨65567, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum151 (mem327 Elkies28.K28Z018.datum151 hm2) ⟨65568, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144574

namespace Row144575
local instance : Fact (Nat.Prime 824339) := ⟨Elkies28.K28Z018.datum154.prime⟩
noncomputable def split : SplitData 824339 where
  t0 := Elkies28.K28Z018.datum154.translatedRoot
  t1 := Elkies28.K28Z018.datum155.translatedRoot
  t2 := Elkies28.K28Z018.datum156.translatedRoot
  exponent := Elkies28.K28Z018.datum154.exponent
  root0 := Elkies28.K28Z018.datum154.root
  root1 := Elkies28.K28Z018.datum155.root
  root2 := Elkies28.K28Z018.datum156.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144575)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65571, by decide⟩ ⟨65572, by decide⟩ ⟨65573, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144575) = [(65571, 2), (65572, 2), (65573, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum154 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum155 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum156 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum154 (mem327 Elkies28.K28Z018.datum154 hm0) ⟨65571, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum155 (mem327 Elkies28.K28Z018.datum155 hm1) ⟨65572, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum156 (mem327 Elkies28.K28Z018.datum156 hm2) ⟨65573, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144575

namespace Row144576
local instance : Fact (Nat.Prime 824401) := ⟨Elkies28.K28Z018.datum158.prime⟩
noncomputable def split : SplitData 824401 where
  t0 := Elkies28.K28Z018.datum158.translatedRoot
  t1 := Elkies28.K28Z018.datum159.translatedRoot
  t2 := Elkies28.K28Z018.datum160.translatedRoot
  exponent := Elkies28.K28Z018.datum158.exponent
  root0 := Elkies28.K28Z018.datum158.root
  root1 := Elkies28.K28Z018.datum159.root
  root2 := Elkies28.K28Z018.datum160.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144576)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65575, by decide⟩ ⟨65576, by decide⟩ ⟨65577, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144576) = [(65575, 2), (65576, 2), (65577, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum158 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum159 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum160 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum158 (mem327 Elkies28.K28Z018.datum158 hm0) ⟨65575, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum159 (mem327 Elkies28.K28Z018.datum159 hm1) ⟨65576, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum160 (mem327 Elkies28.K28Z018.datum160 hm2) ⟨65577, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144576

namespace Row144577
local instance : Fact (Nat.Prime 824419) := ⟨Elkies28.K28Z018.datum161.prime⟩
noncomputable def split : SplitData 824419 where
  t0 := Elkies28.K28Z018.datum161.translatedRoot
  t1 := Elkies28.K28Z018.datum162.translatedRoot
  t2 := Elkies28.K28Z018.datum163.translatedRoot
  exponent := Elkies28.K28Z018.datum161.exponent
  root0 := Elkies28.K28Z018.datum161.root
  root1 := Elkies28.K28Z018.datum162.root
  root2 := Elkies28.K28Z018.datum163.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144577)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65578, by decide⟩ ⟨65579, by decide⟩ ⟨65580, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144577) = [(65578, 2), (65579, 2), (65580, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum161 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum162 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum163 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum161 (mem327 Elkies28.K28Z018.datum161 hm0) ⟨65578, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum162 (mem327 Elkies28.K28Z018.datum162 hm1) ⟨65579, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum163 (mem327 Elkies28.K28Z018.datum163 hm2) ⟨65580, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144577

namespace Row144578
local instance : Fact (Nat.Prime 824443) := ⟨Elkies28.K28Z018.datum165.prime⟩
noncomputable def split : SplitData 824443 where
  t0 := Elkies28.K28Z018.datum165.translatedRoot
  t1 := Elkies28.K28Z018.datum166.translatedRoot
  t2 := Elkies28.K28Z018.datum167.translatedRoot
  exponent := Elkies28.K28Z018.datum165.exponent
  root0 := Elkies28.K28Z018.datum165.root
  root1 := Elkies28.K28Z018.datum166.root
  root2 := Elkies28.K28Z018.datum167.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144578)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65582, by decide⟩ ⟨65583, by decide⟩ ⟨65584, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144578) = [(65582, 2), (65583, 2), (65584, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum165 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum166 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum167 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum165 (mem327 Elkies28.K28Z018.datum165 hm0) ⟨65582, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum166 (mem327 Elkies28.K28Z018.datum166 hm1) ⟨65583, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum167 (mem327 Elkies28.K28Z018.datum167 hm2) ⟨65584, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144578

namespace Row144579
local instance : Fact (Nat.Prime 824563) := ⟨Elkies28.K28Z018.datum172.prime⟩
noncomputable def split : SplitData 824563 where
  t0 := Elkies28.K28Z018.datum172.translatedRoot
  t1 := Elkies28.K28Z018.datum173.translatedRoot
  t2 := Elkies28.K28Z018.datum174.translatedRoot
  exponent := Elkies28.K28Z018.datum172.exponent
  root0 := Elkies28.K28Z018.datum172.root
  root1 := Elkies28.K28Z018.datum173.root
  root2 := Elkies28.K28Z018.datum174.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144579)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65589, by decide⟩ ⟨65590, by decide⟩ ⟨65591, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144579) = [(65589, 2), (65590, 2), (65591, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum172 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum173 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum174 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum172 (mem327 Elkies28.K28Z018.datum172 hm0) ⟨65589, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum173 (mem327 Elkies28.K28Z018.datum173 hm1) ⟨65590, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum174 (mem327 Elkies28.K28Z018.datum174 hm2) ⟨65591, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144579

namespace Row144580
local instance : Fact (Nat.Prime 824641) := ⟨Elkies28.K28Z018.datum176.prime⟩
noncomputable def split : SplitData 824641 where
  t0 := Elkies28.K28Z018.datum176.translatedRoot
  t1 := Elkies28.K28Z018.datum177.translatedRoot
  t2 := Elkies28.K28Z018.datum178.translatedRoot
  exponent := Elkies28.K28Z018.datum176.exponent
  root0 := Elkies28.K28Z018.datum176.root
  root1 := Elkies28.K28Z018.datum177.root
  root2 := Elkies28.K28Z018.datum178.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144580)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65593, by decide⟩ ⟨65594, by decide⟩ ⟨65595, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144580) = [(65593, 2), (65594, 2), (65595, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum176 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum177 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum178 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum176 (mem327 Elkies28.K28Z018.datum176 hm0) ⟨65593, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum177 (mem327 Elkies28.K28Z018.datum177 hm1) ⟨65594, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum178 (mem327 Elkies28.K28Z018.datum178 hm2) ⟨65595, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144580

namespace Row144581
local instance : Fact (Nat.Prime 824669) := ⟨Elkies28.K28Z018.datum181.prime⟩
noncomputable def split : SplitData 824669 where
  t0 := Elkies28.K28Z018.datum181.translatedRoot
  t1 := Elkies28.K28Z018.datum182.translatedRoot
  t2 := Elkies28.K28Z018.datum183.translatedRoot
  exponent := Elkies28.K28Z018.datum181.exponent
  root0 := Elkies28.K28Z018.datum181.root
  root1 := Elkies28.K28Z018.datum182.root
  root2 := Elkies28.K28Z018.datum183.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144581)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65598, by decide⟩ ⟨65599, by decide⟩ ⟨65600, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144581) = [(65598, 2), (65599, 2), (65600, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum181 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum182 ∈ Elkies28.K28C327.rawData := by simp [Elkies28.K28C327.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum183 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum181 (mem327 Elkies28.K28Z018.datum181 hm0) ⟨65598, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum182 (mem327 Elkies28.K28Z018.datum182 hm1) ⟨65599, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum183 (mem328 Elkies28.K28Z018.datum183 hm2) ⟨65600, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144581

namespace Row144582
local instance : Fact (Nat.Prime 824741) := ⟨Elkies28.K28Z018.datum187.prime⟩
noncomputable def split : SplitData 824741 where
  t0 := Elkies28.K28Z018.datum187.translatedRoot
  t1 := Elkies28.K28Z018.datum188.translatedRoot
  t2 := Elkies28.K28Z018.datum189.translatedRoot
  exponent := Elkies28.K28Z018.datum187.exponent
  root0 := Elkies28.K28Z018.datum187.root
  root1 := Elkies28.K28Z018.datum188.root
  root2 := Elkies28.K28Z018.datum189.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144582)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65604, by decide⟩ ⟨65605, by decide⟩ ⟨65606, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144582) = [(65604, 2), (65605, 2), (65606, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum187 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum188 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum189 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum187 (mem328 Elkies28.K28Z018.datum187 hm0) ⟨65604, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum188 (mem328 Elkies28.K28Z018.datum188 hm1) ⟨65605, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum189 (mem328 Elkies28.K28Z018.datum189 hm2) ⟨65606, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144582

namespace Row144583
local instance : Fact (Nat.Prime 824749) := ⟨Elkies28.K28Z018.datum190.prime⟩
noncomputable def split : SplitData 824749 where
  t0 := Elkies28.K28Z018.datum190.translatedRoot
  t1 := Elkies28.K28Z018.datum191.translatedRoot
  t2 := Elkies28.K28Z018.datum192.translatedRoot
  exponent := Elkies28.K28Z018.datum190.exponent
  root0 := Elkies28.K28Z018.datum190.root
  root1 := Elkies28.K28Z018.datum191.root
  root2 := Elkies28.K28Z018.datum192.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144583)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65607, by decide⟩ ⟨65608, by decide⟩ ⟨65609, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144583) = [(65607, 2), (65608, 2), (65609, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum190 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum191 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum192 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum190 (mem328 Elkies28.K28Z018.datum190 hm0) ⟨65607, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum191 (mem328 Elkies28.K28Z018.datum191 hm1) ⟨65608, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum192 (mem328 Elkies28.K28Z018.datum192 hm2) ⟨65609, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144583

namespace Row144584
local instance : Fact (Nat.Prime 824801) := ⟨Elkies28.K28Z018.datum195.prime⟩
noncomputable def split : SplitData 824801 where
  t0 := Elkies28.K28Z018.datum195.translatedRoot
  t1 := Elkies28.K28Z018.datum196.translatedRoot
  t2 := Elkies28.K28Z018.datum197.translatedRoot
  exponent := Elkies28.K28Z018.datum195.exponent
  root0 := Elkies28.K28Z018.datum195.root
  root1 := Elkies28.K28Z018.datum196.root
  root2 := Elkies28.K28Z018.datum197.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144584)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65612, by decide⟩ ⟨65613, by decide⟩ ⟨65614, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144584) = [(65612, 2), (65613, 2), (65614, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum195 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum196 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum197 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum195 (mem328 Elkies28.K28Z018.datum195 hm0) ⟨65612, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum196 (mem328 Elkies28.K28Z018.datum196 hm1) ⟨65613, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum197 (mem328 Elkies28.K28Z018.datum197 hm2) ⟨65614, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144584

namespace Row144585
local instance : Fact (Nat.Prime 824921) := ⟨Elkies28.K28Z018.datum203.prime⟩
noncomputable def split : SplitData 824921 where
  t0 := Elkies28.K28Z018.datum203.translatedRoot
  t1 := Elkies28.K28Z018.datum204.translatedRoot
  t2 := Elkies28.K28Z018.datum205.translatedRoot
  exponent := Elkies28.K28Z018.datum203.exponent
  root0 := Elkies28.K28Z018.datum203.root
  root1 := Elkies28.K28Z018.datum204.root
  root2 := Elkies28.K28Z018.datum205.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144585)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65620, by decide⟩ ⟨65621, by decide⟩ ⟨65622, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144585) = [(65620, 2), (65621, 2), (65622, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum203 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum204 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum205 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum203 (mem328 Elkies28.K28Z018.datum203 hm0) ⟨65620, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum204 (mem328 Elkies28.K28Z018.datum204 hm1) ⟨65621, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum205 (mem328 Elkies28.K28Z018.datum205 hm2) ⟨65622, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144585

namespace Row144586
local instance : Fact (Nat.Prime 825067) := ⟨Elkies28.K28Z018.datum218.prime⟩
noncomputable def split : SplitData 825067 where
  t0 := Elkies28.K28Z018.datum218.translatedRoot
  t1 := Elkies28.K28Z018.datum219.translatedRoot
  t2 := Elkies28.K28Z018.datum220.translatedRoot
  exponent := Elkies28.K28Z018.datum218.exponent
  root0 := Elkies28.K28Z018.datum218.root
  root1 := Elkies28.K28Z018.datum219.root
  root2 := Elkies28.K28Z018.datum220.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144586)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65635, by decide⟩ ⟨65636, by decide⟩ ⟨65637, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144586) = [(65635, 2), (65636, 2), (65637, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum218 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum219 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum220 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum218 (mem328 Elkies28.K28Z018.datum218 hm0) ⟨65635, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum219 (mem328 Elkies28.K28Z018.datum219 hm1) ⟨65636, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum220 (mem328 Elkies28.K28Z018.datum220 hm2) ⟨65637, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144586

namespace Row144587
local instance : Fact (Nat.Prime 825131) := ⟨Elkies28.K28Z018.datum224.prime⟩
noncomputable def split : SplitData 825131 where
  t0 := Elkies28.K28Z018.datum224.translatedRoot
  t1 := Elkies28.K28Z018.datum225.translatedRoot
  t2 := Elkies28.K28Z018.datum226.translatedRoot
  exponent := Elkies28.K28Z018.datum224.exponent
  root0 := Elkies28.K28Z018.datum224.root
  root1 := Elkies28.K28Z018.datum225.root
  root2 := Elkies28.K28Z018.datum226.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144587)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65641, by decide⟩ ⟨65642, by decide⟩ ⟨65643, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144587) = [(65641, 2), (65642, 2), (65643, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum224 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum225 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum226 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum224 (mem328 Elkies28.K28Z018.datum224 hm0) ⟨65641, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum225 (mem328 Elkies28.K28Z018.datum225 hm1) ⟨65642, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum226 (mem328 Elkies28.K28Z018.datum226 hm2) ⟨65643, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144587

namespace Row144588
local instance : Fact (Nat.Prime 825241) := ⟨Elkies28.K28Z018.datum232.prime⟩
noncomputable def split : SplitData 825241 where
  t0 := Elkies28.K28Z018.datum232.translatedRoot
  t1 := Elkies28.K28Z018.datum233.translatedRoot
  t2 := Elkies28.K28Z018.datum234.translatedRoot
  exponent := Elkies28.K28Z018.datum232.exponent
  root0 := Elkies28.K28Z018.datum232.root
  root1 := Elkies28.K28Z018.datum233.root
  root2 := Elkies28.K28Z018.datum234.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144588)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65649, by decide⟩ ⟨65650, by decide⟩ ⟨65651, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144588) = [(65649, 2), (65650, 2), (65651, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum232 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum233 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum234 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum232 (mem328 Elkies28.K28Z018.datum232 hm0) ⟨65649, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum233 (mem328 Elkies28.K28Z018.datum233 hm1) ⟨65650, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum234 (mem328 Elkies28.K28Z018.datum234 hm2) ⟨65651, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144588

namespace Row144589
local instance : Fact (Nat.Prime 825281) := ⟨Elkies28.K28Z018.datum236.prime⟩
noncomputable def split : SplitData 825281 where
  t0 := Elkies28.K28Z018.datum236.translatedRoot
  t1 := Elkies28.K28Z018.datum237.translatedRoot
  t2 := Elkies28.K28Z018.datum238.translatedRoot
  exponent := Elkies28.K28Z018.datum236.exponent
  root0 := Elkies28.K28Z018.datum236.root
  root1 := Elkies28.K28Z018.datum237.root
  root2 := Elkies28.K28Z018.datum238.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144589)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65653, by decide⟩ ⟨65654, by decide⟩ ⟨65655, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144589) = [(65653, 2), (65654, 2), (65655, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum236 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum237 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum238 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum236 (mem328 Elkies28.K28Z018.datum236 hm0) ⟨65653, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum237 (mem328 Elkies28.K28Z018.datum237 hm1) ⟨65654, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum238 (mem328 Elkies28.K28Z018.datum238 hm2) ⟨65655, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144589

namespace Row144590
local instance : Fact (Nat.Prime 825467) := ⟨Elkies28.K28Z018.datum247.prime⟩
noncomputable def split : SplitData 825467 where
  t0 := Elkies28.K28Z018.datum247.translatedRoot
  t1 := Elkies28.K28Z018.datum248.translatedRoot
  t2 := Elkies28.K28Z018.datum249.translatedRoot
  exponent := Elkies28.K28Z018.datum247.exponent
  root0 := Elkies28.K28Z018.datum247.root
  root1 := Elkies28.K28Z018.datum248.root
  root2 := Elkies28.K28Z018.datum249.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144590)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65664, by decide⟩ ⟨65665, by decide⟩ ⟨65666, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144590) = [(65664, 2), (65665, 2), (65666, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum247 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum248 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum249 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum247 (mem328 Elkies28.K28Z018.datum247 hm0) ⟨65664, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum248 (mem328 Elkies28.K28Z018.datum248 hm1) ⟨65665, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum249 (mem328 Elkies28.K28Z018.datum249 hm2) ⟨65666, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144590

namespace Row144591
local instance : Fact (Nat.Prime 825551) := ⟨Elkies28.K28Z018.datum252.prime⟩
noncomputable def split : SplitData 825551 where
  t0 := Elkies28.K28Z018.datum252.translatedRoot
  t1 := Elkies28.K28Z018.datum253.translatedRoot
  t2 := Elkies28.K28Z018.datum254.translatedRoot
  exponent := Elkies28.K28Z018.datum252.exponent
  root0 := Elkies28.K28Z018.datum252.root
  root1 := Elkies28.K28Z018.datum253.root
  root2 := Elkies28.K28Z018.datum254.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144591)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65669, by decide⟩ ⟨65670, by decide⟩ ⟨65671, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144591) = [(65669, 2), (65670, 2), (65671, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum252 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum253 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum254 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum252 (mem328 Elkies28.K28Z018.datum252 hm0) ⟨65669, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum253 (mem328 Elkies28.K28Z018.datum253 hm1) ⟨65670, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum254 (mem328 Elkies28.K28Z018.datum254 hm2) ⟨65671, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144591

namespace Row144592
local instance : Fact (Nat.Prime 825577) := ⟨Elkies28.K28Z018.datum255.prime⟩
noncomputable def split : SplitData 825577 where
  t0 := Elkies28.K28Z018.datum255.translatedRoot
  t1 := Elkies28.K28Z018.datum256.translatedRoot
  t2 := Elkies28.K28Z018.datum257.translatedRoot
  exponent := Elkies28.K28Z018.datum255.exponent
  root0 := Elkies28.K28Z018.datum255.root
  root1 := Elkies28.K28Z018.datum256.root
  root2 := Elkies28.K28Z018.datum257.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144592)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65672, by decide⟩ ⟨65673, by decide⟩ ⟨65674, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144592) = [(65672, 2), (65673, 2), (65674, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum255 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum256 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum257 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum255 (mem328 Elkies28.K28Z018.datum255 hm0) ⟨65672, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum256 (mem328 Elkies28.K28Z018.datum256 hm1) ⟨65673, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum257 (mem328 Elkies28.K28Z018.datum257 hm2) ⟨65674, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144592

namespace Row144593
local instance : Fact (Nat.Prime 825611) := ⟨Elkies28.K28Z018.datum259.prime⟩
noncomputable def split : SplitData 825611 where
  t0 := Elkies28.K28Z018.datum259.translatedRoot
  t1 := Elkies28.K28Z018.datum260.translatedRoot
  t2 := Elkies28.K28Z018.datum261.translatedRoot
  exponent := Elkies28.K28Z018.datum259.exponent
  root0 := Elkies28.K28Z018.datum259.root
  root1 := Elkies28.K28Z018.datum260.root
  root2 := Elkies28.K28Z018.datum261.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144593)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65676, by decide⟩ ⟨65677, by decide⟩ ⟨65678, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144593) = [(65676, 2), (65677, 2), (65678, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum259 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum260 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum261 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum259 (mem328 Elkies28.K28Z018.datum259 hm0) ⟨65676, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum260 (mem328 Elkies28.K28Z018.datum260 hm1) ⟨65677, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum261 (mem328 Elkies28.K28Z018.datum261 hm2) ⟨65678, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144593

namespace Row144594
local instance : Fact (Nat.Prime 825647) := ⟨Elkies28.K28Z018.datum263.prime⟩
noncomputable def split : SplitData 825647 where
  t0 := Elkies28.K28Z018.datum263.translatedRoot
  t1 := Elkies28.K28Z018.datum264.translatedRoot
  t2 := Elkies28.K28Z018.datum265.translatedRoot
  exponent := Elkies28.K28Z018.datum263.exponent
  root0 := Elkies28.K28Z018.datum263.root
  root1 := Elkies28.K28Z018.datum264.root
  root2 := Elkies28.K28Z018.datum265.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144594)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65680, by decide⟩ ⟨65681, by decide⟩ ⟨65682, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144594) = [(65680, 2), (65681, 2), (65682, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum263 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum264 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum265 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum263 (mem328 Elkies28.K28Z018.datum263 hm0) ⟨65680, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum264 (mem328 Elkies28.K28Z018.datum264 hm1) ⟨65681, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum265 (mem328 Elkies28.K28Z018.datum265 hm2) ⟨65682, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144594

namespace Row144595
local instance : Fact (Nat.Prime 825739) := ⟨Elkies28.K28Z018.datum269.prime⟩
noncomputable def split : SplitData 825739 where
  t0 := Elkies28.K28Z018.datum269.translatedRoot
  t1 := Elkies28.K28Z018.datum270.translatedRoot
  t2 := Elkies28.K28Z018.datum271.translatedRoot
  exponent := Elkies28.K28Z018.datum269.exponent
  root0 := Elkies28.K28Z018.datum269.root
  root1 := Elkies28.K28Z018.datum270.root
  root2 := Elkies28.K28Z018.datum271.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144595)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65686, by decide⟩ ⟨65687, by decide⟩ ⟨65688, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144595) = [(65686, 2), (65687, 2), (65688, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum269 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum270 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum271 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum269 (mem328 Elkies28.K28Z018.datum269 hm0) ⟨65686, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum270 (mem328 Elkies28.K28Z018.datum270 hm1) ⟨65687, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum271 (mem328 Elkies28.K28Z018.datum271 hm2) ⟨65688, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144595

namespace Row144596
local instance : Fact (Nat.Prime 825883) := ⟨Elkies28.K28Z018.datum278.prime⟩
noncomputable def split : SplitData 825883 where
  t0 := Elkies28.K28Z018.datum278.translatedRoot
  t1 := Elkies28.K28Z018.datum279.translatedRoot
  t2 := Elkies28.K28Z018.datum280.translatedRoot
  exponent := Elkies28.K28Z018.datum278.exponent
  root0 := Elkies28.K28Z018.datum278.root
  root1 := Elkies28.K28Z018.datum279.root
  root2 := Elkies28.K28Z018.datum280.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144596)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65695, by decide⟩ ⟨65696, by decide⟩ ⟨65697, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144596) = [(65695, 2), (65696, 2), (65697, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum278 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum279 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum280 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum278 (mem328 Elkies28.K28Z018.datum278 hm0) ⟨65695, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum279 (mem328 Elkies28.K28Z018.datum279 hm1) ⟨65696, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum280 (mem328 Elkies28.K28Z018.datum280 hm2) ⟨65697, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144596

namespace Row144597
local instance : Fact (Nat.Prime 825919) := ⟨Elkies28.K28Z018.datum281.prime⟩
noncomputable def split : SplitData 825919 where
  t0 := Elkies28.K28Z018.datum281.translatedRoot
  t1 := Elkies28.K28Z018.datum282.translatedRoot
  t2 := Elkies28.K28Z018.datum283.translatedRoot
  exponent := Elkies28.K28Z018.datum281.exponent
  root0 := Elkies28.K28Z018.datum281.root
  root1 := Elkies28.K28Z018.datum282.root
  root2 := Elkies28.K28Z018.datum283.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144597)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65698, by decide⟩ ⟨65699, by decide⟩ ⟨65700, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144597) = [(65698, 2), (65699, 2), (65700, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum281 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum282 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum283 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum281 (mem328 Elkies28.K28Z018.datum281 hm0) ⟨65698, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum282 (mem328 Elkies28.K28Z018.datum282 hm1) ⟨65699, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum283 (mem328 Elkies28.K28Z018.datum283 hm2) ⟨65700, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144597

namespace Row144598
local instance : Fact (Nat.Prime 825971) := ⟨Elkies28.K28Z018.datum286.prime⟩
noncomputable def split : SplitData 825971 where
  t0 := Elkies28.K28Z018.datum286.translatedRoot
  t1 := Elkies28.K28Z018.datum287.translatedRoot
  t2 := Elkies28.K28Z018.datum288.translatedRoot
  exponent := Elkies28.K28Z018.datum286.exponent
  root0 := Elkies28.K28Z018.datum286.root
  root1 := Elkies28.K28Z018.datum287.root
  root2 := Elkies28.K28Z018.datum288.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144598)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65703, by decide⟩ ⟨65704, by decide⟩ ⟨65705, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144598) = [(65703, 2), (65704, 2), (65705, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum286 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum287 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum288 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum286 (mem328 Elkies28.K28Z018.datum286 hm0) ⟨65703, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum287 (mem328 Elkies28.K28Z018.datum287 hm1) ⟨65704, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum288 (mem328 Elkies28.K28Z018.datum288 hm2) ⟨65705, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144598

namespace Row144599
local instance : Fact (Nat.Prime 826211) := ⟨Elkies28.K28Z018.datum301.prime⟩
noncomputable def split : SplitData 826211 where
  t0 := Elkies28.K28Z018.datum301.translatedRoot
  t1 := Elkies28.K28Z018.datum302.translatedRoot
  t2 := Elkies28.K28Z018.datum303.translatedRoot
  exponent := Elkies28.K28Z018.datum301.exponent
  root0 := Elkies28.K28Z018.datum301.root
  root1 := Elkies28.K28Z018.datum302.root
  root2 := Elkies28.K28Z018.datum303.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144599)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65718, by decide⟩ ⟨65719, by decide⟩ ⟨65720, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144599) = [(65718, 2), (65719, 2), (65720, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum301 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum302 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum303 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum301 (mem328 Elkies28.K28Z018.datum301 hm0) ⟨65718, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum302 (mem328 Elkies28.K28Z018.datum302 hm1) ⟨65719, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum303 (mem328 Elkies28.K28Z018.datum303 hm2) ⟨65720, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144599

namespace Row144600
local instance : Fact (Nat.Prime 826391) := ⟨Elkies28.K28Z018.datum312.prime⟩
noncomputable def split : SplitData 826391 where
  t0 := Elkies28.K28Z018.datum312.translatedRoot
  t1 := Elkies28.K28Z018.datum313.translatedRoot
  t2 := Elkies28.K28Z018.datum314.translatedRoot
  exponent := Elkies28.K28Z018.datum312.exponent
  root0 := Elkies28.K28Z018.datum312.root
  root1 := Elkies28.K28Z018.datum313.root
  root2 := Elkies28.K28Z018.datum314.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144600)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65729, by decide⟩ ⟨65730, by decide⟩ ⟨65731, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144600) = [(65729, 2), (65730, 2), (65731, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum312 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum313 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum314 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum312 (mem328 Elkies28.K28Z018.datum312 hm0) ⟨65729, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum313 (mem328 Elkies28.K28Z018.datum313 hm1) ⟨65730, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum314 (mem328 Elkies28.K28Z018.datum314 hm2) ⟨65731, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144600

namespace Row144601
local instance : Fact (Nat.Prime 826453) := ⟨Elkies28.K28Z018.datum318.prime⟩
noncomputable def split : SplitData 826453 where
  t0 := Elkies28.K28Z018.datum318.translatedRoot
  t1 := Elkies28.K28Z018.datum319.translatedRoot
  t2 := Elkies28.K28Z018.datum320.translatedRoot
  exponent := Elkies28.K28Z018.datum318.exponent
  root0 := Elkies28.K28Z018.datum318.root
  root1 := Elkies28.K28Z018.datum319.root
  root2 := Elkies28.K28Z018.datum320.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144601)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65735, by decide⟩ ⟨65736, by decide⟩ ⟨65737, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144601) = [(65735, 2), (65736, 2), (65737, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum318 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum319 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum320 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum318 (mem328 Elkies28.K28Z018.datum318 hm0) ⟨65735, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum319 (mem328 Elkies28.K28Z018.datum319 hm1) ⟨65736, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum320 (mem328 Elkies28.K28Z018.datum320 hm2) ⟨65737, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144601

namespace Row144602
local instance : Fact (Nat.Prime 826583) := ⟨Elkies28.K28Z018.datum326.prime⟩
noncomputable def split : SplitData 826583 where
  t0 := Elkies28.K28Z018.datum326.translatedRoot
  t1 := Elkies28.K28Z018.datum327.translatedRoot
  t2 := Elkies28.K28Z018.datum328.translatedRoot
  exponent := Elkies28.K28Z018.datum326.exponent
  root0 := Elkies28.K28Z018.datum326.root
  root1 := Elkies28.K28Z018.datum327.root
  root2 := Elkies28.K28Z018.datum328.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144602)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65743, by decide⟩ ⟨65744, by decide⟩ ⟨65745, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144602) = [(65743, 2), (65744, 2), (65745, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum326 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum327 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum328 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum326 (mem328 Elkies28.K28Z018.datum326 hm0) ⟨65743, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum327 (mem328 Elkies28.K28Z018.datum327 hm1) ⟨65744, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum328 (mem328 Elkies28.K28Z018.datum328 hm2) ⟨65745, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144602

namespace Row144603
local instance : Fact (Nat.Prime 826603) := ⟨Elkies28.K28Z018.datum329.prime⟩
noncomputable def split : SplitData 826603 where
  t0 := Elkies28.K28Z018.datum329.translatedRoot
  t1 := Elkies28.K28Z018.datum330.translatedRoot
  t2 := Elkies28.K28Z018.datum331.translatedRoot
  exponent := Elkies28.K28Z018.datum329.exponent
  root0 := Elkies28.K28Z018.datum329.root
  root1 := Elkies28.K28Z018.datum330.root
  root2 := Elkies28.K28Z018.datum331.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144603)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65746, by decide⟩ ⟨65747, by decide⟩ ⟨65748, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144603) = [(65746, 2), (65747, 2), (65748, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum329 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum330 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum331 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum329 (mem328 Elkies28.K28Z018.datum329 hm0) ⟨65746, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum330 (mem328 Elkies28.K28Z018.datum330 hm1) ⟨65747, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum331 (mem328 Elkies28.K28Z018.datum331 hm2) ⟨65748, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144603

namespace Row144604
local instance : Fact (Nat.Prime 826759) := ⟨Elkies28.K28Z018.datum343.prime⟩
noncomputable def split : SplitData 826759 where
  t0 := Elkies28.K28Z018.datum343.translatedRoot
  t1 := Elkies28.K28Z018.datum344.translatedRoot
  t2 := Elkies28.K28Z018.datum345.translatedRoot
  exponent := Elkies28.K28Z018.datum343.exponent
  root0 := Elkies28.K28Z018.datum343.root
  root1 := Elkies28.K28Z018.datum344.root
  root2 := Elkies28.K28Z018.datum345.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144604)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65760, by decide⟩ ⟨65761, by decide⟩ ⟨65762, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144604) = [(65760, 2), (65761, 2), (65762, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum343 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum344 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum345 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum343 (mem328 Elkies28.K28Z018.datum343 hm0) ⟨65760, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum344 (mem328 Elkies28.K28Z018.datum344 hm1) ⟨65761, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum345 (mem328 Elkies28.K28Z018.datum345 hm2) ⟨65762, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144604

namespace Row144605
local instance : Fact (Nat.Prime 826811) := ⟨Elkies28.K28Z018.datum348.prime⟩
noncomputable def split : SplitData 826811 where
  t0 := Elkies28.K28Z018.datum348.translatedRoot
  t1 := Elkies28.K28Z018.datum349.translatedRoot
  t2 := Elkies28.K28Z018.datum350.translatedRoot
  exponent := Elkies28.K28Z018.datum348.exponent
  root0 := Elkies28.K28Z018.datum348.root
  root1 := Elkies28.K28Z018.datum349.root
  root2 := Elkies28.K28Z018.datum350.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144605)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65765, by decide⟩ ⟨65766, by decide⟩ ⟨65767, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144605) = [(65765, 2), (65766, 2), (65767, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum348 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum349 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum350 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum348 (mem328 Elkies28.K28Z018.datum348 hm0) ⟨65765, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum349 (mem328 Elkies28.K28Z018.datum349 hm1) ⟨65766, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum350 (mem328 Elkies28.K28Z018.datum350 hm2) ⟨65767, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144605

namespace Row144606
local instance : Fact (Nat.Prime 826831) := ⟨Elkies28.K28Z018.datum351.prime⟩
noncomputable def split : SplitData 826831 where
  t0 := Elkies28.K28Z018.datum351.translatedRoot
  t1 := Elkies28.K28Z018.datum352.translatedRoot
  t2 := Elkies28.K28Z018.datum353.translatedRoot
  exponent := Elkies28.K28Z018.datum351.exponent
  root0 := Elkies28.K28Z018.datum351.root
  root1 := Elkies28.K28Z018.datum352.root
  root2 := Elkies28.K28Z018.datum353.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144606)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65768, by decide⟩ ⟨65769, by decide⟩ ⟨65770, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144606) = [(65768, 2), (65769, 2), (65770, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum351 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum352 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum353 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum351 (mem328 Elkies28.K28Z018.datum351 hm0) ⟨65768, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum352 (mem328 Elkies28.K28Z018.datum352 hm1) ⟨65769, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum353 (mem328 Elkies28.K28Z018.datum353 hm2) ⟨65770, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144606

namespace Row144607
local instance : Fact (Nat.Prime 826883) := ⟨Elkies28.K28Z018.datum356.prime⟩
noncomputable def split : SplitData 826883 where
  t0 := Elkies28.K28Z018.datum356.translatedRoot
  t1 := Elkies28.K28Z018.datum357.translatedRoot
  t2 := Elkies28.K28Z018.datum358.translatedRoot
  exponent := Elkies28.K28Z018.datum356.exponent
  root0 := Elkies28.K28Z018.datum356.root
  root1 := Elkies28.K28Z018.datum357.root
  root2 := Elkies28.K28Z018.datum358.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144607)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65773, by decide⟩ ⟨65774, by decide⟩ ⟨65775, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144607) = [(65773, 2), (65774, 2), (65775, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum356 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum357 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum358 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum356 (mem328 Elkies28.K28Z018.datum356 hm0) ⟨65773, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum357 (mem328 Elkies28.K28Z018.datum357 hm1) ⟨65774, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum358 (mem328 Elkies28.K28Z018.datum358 hm2) ⟨65775, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144607

namespace Row144608
local instance : Fact (Nat.Prime 826907) := ⟨Elkies28.K28Z018.datum359.prime⟩
noncomputable def split : SplitData 826907 where
  t0 := Elkies28.K28Z018.datum359.translatedRoot
  t1 := Elkies28.K28Z018.datum360.translatedRoot
  t2 := Elkies28.K28Z018.datum361.translatedRoot
  exponent := Elkies28.K28Z018.datum359.exponent
  root0 := Elkies28.K28Z018.datum359.root
  root1 := Elkies28.K28Z018.datum360.root
  root2 := Elkies28.K28Z018.datum361.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144608)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65776, by decide⟩ ⟨65777, by decide⟩ ⟨65778, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144608) = [(65776, 2), (65777, 2), (65778, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum359 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum360 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum361 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum359 (mem328 Elkies28.K28Z018.datum359 hm0) ⟨65776, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum360 (mem328 Elkies28.K28Z018.datum360 hm1) ⟨65777, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum361 (mem328 Elkies28.K28Z018.datum361 hm2) ⟨65778, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144608

namespace Row144609
local instance : Fact (Nat.Prime 826927) := ⟨Elkies28.K28Z018.datum363.prime⟩
noncomputable def split : SplitData 826927 where
  t0 := Elkies28.K28Z018.datum363.translatedRoot
  t1 := Elkies28.K28Z018.datum364.translatedRoot
  t2 := Elkies28.K28Z018.datum365.translatedRoot
  exponent := Elkies28.K28Z018.datum363.exponent
  root0 := Elkies28.K28Z018.datum363.root
  root1 := Elkies28.K28Z018.datum364.root
  root2 := Elkies28.K28Z018.datum365.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144609)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65780, by decide⟩ ⟨65781, by decide⟩ ⟨65782, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144609) = [(65780, 2), (65781, 2), (65782, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum363 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum364 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum365 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum363 (mem328 Elkies28.K28Z018.datum363 hm0) ⟨65780, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum364 (mem328 Elkies28.K28Z018.datum364 hm1) ⟨65781, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum365 (mem328 Elkies28.K28Z018.datum365 hm2) ⟨65782, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144609

namespace Row144610
local instance : Fact (Nat.Prime 827009) := ⟨Elkies28.K28Z018.datum372.prime⟩
noncomputable def split : SplitData 827009 where
  t0 := Elkies28.K28Z018.datum372.translatedRoot
  t1 := Elkies28.K28Z018.datum373.translatedRoot
  t2 := Elkies28.K28Z018.datum374.translatedRoot
  exponent := Elkies28.K28Z018.datum372.exponent
  root0 := Elkies28.K28Z018.datum372.root
  root1 := Elkies28.K28Z018.datum373.root
  root2 := Elkies28.K28Z018.datum374.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144610)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65789, by decide⟩ ⟨65790, by decide⟩ ⟨65791, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144610) = [(65789, 2), (65790, 2), (65791, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum372 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum373 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum374 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum372 (mem328 Elkies28.K28Z018.datum372 hm0) ⟨65789, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum373 (mem328 Elkies28.K28Z018.datum373 hm1) ⟨65790, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum374 (mem328 Elkies28.K28Z018.datum374 hm2) ⟨65791, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144610

namespace Row144611
local instance : Fact (Nat.Prime 827143) := ⟨Elkies28.K28Z018.datum380.prime⟩
noncomputable def split : SplitData 827143 where
  t0 := Elkies28.K28Z018.datum380.translatedRoot
  t1 := Elkies28.K28Z018.datum381.translatedRoot
  t2 := Elkies28.K28Z018.datum382.translatedRoot
  exponent := Elkies28.K28Z018.datum380.exponent
  root0 := Elkies28.K28Z018.datum380.root
  root1 := Elkies28.K28Z018.datum381.root
  root2 := Elkies28.K28Z018.datum382.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144611)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65797, by decide⟩ ⟨65798, by decide⟩ ⟨65799, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144611) = [(65797, 2), (65798, 2), (65799, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum380 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum381 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum382 ∈ Elkies28.K28C328.rawData := by simp [Elkies28.K28C328.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum380 (mem328 Elkies28.K28Z018.datum380 hm0) ⟨65797, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum381 (mem328 Elkies28.K28Z018.datum381 hm1) ⟨65798, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum382 (mem328 Elkies28.K28Z018.datum382 hm2) ⟨65799, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144611

namespace Row144612
local instance : Fact (Nat.Prime 827227) := ⟨Elkies28.K28Z018.datum385.prime⟩
noncomputable def split : SplitData 827227 where
  t0 := Elkies28.K28Z018.datum385.translatedRoot
  t1 := Elkies28.K28Z018.datum386.translatedRoot
  t2 := Elkies28.K28Z018.datum387.translatedRoot
  exponent := Elkies28.K28Z018.datum385.exponent
  root0 := Elkies28.K28Z018.datum385.root
  root1 := Elkies28.K28Z018.datum386.root
  root2 := Elkies28.K28Z018.datum387.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144612)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65802, by decide⟩ ⟨65803, by decide⟩ ⟨65804, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144612) = [(65802, 2), (65803, 2), (65804, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum385 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum386 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum387 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum385 (mem329 Elkies28.K28Z018.datum385 hm0) ⟨65802, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum386 (mem329 Elkies28.K28Z018.datum386 hm1) ⟨65803, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum387 (mem329 Elkies28.K28Z018.datum387 hm2) ⟨65804, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144612

namespace Row144613
local instance : Fact (Nat.Prime 827389) := ⟨Elkies28.K28Z018.datum394.prime⟩
noncomputable def split : SplitData 827389 where
  t0 := Elkies28.K28Z018.datum394.translatedRoot
  t1 := Elkies28.K28Z018.datum395.translatedRoot
  t2 := Elkies28.K28Z018.datum396.translatedRoot
  exponent := Elkies28.K28Z018.datum394.exponent
  root0 := Elkies28.K28Z018.datum394.root
  root1 := Elkies28.K28Z018.datum395.root
  root2 := Elkies28.K28Z018.datum396.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144613)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65811, by decide⟩ ⟨65812, by decide⟩ ⟨65813, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144613) = [(65811, 2), (65812, 2), (65813, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum394 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum395 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum396 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum394 (mem329 Elkies28.K28Z018.datum394 hm0) ⟨65811, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum395 (mem329 Elkies28.K28Z018.datum395 hm1) ⟨65812, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum396 (mem329 Elkies28.K28Z018.datum396 hm2) ⟨65813, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144613

namespace Row144614
local instance : Fact (Nat.Prime 827429) := ⟨Elkies28.K28Z018.datum399.prime⟩
noncomputable def split : SplitData 827429 where
  t0 := Elkies28.K28Z018.datum399.translatedRoot
  t1 := Elkies28.K28Z018.datum400.translatedRoot
  t2 := Elkies28.K28Z018.datum401.translatedRoot
  exponent := Elkies28.K28Z018.datum399.exponent
  root0 := Elkies28.K28Z018.datum399.root
  root1 := Elkies28.K28Z018.datum400.root
  root2 := Elkies28.K28Z018.datum401.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144614)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65816, by decide⟩ ⟨65817, by decide⟩ ⟨65818, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144614) = [(65816, 2), (65817, 2), (65818, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum399 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum400 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum401 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum399 (mem329 Elkies28.K28Z018.datum399 hm0) ⟨65816, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum400 (mem329 Elkies28.K28Z018.datum400 hm1) ⟨65817, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum401 (mem329 Elkies28.K28Z018.datum401 hm2) ⟨65818, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144614

namespace Row144615
local instance : Fact (Nat.Prime 827443) := ⟨Elkies28.K28Z018.datum402.prime⟩
noncomputable def split : SplitData 827443 where
  t0 := Elkies28.K28Z018.datum402.translatedRoot
  t1 := Elkies28.K28Z018.datum403.translatedRoot
  t2 := Elkies28.K28Z018.datum404.translatedRoot
  exponent := Elkies28.K28Z018.datum402.exponent
  root0 := Elkies28.K28Z018.datum402.root
  root1 := Elkies28.K28Z018.datum403.root
  root2 := Elkies28.K28Z018.datum404.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144615)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65819, by decide⟩ ⟨65820, by decide⟩ ⟨65821, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144615) = [(65819, 2), (65820, 2), (65821, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum402 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum403 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum404 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum402 (mem329 Elkies28.K28Z018.datum402 hm0) ⟨65819, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum403 (mem329 Elkies28.K28Z018.datum403 hm1) ⟨65820, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum404 (mem329 Elkies28.K28Z018.datum404 hm2) ⟨65821, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144615

namespace Row144616
local instance : Fact (Nat.Prime 827549) := ⟨Elkies28.K28Z018.datum408.prime⟩
noncomputable def split : SplitData 827549 where
  t0 := Elkies28.K28Z018.datum408.translatedRoot
  t1 := Elkies28.K28Z018.datum409.translatedRoot
  t2 := Elkies28.K28Z018.datum410.translatedRoot
  exponent := Elkies28.K28Z018.datum408.exponent
  root0 := Elkies28.K28Z018.datum408.root
  root1 := Elkies28.K28Z018.datum409.root
  root2 := Elkies28.K28Z018.datum410.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144616)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65825, by decide⟩ ⟨65826, by decide⟩ ⟨65827, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144616) = [(65825, 2), (65826, 2), (65827, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum408 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum409 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum410 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum408 (mem329 Elkies28.K28Z018.datum408 hm0) ⟨65825, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum409 (mem329 Elkies28.K28Z018.datum409 hm1) ⟨65826, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum410 (mem329 Elkies28.K28Z018.datum410 hm2) ⟨65827, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144616

namespace Row144617
local instance : Fact (Nat.Prime 827639) := ⟨Elkies28.K28Z018.datum414.prime⟩
noncomputable def split : SplitData 827639 where
  t0 := Elkies28.K28Z018.datum414.translatedRoot
  t1 := Elkies28.K28Z018.datum415.translatedRoot
  t2 := Elkies28.K28Z018.datum416.translatedRoot
  exponent := Elkies28.K28Z018.datum414.exponent
  root0 := Elkies28.K28Z018.datum414.root
  root1 := Elkies28.K28Z018.datum415.root
  root2 := Elkies28.K28Z018.datum416.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144617)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65831, by decide⟩ ⟨65832, by decide⟩ ⟨65833, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144617) = [(65831, 2), (65832, 2), (65833, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum414 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum415 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum416 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum414 (mem329 Elkies28.K28Z018.datum414 hm0) ⟨65831, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum415 (mem329 Elkies28.K28Z018.datum415 hm1) ⟨65832, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum416 (mem329 Elkies28.K28Z018.datum416 hm2) ⟨65833, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144617

namespace Row144618
local instance : Fact (Nat.Prime 827719) := ⟨Elkies28.K28Z018.datum421.prime⟩
noncomputable def split : SplitData 827719 where
  t0 := Elkies28.K28Z018.datum421.translatedRoot
  t1 := Elkies28.K28Z018.datum422.translatedRoot
  t2 := Elkies28.K28Z018.datum423.translatedRoot
  exponent := Elkies28.K28Z018.datum421.exponent
  root0 := Elkies28.K28Z018.datum421.root
  root1 := Elkies28.K28Z018.datum422.root
  root2 := Elkies28.K28Z018.datum423.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144618)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65838, by decide⟩ ⟨65839, by decide⟩ ⟨65840, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144618) = [(65838, 2), (65839, 2), (65840, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum421 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum422 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum423 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum421 (mem329 Elkies28.K28Z018.datum421 hm0) ⟨65838, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum422 (mem329 Elkies28.K28Z018.datum422 hm1) ⟨65839, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum423 (mem329 Elkies28.K28Z018.datum423 hm2) ⟨65840, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144618

namespace Row144619
local instance : Fact (Nat.Prime 827821) := ⟨Elkies28.K28Z018.datum428.prime⟩
noncomputable def split : SplitData 827821 where
  t0 := Elkies28.K28Z018.datum428.translatedRoot
  t1 := Elkies28.K28Z018.datum429.translatedRoot
  t2 := Elkies28.K28Z018.datum430.translatedRoot
  exponent := Elkies28.K28Z018.datum428.exponent
  root0 := Elkies28.K28Z018.datum428.root
  root1 := Elkies28.K28Z018.datum429.root
  root2 := Elkies28.K28Z018.datum430.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144619)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65845, by decide⟩ ⟨65846, by decide⟩ ⟨65847, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144619) = [(65845, 2), (65846, 2), (65847, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum428 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum429 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum430 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum428 (mem329 Elkies28.K28Z018.datum428 hm0) ⟨65845, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum429 (mem329 Elkies28.K28Z018.datum429 hm1) ⟨65846, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum430 (mem329 Elkies28.K28Z018.datum430 hm2) ⟨65847, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144619

namespace Row144620
local instance : Fact (Nat.Prime 827843) := ⟨Elkies28.K28Z018.datum432.prime⟩
noncomputable def split : SplitData 827843 where
  t0 := Elkies28.K28Z018.datum432.translatedRoot
  t1 := Elkies28.K28Z018.datum433.translatedRoot
  t2 := Elkies28.K28Z018.datum434.translatedRoot
  exponent := Elkies28.K28Z018.datum432.exponent
  root0 := Elkies28.K28Z018.datum432.root
  root1 := Elkies28.K28Z018.datum433.root
  root2 := Elkies28.K28Z018.datum434.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144620)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65849, by decide⟩ ⟨65850, by decide⟩ ⟨65851, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144620) = [(65849, 2), (65850, 2), (65851, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum432 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum433 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum434 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum432 (mem329 Elkies28.K28Z018.datum432 hm0) ⟨65849, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum433 (mem329 Elkies28.K28Z018.datum433 hm1) ⟨65850, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum434 (mem329 Elkies28.K28Z018.datum434 hm2) ⟨65851, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144620

namespace Row144621
local instance : Fact (Nat.Prime 827987) := ⟨Elkies28.K28Z018.datum443.prime⟩
noncomputable def split : SplitData 827987 where
  t0 := Elkies28.K28Z018.datum443.translatedRoot
  t1 := Elkies28.K28Z018.datum444.translatedRoot
  t2 := Elkies28.K28Z018.datum445.translatedRoot
  exponent := Elkies28.K28Z018.datum443.exponent
  root0 := Elkies28.K28Z018.datum443.root
  root1 := Elkies28.K28Z018.datum444.root
  root2 := Elkies28.K28Z018.datum445.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144621)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65860, by decide⟩ ⟨65861, by decide⟩ ⟨65862, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144621) = [(65860, 2), (65861, 2), (65862, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum443 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum444 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum445 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum443 (mem329 Elkies28.K28Z018.datum443 hm0) ⟨65860, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum444 (mem329 Elkies28.K28Z018.datum444 hm1) ⟨65861, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum445 (mem329 Elkies28.K28Z018.datum445 hm2) ⟨65862, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144621

namespace Row144622
local instance : Fact (Nat.Prime 828011) := ⟨Elkies28.K28Z018.datum447.prime⟩
noncomputable def split : SplitData 828011 where
  t0 := Elkies28.K28Z018.datum447.translatedRoot
  t1 := Elkies28.K28Z018.datum448.translatedRoot
  t2 := Elkies28.K28Z018.datum449.translatedRoot
  exponent := Elkies28.K28Z018.datum447.exponent
  root0 := Elkies28.K28Z018.datum447.root
  root1 := Elkies28.K28Z018.datum448.root
  root2 := Elkies28.K28Z018.datum449.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144622)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65864, by decide⟩ ⟨65865, by decide⟩ ⟨65866, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144622) = [(65864, 2), (65865, 2), (65866, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum447 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum448 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum449 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum447 (mem329 Elkies28.K28Z018.datum447 hm0) ⟨65864, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum448 (mem329 Elkies28.K28Z018.datum448 hm1) ⟨65865, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum449 (mem329 Elkies28.K28Z018.datum449 hm2) ⟨65866, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144622

namespace Row144623
local instance : Fact (Nat.Prime 828133) := ⟨Elkies28.K28Z018.datum457.prime⟩
noncomputable def split : SplitData 828133 where
  t0 := Elkies28.K28Z018.datum457.translatedRoot
  t1 := Elkies28.K28Z018.datum458.translatedRoot
  t2 := Elkies28.K28Z018.datum459.translatedRoot
  exponent := Elkies28.K28Z018.datum457.exponent
  root0 := Elkies28.K28Z018.datum457.root
  root1 := Elkies28.K28Z018.datum458.root
  root2 := Elkies28.K28Z018.datum459.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144623)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65874, by decide⟩ ⟨65875, by decide⟩ ⟨65876, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144623) = [(65874, 2), (65875, 2), (65876, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum457 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum458 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum459 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum457 (mem329 Elkies28.K28Z018.datum457 hm0) ⟨65874, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum458 (mem329 Elkies28.K28Z018.datum458 hm1) ⟨65875, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum459 (mem329 Elkies28.K28Z018.datum459 hm2) ⟨65876, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144623

namespace Row144624
local instance : Fact (Nat.Prime 828169) := ⟨Elkies28.K28Z018.datum460.prime⟩
noncomputable def split : SplitData 828169 where
  t0 := Elkies28.K28Z018.datum460.translatedRoot
  t1 := Elkies28.K28Z018.datum461.translatedRoot
  t2 := Elkies28.K28Z018.datum462.translatedRoot
  exponent := Elkies28.K28Z018.datum460.exponent
  root0 := Elkies28.K28Z018.datum460.root
  root1 := Elkies28.K28Z018.datum461.root
  root2 := Elkies28.K28Z018.datum462.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144624)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65877, by decide⟩ ⟨65878, by decide⟩ ⟨65879, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144624) = [(65877, 2), (65878, 2), (65879, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum460 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum461 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum462 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum460 (mem329 Elkies28.K28Z018.datum460 hm0) ⟨65877, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum461 (mem329 Elkies28.K28Z018.datum461 hm1) ⟨65878, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum462 (mem329 Elkies28.K28Z018.datum462 hm2) ⟨65879, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144624

namespace Row144625
local instance : Fact (Nat.Prime 828209) := ⟨Elkies28.K28Z018.datum464.prime⟩
noncomputable def split : SplitData 828209 where
  t0 := Elkies28.K28Z018.datum464.translatedRoot
  t1 := Elkies28.K28Z018.datum465.translatedRoot
  t2 := Elkies28.K28Z018.datum466.translatedRoot
  exponent := Elkies28.K28Z018.datum464.exponent
  root0 := Elkies28.K28Z018.datum464.root
  root1 := Elkies28.K28Z018.datum465.root
  root2 := Elkies28.K28Z018.datum466.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144625)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65881, by decide⟩ ⟨65882, by decide⟩ ⟨65883, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144625) = [(65881, 2), (65882, 2), (65883, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum464 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum465 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum466 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum464 (mem329 Elkies28.K28Z018.datum464 hm0) ⟨65881, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum465 (mem329 Elkies28.K28Z018.datum465 hm1) ⟨65882, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum466 (mem329 Elkies28.K28Z018.datum466 hm2) ⟨65883, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144625

namespace Row144626
local instance : Fact (Nat.Prime 828371) := ⟨Elkies28.K28Z018.datum470.prime⟩
noncomputable def split : SplitData 828371 where
  t0 := Elkies28.K28Z018.datum470.translatedRoot
  t1 := Elkies28.K28Z018.datum471.translatedRoot
  t2 := Elkies28.K28Z018.datum472.translatedRoot
  exponent := Elkies28.K28Z018.datum470.exponent
  root0 := Elkies28.K28Z018.datum470.root
  root1 := Elkies28.K28Z018.datum471.root
  root2 := Elkies28.K28Z018.datum472.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144626)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65887, by decide⟩ ⟨65888, by decide⟩ ⟨65889, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144626) = [(65887, 2), (65888, 2), (65889, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum470 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum471 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum472 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum470 (mem329 Elkies28.K28Z018.datum470 hm0) ⟨65887, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum471 (mem329 Elkies28.K28Z018.datum471 hm1) ⟨65888, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum472 (mem329 Elkies28.K28Z018.datum472 hm2) ⟨65889, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144626

namespace Row144627
local instance : Fact (Nat.Prime 828397) := ⟨Elkies28.K28Z018.datum475.prime⟩
noncomputable def split : SplitData 828397 where
  t0 := Elkies28.K28Z018.datum475.translatedRoot
  t1 := Elkies28.K28Z018.datum476.translatedRoot
  t2 := Elkies28.K28Z018.datum477.translatedRoot
  exponent := Elkies28.K28Z018.datum475.exponent
  root0 := Elkies28.K28Z018.datum475.root
  root1 := Elkies28.K28Z018.datum476.root
  root2 := Elkies28.K28Z018.datum477.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144627)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65892, by decide⟩ ⟨65893, by decide⟩ ⟨65894, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144627) = [(65892, 2), (65893, 2), (65894, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum475 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum476 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum477 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum475 (mem329 Elkies28.K28Z018.datum475 hm0) ⟨65892, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum476 (mem329 Elkies28.K28Z018.datum476 hm1) ⟨65893, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum477 (mem329 Elkies28.K28Z018.datum477 hm2) ⟨65894, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144627

namespace Row144628
local instance : Fact (Nat.Prime 828407) := ⟨Elkies28.K28Z018.datum478.prime⟩
noncomputable def split : SplitData 828407 where
  t0 := Elkies28.K28Z018.datum478.translatedRoot
  t1 := Elkies28.K28Z018.datum479.translatedRoot
  t2 := Elkies28.K28Z018.datum480.translatedRoot
  exponent := Elkies28.K28Z018.datum478.exponent
  root0 := Elkies28.K28Z018.datum478.root
  root1 := Elkies28.K28Z018.datum479.root
  root2 := Elkies28.K28Z018.datum480.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144628)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65895, by decide⟩ ⟨65896, by decide⟩ ⟨65897, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144628) = [(65895, 2), (65896, 2), (65897, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum478 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum479 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum480 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum478 (mem329 Elkies28.K28Z018.datum478 hm0) ⟨65895, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum479 (mem329 Elkies28.K28Z018.datum479 hm1) ⟨65896, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum480 (mem329 Elkies28.K28Z018.datum480 hm2) ⟨65897, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144628

namespace Row144629
local instance : Fact (Nat.Prime 828431) := ⟨Elkies28.K28Z018.datum481.prime⟩
noncomputable def split : SplitData 828431 where
  t0 := Elkies28.K28Z018.datum481.translatedRoot
  t1 := Elkies28.K28Z018.datum482.translatedRoot
  t2 := Elkies28.K28Z018.datum483.translatedRoot
  exponent := Elkies28.K28Z018.datum481.exponent
  root0 := Elkies28.K28Z018.datum481.root
  root1 := Elkies28.K28Z018.datum482.root
  root2 := Elkies28.K28Z018.datum483.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144629)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65898, by decide⟩ ⟨65899, by decide⟩ ⟨65900, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144629) = [(65898, 2), (65899, 2), (65900, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum481 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum482 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum483 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum481 (mem329 Elkies28.K28Z018.datum481 hm0) ⟨65898, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum482 (mem329 Elkies28.K28Z018.datum482 hm1) ⟨65899, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum483 (mem329 Elkies28.K28Z018.datum483 hm2) ⟨65900, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144629

namespace Row144630
local instance : Fact (Nat.Prime 828547) := ⟨Elkies28.K28Z018.datum486.prime⟩
noncomputable def split : SplitData 828547 where
  t0 := Elkies28.K28Z018.datum486.translatedRoot
  t1 := Elkies28.K28Z018.datum487.translatedRoot
  t2 := Elkies28.K28Z018.datum488.translatedRoot
  exponent := Elkies28.K28Z018.datum486.exponent
  root0 := Elkies28.K28Z018.datum486.root
  root1 := Elkies28.K28Z018.datum487.root
  root2 := Elkies28.K28Z018.datum488.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144630)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65903, by decide⟩ ⟨65904, by decide⟩ ⟨65905, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144630) = [(65903, 2), (65904, 2), (65905, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum486 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum487 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum488 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum486 (mem329 Elkies28.K28Z018.datum486 hm0) ⟨65903, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum487 (mem329 Elkies28.K28Z018.datum487 hm1) ⟨65904, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum488 (mem329 Elkies28.K28Z018.datum488 hm2) ⟨65905, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144630

namespace Row144631
local instance : Fact (Nat.Prime 828757) := ⟨Elkies28.K28Z018.datum498.prime⟩
noncomputable def split : SplitData 828757 where
  t0 := Elkies28.K28Z018.datum498.translatedRoot
  t1 := Elkies28.K28Z018.datum499.translatedRoot
  t2 := Elkies28.K28Z018.datum500.translatedRoot
  exponent := Elkies28.K28Z018.datum498.exponent
  root0 := Elkies28.K28Z018.datum498.root
  root1 := Elkies28.K28Z018.datum499.root
  root2 := Elkies28.K28Z018.datum500.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144631)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65915, by decide⟩ ⟨65916, by decide⟩ ⟨65917, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144631) = [(65915, 2), (65916, 2), (65917, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum498 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum499 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum500 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum498 (mem329 Elkies28.K28Z018.datum498 hm0) ⟨65915, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum499 (mem329 Elkies28.K28Z018.datum499 hm1) ⟨65916, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum500 (mem329 Elkies28.K28Z018.datum500 hm2) ⟨65917, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144631

namespace Row144632
local instance : Fact (Nat.Prime 828823) := ⟨Elkies28.K28Z018.datum505.prime⟩
noncomputable def split : SplitData 828823 where
  t0 := Elkies28.K28Z018.datum505.translatedRoot
  t1 := Elkies28.K28Z018.datum506.translatedRoot
  t2 := Elkies28.K28Z018.datum507.translatedRoot
  exponent := Elkies28.K28Z018.datum505.exponent
  root0 := Elkies28.K28Z018.datum505.root
  root1 := Elkies28.K28Z018.datum506.root
  root2 := Elkies28.K28Z018.datum507.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144632)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65922, by decide⟩ ⟨65923, by decide⟩ ⟨65924, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144632) = [(65922, 2), (65923, 2), (65924, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum505 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum506 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum507 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum505 (mem329 Elkies28.K28Z018.datum505 hm0) ⟨65922, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum506 (mem329 Elkies28.K28Z018.datum506 hm1) ⟨65923, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum507 (mem329 Elkies28.K28Z018.datum507 hm2) ⟨65924, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144632

namespace Row144633
local instance : Fact (Nat.Prime 829069) := ⟨Elkies28.K28Z018.datum516.prime⟩
noncomputable def split : SplitData 829069 where
  t0 := Elkies28.K28Z018.datum516.translatedRoot
  t1 := Elkies28.K28Z018.datum517.translatedRoot
  t2 := Elkies28.K28Z018.datum518.translatedRoot
  exponent := Elkies28.K28Z018.datum516.exponent
  root0 := Elkies28.K28Z018.datum516.root
  root1 := Elkies28.K28Z018.datum517.root
  root2 := Elkies28.K28Z018.datum518.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144633)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65933, by decide⟩ ⟨65934, by decide⟩ ⟨65935, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144633) = [(65933, 2), (65934, 2), (65935, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum516 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum517 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum518 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum516 (mem329 Elkies28.K28Z018.datum516 hm0) ⟨65933, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum517 (mem329 Elkies28.K28Z018.datum517 hm1) ⟨65934, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum518 (mem329 Elkies28.K28Z018.datum518 hm2) ⟨65935, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144633

namespace Row144634
local instance : Fact (Nat.Prime 829093) := ⟨Elkies28.K28Z018.datum519.prime⟩
noncomputable def split : SplitData 829093 where
  t0 := Elkies28.K28Z018.datum519.translatedRoot
  t1 := Elkies28.K28Z018.datum520.translatedRoot
  t2 := Elkies28.K28Z018.datum521.translatedRoot
  exponent := Elkies28.K28Z018.datum519.exponent
  root0 := Elkies28.K28Z018.datum519.root
  root1 := Elkies28.K28Z018.datum520.root
  root2 := Elkies28.K28Z018.datum521.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144634)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65936, by decide⟩ ⟨65937, by decide⟩ ⟨65938, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144634) = [(65936, 2), (65937, 2), (65938, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum519 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum520 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum521 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum519 (mem329 Elkies28.K28Z018.datum519 hm0) ⟨65936, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum520 (mem329 Elkies28.K28Z018.datum520 hm1) ⟨65937, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum521 (mem329 Elkies28.K28Z018.datum521 hm2) ⟨65938, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144634

namespace Row144635
local instance : Fact (Nat.Prime 829223) := ⟨Elkies28.K28Z018.datum526.prime⟩
noncomputable def split : SplitData 829223 where
  t0 := Elkies28.K28Z018.datum526.translatedRoot
  t1 := Elkies28.K28Z018.datum527.translatedRoot
  t2 := Elkies28.K28Z018.datum528.translatedRoot
  exponent := Elkies28.K28Z018.datum526.exponent
  root0 := Elkies28.K28Z018.datum526.root
  root1 := Elkies28.K28Z018.datum527.root
  root2 := Elkies28.K28Z018.datum528.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144635)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65943, by decide⟩ ⟨65944, by decide⟩ ⟨65945, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144635) = [(65943, 2), (65944, 2), (65945, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum526 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum527 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum528 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum526 (mem329 Elkies28.K28Z018.datum526 hm0) ⟨65943, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum527 (mem329 Elkies28.K28Z018.datum527 hm1) ⟨65944, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum528 (mem329 Elkies28.K28Z018.datum528 hm2) ⟨65945, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144635

namespace Row144636
local instance : Fact (Nat.Prime 829249) := ⟨Elkies28.K28Z018.datum529.prime⟩
noncomputable def split : SplitData 829249 where
  t0 := Elkies28.K28Z018.datum529.translatedRoot
  t1 := Elkies28.K28Z018.datum530.translatedRoot
  t2 := Elkies28.K28Z018.datum531.translatedRoot
  exponent := Elkies28.K28Z018.datum529.exponent
  root0 := Elkies28.K28Z018.datum529.root
  root1 := Elkies28.K28Z018.datum530.root
  root2 := Elkies28.K28Z018.datum531.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144636)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65946, by decide⟩ ⟨65947, by decide⟩ ⟨65948, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144636) = [(65946, 2), (65947, 2), (65948, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum529 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum530 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum531 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum529 (mem329 Elkies28.K28Z018.datum529 hm0) ⟨65946, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum530 (mem329 Elkies28.K28Z018.datum530 hm1) ⟨65947, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum531 (mem329 Elkies28.K28Z018.datum531 hm2) ⟨65948, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144636

namespace Row144637
local instance : Fact (Nat.Prime 829267) := ⟨Elkies28.K28Z018.datum532.prime⟩
noncomputable def split : SplitData 829267 where
  t0 := Elkies28.K28Z018.datum532.translatedRoot
  t1 := Elkies28.K28Z018.datum533.translatedRoot
  t2 := Elkies28.K28Z018.datum534.translatedRoot
  exponent := Elkies28.K28Z018.datum532.exponent
  root0 := Elkies28.K28Z018.datum532.root
  root1 := Elkies28.K28Z018.datum533.root
  root2 := Elkies28.K28Z018.datum534.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144637)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65949, by decide⟩ ⟨65950, by decide⟩ ⟨65951, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144637) = [(65949, 2), (65950, 2), (65951, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum532 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum533 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum534 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum532 (mem329 Elkies28.K28Z018.datum532 hm0) ⟨65949, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum533 (mem329 Elkies28.K28Z018.datum533 hm1) ⟨65950, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum534 (mem329 Elkies28.K28Z018.datum534 hm2) ⟨65951, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144637

namespace Row144638
local instance : Fact (Nat.Prime 829319) := ⟨Elkies28.K28Z018.datum537.prime⟩
noncomputable def split : SplitData 829319 where
  t0 := Elkies28.K28Z018.datum537.translatedRoot
  t1 := Elkies28.K28Z018.datum538.translatedRoot
  t2 := Elkies28.K28Z018.datum539.translatedRoot
  exponent := Elkies28.K28Z018.datum537.exponent
  root0 := Elkies28.K28Z018.datum537.root
  root1 := Elkies28.K28Z018.datum538.root
  root2 := Elkies28.K28Z018.datum539.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144638)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65954, by decide⟩ ⟨65955, by decide⟩ ⟨65956, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144638) = [(65954, 2), (65955, 2), (65956, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum537 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum538 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum539 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum537 (mem329 Elkies28.K28Z018.datum537 hm0) ⟨65954, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum538 (mem329 Elkies28.K28Z018.datum538 hm1) ⟨65955, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum539 (mem329 Elkies28.K28Z018.datum539 hm2) ⟨65956, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144638

namespace Row144639
local instance : Fact (Nat.Prime 829501) := ⟨Elkies28.K28Z018.datum544.prime⟩
noncomputable def split : SplitData 829501 where
  t0 := Elkies28.K28Z018.datum544.translatedRoot
  t1 := Elkies28.K28Z018.datum545.translatedRoot
  t2 := Elkies28.K28Z018.datum546.translatedRoot
  exponent := Elkies28.K28Z018.datum544.exponent
  root0 := Elkies28.K28Z018.datum544.root
  root1 := Elkies28.K28Z018.datum545.root
  root2 := Elkies28.K28Z018.datum546.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144639)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65961, by decide⟩ ⟨65962, by decide⟩ ⟨65963, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144639) = [(65961, 2), (65962, 2), (65963, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum544 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum545 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum546 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum544 (mem329 Elkies28.K28Z018.datum544 hm0) ⟨65961, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum545 (mem329 Elkies28.K28Z018.datum545 hm1) ⟨65962, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum546 (mem329 Elkies28.K28Z018.datum546 hm2) ⟨65963, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144639

namespace Row144640
local instance : Fact (Nat.Prime 829601) := ⟨Elkies28.K28Z018.datum551.prime⟩
noncomputable def split : SplitData 829601 where
  t0 := Elkies28.K28Z018.datum551.translatedRoot
  t1 := Elkies28.K28Z018.datum552.translatedRoot
  t2 := Elkies28.K28Z018.datum553.translatedRoot
  exponent := Elkies28.K28Z018.datum551.exponent
  root0 := Elkies28.K28Z018.datum551.root
  root1 := Elkies28.K28Z018.datum552.root
  root2 := Elkies28.K28Z018.datum553.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144640)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65968, by decide⟩ ⟨65969, by decide⟩ ⟨65970, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144640) = [(65968, 2), (65969, 2), (65970, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum551 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum552 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum553 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum551 (mem329 Elkies28.K28Z018.datum551 hm0) ⟨65968, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum552 (mem329 Elkies28.K28Z018.datum552 hm1) ⟨65969, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum553 (mem329 Elkies28.K28Z018.datum553 hm2) ⟨65970, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144640

namespace Row144641
local instance : Fact (Nat.Prime 829847) := ⟨Elkies28.K28Z018.datum565.prime⟩
noncomputable def split : SplitData 829847 where
  t0 := Elkies28.K28Z018.datum565.translatedRoot
  t1 := Elkies28.K28Z018.datum566.translatedRoot
  t2 := Elkies28.K28Z018.datum567.translatedRoot
  exponent := Elkies28.K28Z018.datum565.exponent
  root0 := Elkies28.K28Z018.datum565.root
  root1 := Elkies28.K28Z018.datum566.root
  root2 := Elkies28.K28Z018.datum567.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144641)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65982, by decide⟩ ⟨65983, by decide⟩ ⟨65984, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144641) = [(65982, 2), (65983, 2), (65984, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum565 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum566 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum567 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum565 (mem329 Elkies28.K28Z018.datum565 hm0) ⟨65982, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum566 (mem329 Elkies28.K28Z018.datum566 hm1) ⟨65983, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum567 (mem329 Elkies28.K28Z018.datum567 hm2) ⟨65984, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144641

namespace Row144642
local instance : Fact (Nat.Prime 829849) := ⟨Elkies28.K28Z018.datum568.prime⟩
noncomputable def split : SplitData 829849 where
  t0 := Elkies28.K28Z018.datum568.translatedRoot
  t1 := Elkies28.K28Z018.datum569.translatedRoot
  t2 := Elkies28.K28Z018.datum570.translatedRoot
  exponent := Elkies28.K28Z018.datum568.exponent
  root0 := Elkies28.K28Z018.datum568.root
  root1 := Elkies28.K28Z018.datum569.root
  root2 := Elkies28.K28Z018.datum570.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144642)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65985, by decide⟩ ⟨65986, by decide⟩ ⟨65987, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144642) = [(65985, 2), (65986, 2), (65987, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum568 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum569 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum570 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum568 (mem329 Elkies28.K28Z018.datum568 hm0) ⟨65985, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum569 (mem329 Elkies28.K28Z018.datum569 hm1) ⟨65986, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum570 (mem329 Elkies28.K28Z018.datum570 hm2) ⟨65987, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144642

namespace Row144643
local instance : Fact (Nat.Prime 829883) := ⟨Elkies28.K28Z018.datum571.prime⟩
noncomputable def split : SplitData 829883 where
  t0 := Elkies28.K28Z018.datum571.translatedRoot
  t1 := Elkies28.K28Z018.datum572.translatedRoot
  t2 := Elkies28.K28Z018.datum573.translatedRoot
  exponent := Elkies28.K28Z018.datum571.exponent
  root0 := Elkies28.K28Z018.datum571.root
  root1 := Elkies28.K28Z018.datum572.root
  root2 := Elkies28.K28Z018.datum573.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144643)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65988, by decide⟩ ⟨65989, by decide⟩ ⟨65990, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144643) = [(65988, 2), (65989, 2), (65990, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum571 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum572 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum573 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum571 (mem329 Elkies28.K28Z018.datum571 hm0) ⟨65988, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum572 (mem329 Elkies28.K28Z018.datum572 hm1) ⟨65989, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum573 (mem329 Elkies28.K28Z018.datum573 hm2) ⟨65990, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144643

namespace Row144644
local instance : Fact (Nat.Prime 829987) := ⟨Elkies28.K28Z018.datum576.prime⟩
noncomputable def split : SplitData 829987 where
  t0 := Elkies28.K28Z018.datum576.translatedRoot
  t1 := Elkies28.K28Z018.datum577.translatedRoot
  t2 := Elkies28.K28Z018.datum578.translatedRoot
  exponent := Elkies28.K28Z018.datum576.exponent
  root0 := Elkies28.K28Z018.datum576.root
  root1 := Elkies28.K28Z018.datum577.root
  root2 := Elkies28.K28Z018.datum578.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144644)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨65993, by decide⟩ ⟨65994, by decide⟩ ⟨65995, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144644) = [(65993, 2), (65994, 2), (65995, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum576 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum577 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum578 ∈ Elkies28.K28C329.rawData := by simp [Elkies28.K28C329.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum576 (mem329 Elkies28.K28Z018.datum576 hm0) ⟨65993, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum577 (mem329 Elkies28.K28Z018.datum577 hm1) ⟨65994, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum578 (mem329 Elkies28.K28Z018.datum578 hm2) ⟨65995, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144644

namespace Row144645
local instance : Fact (Nat.Prime 830143) := ⟨Elkies28.K28Z018.datum586.prime⟩
noncomputable def split : SplitData 830143 where
  t0 := Elkies28.K28Z018.datum586.translatedRoot
  t1 := Elkies28.K28Z018.datum587.translatedRoot
  t2 := Elkies28.K28Z018.datum588.translatedRoot
  exponent := Elkies28.K28Z018.datum586.exponent
  root0 := Elkies28.K28Z018.datum586.root
  root1 := Elkies28.K28Z018.datum587.root
  root2 := Elkies28.K28Z018.datum588.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144645)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66003, by decide⟩ ⟨66004, by decide⟩ ⟨66005, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144645) = [(66003, 2), (66004, 2), (66005, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum586 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum587 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum588 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum586 (mem330 Elkies28.K28Z018.datum586 hm0) ⟨66003, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum587 (mem330 Elkies28.K28Z018.datum587 hm1) ⟨66004, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum588 (mem330 Elkies28.K28Z018.datum588 hm2) ⟨66005, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144645

namespace Row144646
local instance : Fact (Nat.Prime 830153) := ⟨Elkies28.K28Z018.datum589.prime⟩
noncomputable def split : SplitData 830153 where
  t0 := Elkies28.K28Z018.datum589.translatedRoot
  t1 := Elkies28.K28Z018.datum590.translatedRoot
  t2 := Elkies28.K28Z018.datum591.translatedRoot
  exponent := Elkies28.K28Z018.datum589.exponent
  root0 := Elkies28.K28Z018.datum589.root
  root1 := Elkies28.K28Z018.datum590.root
  root2 := Elkies28.K28Z018.datum591.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144646)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66006, by decide⟩ ⟨66007, by decide⟩ ⟨66008, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144646) = [(66006, 2), (66007, 2), (66008, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum589 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum590 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum591 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum589 (mem330 Elkies28.K28Z018.datum589 hm0) ⟨66006, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum590 (mem330 Elkies28.K28Z018.datum590 hm1) ⟨66007, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum591 (mem330 Elkies28.K28Z018.datum591 hm2) ⟨66008, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144646

namespace Row144647
local instance : Fact (Nat.Prime 830257) := ⟨Elkies28.K28Z018.datum597.prime⟩
noncomputable def split : SplitData 830257 where
  t0 := Elkies28.K28Z018.datum597.translatedRoot
  t1 := Elkies28.K28Z018.datum598.translatedRoot
  t2 := Elkies28.K28Z018.datum599.translatedRoot
  exponent := Elkies28.K28Z018.datum597.exponent
  root0 := Elkies28.K28Z018.datum597.root
  root1 := Elkies28.K28Z018.datum598.root
  root2 := Elkies28.K28Z018.datum599.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144647)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66014, by decide⟩ ⟨66015, by decide⟩ ⟨66016, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144647) = [(66014, 2), (66015, 2), (66016, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum597 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum598 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum599 ∈ Elkies28.K28C330.rawData := by simp [Elkies28.K28C330.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z018.datum597 (mem330 Elkies28.K28Z018.datum597 hm0) ⟨66014, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum598 (mem330 Elkies28.K28Z018.datum598 hm1) ⟨66015, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z018.datum599 (mem330 Elkies28.K28Z018.datum599 hm2) ⟨66016, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144647

def part000 : List (Fin 149155) := [rowFin 144548, rowFin 144549, rowFin 144550, rowFin 144551, rowFin 144552, rowFin 144553, rowFin 144554, rowFin 144555, rowFin 144556, rowFin 144557]

def part001 : List (Fin 149155) := [rowFin 144558, rowFin 144559, rowFin 144560, rowFin 144561, rowFin 144562, rowFin 144563, rowFin 144564, rowFin 144565, rowFin 144566, rowFin 144567]

def part002 : List (Fin 149155) := [rowFin 144568, rowFin 144569, rowFin 144570, rowFin 144571, rowFin 144572, rowFin 144573, rowFin 144574, rowFin 144575, rowFin 144576, rowFin 144577]

def part003 : List (Fin 149155) := [rowFin 144578, rowFin 144579, rowFin 144580, rowFin 144581, rowFin 144582, rowFin 144583, rowFin 144584, rowFin 144585, rowFin 144586, rowFin 144587]

def part004 : List (Fin 149155) := [rowFin 144588, rowFin 144589, rowFin 144590, rowFin 144591, rowFin 144592, rowFin 144593, rowFin 144594, rowFin 144595, rowFin 144596, rowFin 144597]

def part005 : List (Fin 149155) := [rowFin 144598, rowFin 144599, rowFin 144600, rowFin 144601, rowFin 144602, rowFin 144603, rowFin 144604, rowFin 144605, rowFin 144606, rowFin 144607]

def part006 : List (Fin 149155) := [rowFin 144608, rowFin 144609, rowFin 144610, rowFin 144611, rowFin 144612, rowFin 144613, rowFin 144614, rowFin 144615, rowFin 144616, rowFin 144617]

def part007 : List (Fin 149155) := [rowFin 144618, rowFin 144619, rowFin 144620, rowFin 144621, rowFin 144622, rowFin 144623, rowFin 144624, rowFin 144625, rowFin 144626, rowFin 144627]

def part008 : List (Fin 149155) := [rowFin 144628, rowFin 144629, rowFin 144630, rowFin 144631, rowFin 144632, rowFin 144633, rowFin 144634, rowFin 144635, rowFin 144636, rowFin 144637]

def part009 : List (Fin 149155) := [rowFin 144638, rowFin 144639, rowFin 144640, rowFin 144641, rowFin 144642, rowFin 144643, rowFin 144644, rowFin 144645, rowFin 144646, rowFin 144647]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144548.done (And.intro Row144549.done (And.intro Row144550.done (And.intro Row144551.done (And.intro Row144552.done (And.intro Row144553.done (And.intro Row144554.done (And.intro Row144555.done (And.intro Row144556.done (Row144557.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144558.done (And.intro Row144559.done (And.intro Row144560.done (And.intro Row144561.done (And.intro Row144562.done (And.intro Row144563.done (And.intro Row144564.done (And.intro Row144565.done (And.intro Row144566.done (Row144567.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144568.done (And.intro Row144569.done (And.intro Row144570.done (And.intro Row144571.done (And.intro Row144572.done (And.intro Row144573.done (And.intro Row144574.done (And.intro Row144575.done (And.intro Row144576.done (Row144577.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144578.done (And.intro Row144579.done (And.intro Row144580.done (And.intro Row144581.done (And.intro Row144582.done (And.intro Row144583.done (And.intro Row144584.done (And.intro Row144585.done (And.intro Row144586.done (Row144587.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144588.done (And.intro Row144589.done (And.intro Row144590.done (And.intro Row144591.done (And.intro Row144592.done (And.intro Row144593.done (And.intro Row144594.done (And.intro Row144595.done (And.intro Row144596.done (Row144597.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144598.done (And.intro Row144599.done (And.intro Row144600.done (And.intro Row144601.done (And.intro Row144602.done (And.intro Row144603.done (And.intro Row144604.done (And.intro Row144605.done (And.intro Row144606.done (Row144607.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144608.done (And.intro Row144609.done (And.intro Row144610.done (And.intro Row144611.done (And.intro Row144612.done (And.intro Row144613.done (And.intro Row144614.done (And.intro Row144615.done (And.intro Row144616.done (Row144617.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144618.done (And.intro Row144619.done (And.intro Row144620.done (And.intro Row144621.done (And.intro Row144622.done (And.intro Row144623.done (And.intro Row144624.done (And.intro Row144625.done (And.intro Row144626.done (Row144627.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144628.done (And.intro Row144629.done (And.intro Row144630.done (And.intro Row144631.done (And.intro Row144632.done (And.intro Row144633.done (And.intro Row144634.done (And.intro Row144635.done (And.intro Row144636.done (Row144637.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144638.done (And.intro Row144639.done (And.intro Row144640.done (And.intro Row144641.done (And.intro Row144642.done (And.intro Row144643.done (And.intro Row144644.done (And.intro Row144645.done (And.intro Row144646.done (Row144647.done)))))))))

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
end Elkies28.ScalarShards.G110
