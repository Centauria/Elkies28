import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Z025

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G122
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem362 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C362.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N005.rawData,
    Elkies28.K28T00N045.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))

private lemma mem363 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C363.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N005.rawData,
    Elkies28.K28T00N045.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))

private lemma mem364 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C364.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N005.rawData,
    Elkies28.K28T00N045.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))

private lemma mem365 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C365.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N005.rawData,
    Elkies28.K28T00N045.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))

namespace Row145748
local instance : Fact (Nat.Prime 917251) := ⟨Elkies28.K28Z025.datum032.prime⟩
noncomputable def split : SplitData 917251 where
  t0 := Elkies28.K28Z025.datum032.translatedRoot
  t1 := Elkies28.K28Z025.datum033.translatedRoot
  t2 := Elkies28.K28Z025.datum034.translatedRoot
  exponent := Elkies28.K28Z025.datum032.exponent
  root0 := Elkies28.K28Z025.datum032.root
  root1 := Elkies28.K28Z025.datum033.root
  root2 := Elkies28.K28Z025.datum034.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145748)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72449, by decide⟩ ⟨72450, by decide⟩ ⟨72451, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145748) = [(72449, 2), (72450, 2), (72451, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum032 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum033 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum034 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum032 (mem362 Elkies28.K28Z025.datum032 hm0) ⟨72449, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum033 (mem362 Elkies28.K28Z025.datum033 hm1) ⟨72450, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum034 (mem362 Elkies28.K28Z025.datum034 hm2) ⟨72451, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145748

namespace Row145749
local instance : Fact (Nat.Prime 917407) := ⟨Elkies28.K28Z025.datum039.prime⟩
noncomputable def split : SplitData 917407 where
  t0 := Elkies28.K28Z025.datum039.translatedRoot
  t1 := Elkies28.K28Z025.datum040.translatedRoot
  t2 := Elkies28.K28Z025.datum041.translatedRoot
  exponent := Elkies28.K28Z025.datum039.exponent
  root0 := Elkies28.K28Z025.datum039.root
  root1 := Elkies28.K28Z025.datum040.root
  root2 := Elkies28.K28Z025.datum041.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145749)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72456, by decide⟩ ⟨72457, by decide⟩ ⟨72458, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145749) = [(72456, 2), (72457, 2), (72458, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum039 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum040 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum041 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum039 (mem362 Elkies28.K28Z025.datum039 hm0) ⟨72456, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum040 (mem362 Elkies28.K28Z025.datum040 hm1) ⟨72457, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum041 (mem362 Elkies28.K28Z025.datum041 hm2) ⟨72458, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145749

namespace Row145750
local instance : Fact (Nat.Prime 917471) := ⟨Elkies28.K28Z025.datum044.prime⟩
noncomputable def split : SplitData 917471 where
  t0 := Elkies28.K28Z025.datum044.translatedRoot
  t1 := Elkies28.K28Z025.datum045.translatedRoot
  t2 := Elkies28.K28Z025.datum046.translatedRoot
  exponent := Elkies28.K28Z025.datum044.exponent
  root0 := Elkies28.K28Z025.datum044.root
  root1 := Elkies28.K28Z025.datum045.root
  root2 := Elkies28.K28Z025.datum046.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145750)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72461, by decide⟩ ⟨72462, by decide⟩ ⟨72463, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145750) = [(72461, 2), (72462, 2), (72463, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum044 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum045 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum046 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum044 (mem362 Elkies28.K28Z025.datum044 hm0) ⟨72461, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum045 (mem362 Elkies28.K28Z025.datum045 hm1) ⟨72462, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum046 (mem362 Elkies28.K28Z025.datum046 hm2) ⟨72463, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145750

namespace Row145751
local instance : Fact (Nat.Prime 917519) := ⟨Elkies28.K28Z025.datum048.prime⟩
noncomputable def split : SplitData 917519 where
  t0 := Elkies28.K28Z025.datum048.translatedRoot
  t1 := Elkies28.K28Z025.datum049.translatedRoot
  t2 := Elkies28.K28Z025.datum050.translatedRoot
  exponent := Elkies28.K28Z025.datum048.exponent
  root0 := Elkies28.K28Z025.datum048.root
  root1 := Elkies28.K28Z025.datum049.root
  root2 := Elkies28.K28Z025.datum050.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145751)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72465, by decide⟩ ⟨72466, by decide⟩ ⟨72467, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145751) = [(72465, 2), (72466, 2), (72467, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum048 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum049 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum050 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum048 (mem362 Elkies28.K28Z025.datum048 hm0) ⟨72465, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum049 (mem362 Elkies28.K28Z025.datum049 hm1) ⟨72466, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum050 (mem362 Elkies28.K28Z025.datum050 hm2) ⟨72467, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145751

namespace Row145752
local instance : Fact (Nat.Prime 917549) := ⟨Elkies28.K28Z025.datum051.prime⟩
noncomputable def split : SplitData 917549 where
  t0 := Elkies28.K28Z025.datum051.translatedRoot
  t1 := Elkies28.K28Z025.datum052.translatedRoot
  t2 := Elkies28.K28Z025.datum053.translatedRoot
  exponent := Elkies28.K28Z025.datum051.exponent
  root0 := Elkies28.K28Z025.datum051.root
  root1 := Elkies28.K28Z025.datum052.root
  root2 := Elkies28.K28Z025.datum053.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145752)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72468, by decide⟩ ⟨72469, by decide⟩ ⟨72470, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145752) = [(72468, 2), (72469, 2), (72470, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum051 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum052 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum053 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum051 (mem362 Elkies28.K28Z025.datum051 hm0) ⟨72468, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum052 (mem362 Elkies28.K28Z025.datum052 hm1) ⟨72469, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum053 (mem362 Elkies28.K28Z025.datum053 hm2) ⟨72470, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145752

namespace Row145753
local instance : Fact (Nat.Prime 917659) := ⟨Elkies28.K28Z025.datum057.prime⟩
noncomputable def split : SplitData 917659 where
  t0 := Elkies28.K28Z025.datum057.translatedRoot
  t1 := Elkies28.K28Z025.datum058.translatedRoot
  t2 := Elkies28.K28Z025.datum059.translatedRoot
  exponent := Elkies28.K28Z025.datum057.exponent
  root0 := Elkies28.K28Z025.datum057.root
  root1 := Elkies28.K28Z025.datum058.root
  root2 := Elkies28.K28Z025.datum059.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145753)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72474, by decide⟩ ⟨72475, by decide⟩ ⟨72476, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145753) = [(72474, 2), (72475, 2), (72476, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum057 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum058 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum059 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum057 (mem362 Elkies28.K28Z025.datum057 hm0) ⟨72474, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum058 (mem362 Elkies28.K28Z025.datum058 hm1) ⟨72475, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum059 (mem362 Elkies28.K28Z025.datum059 hm2) ⟨72476, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145753

namespace Row145754
local instance : Fact (Nat.Prime 917669) := ⟨Elkies28.K28Z025.datum060.prime⟩
noncomputable def split : SplitData 917669 where
  t0 := Elkies28.K28Z025.datum060.translatedRoot
  t1 := Elkies28.K28Z025.datum061.translatedRoot
  t2 := Elkies28.K28Z025.datum062.translatedRoot
  exponent := Elkies28.K28Z025.datum060.exponent
  root0 := Elkies28.K28Z025.datum060.root
  root1 := Elkies28.K28Z025.datum061.root
  root2 := Elkies28.K28Z025.datum062.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145754)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72477, by decide⟩ ⟨72478, by decide⟩ ⟨72479, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145754) = [(72477, 2), (72478, 2), (72479, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum060 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum061 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum062 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum060 (mem362 Elkies28.K28Z025.datum060 hm0) ⟨72477, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum061 (mem362 Elkies28.K28Z025.datum061 hm1) ⟨72478, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum062 (mem362 Elkies28.K28Z025.datum062 hm2) ⟨72479, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145754

namespace Row145755
local instance : Fact (Nat.Prime 917767) := ⟨Elkies28.K28Z025.datum069.prime⟩
noncomputable def split : SplitData 917767 where
  t0 := Elkies28.K28Z025.datum069.translatedRoot
  t1 := Elkies28.K28Z025.datum070.translatedRoot
  t2 := Elkies28.K28Z025.datum071.translatedRoot
  exponent := Elkies28.K28Z025.datum069.exponent
  root0 := Elkies28.K28Z025.datum069.root
  root1 := Elkies28.K28Z025.datum070.root
  root2 := Elkies28.K28Z025.datum071.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145755)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72486, by decide⟩ ⟨72487, by decide⟩ ⟨72488, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145755) = [(72486, 2), (72487, 2), (72488, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum069 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum070 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum071 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum069 (mem362 Elkies28.K28Z025.datum069 hm0) ⟨72486, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum070 (mem362 Elkies28.K28Z025.datum070 hm1) ⟨72487, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum071 (mem362 Elkies28.K28Z025.datum071 hm2) ⟨72488, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145755

namespace Row145756
local instance : Fact (Nat.Prime 917783) := ⟨Elkies28.K28Z025.datum074.prime⟩
noncomputable def split : SplitData 917783 where
  t0 := Elkies28.K28Z025.datum074.translatedRoot
  t1 := Elkies28.K28Z025.datum075.translatedRoot
  t2 := Elkies28.K28Z025.datum076.translatedRoot
  exponent := Elkies28.K28Z025.datum074.exponent
  root0 := Elkies28.K28Z025.datum074.root
  root1 := Elkies28.K28Z025.datum075.root
  root2 := Elkies28.K28Z025.datum076.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145756)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72491, by decide⟩ ⟨72492, by decide⟩ ⟨72493, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145756) = [(72491, 2), (72492, 2), (72493, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum074 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum075 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum076 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum074 (mem362 Elkies28.K28Z025.datum074 hm0) ⟨72491, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum075 (mem362 Elkies28.K28Z025.datum075 hm1) ⟨72492, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum076 (mem362 Elkies28.K28Z025.datum076 hm2) ⟨72493, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145756

namespace Row145757
local instance : Fact (Nat.Prime 917809) := ⟨Elkies28.K28Z025.datum078.prime⟩
noncomputable def split : SplitData 917809 where
  t0 := Elkies28.K28Z025.datum078.translatedRoot
  t1 := Elkies28.K28Z025.datum079.translatedRoot
  t2 := Elkies28.K28Z025.datum080.translatedRoot
  exponent := Elkies28.K28Z025.datum078.exponent
  root0 := Elkies28.K28Z025.datum078.root
  root1 := Elkies28.K28Z025.datum079.root
  root2 := Elkies28.K28Z025.datum080.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145757)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72495, by decide⟩ ⟨72496, by decide⟩ ⟨72497, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145757) = [(72495, 2), (72496, 2), (72497, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum078 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum079 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum080 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum078 (mem362 Elkies28.K28Z025.datum078 hm0) ⟨72495, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum079 (mem362 Elkies28.K28Z025.datum079 hm1) ⟨72496, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum080 (mem362 Elkies28.K28Z025.datum080 hm2) ⟨72497, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145757

namespace Row145758
local instance : Fact (Nat.Prime 918161) := ⟨Elkies28.K28Z025.datum098.prime⟩
noncomputable def split : SplitData 918161 where
  t0 := Elkies28.K28Z025.datum098.translatedRoot
  t1 := Elkies28.K28Z025.datum099.translatedRoot
  t2 := Elkies28.K28Z025.datum100.translatedRoot
  exponent := Elkies28.K28Z025.datum098.exponent
  root0 := Elkies28.K28Z025.datum098.root
  root1 := Elkies28.K28Z025.datum099.root
  root2 := Elkies28.K28Z025.datum100.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145758)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72515, by decide⟩ ⟨72516, by decide⟩ ⟨72517, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145758) = [(72515, 2), (72516, 2), (72517, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum098 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum099 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum100 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum098 (mem362 Elkies28.K28Z025.datum098 hm0) ⟨72515, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum099 (mem362 Elkies28.K28Z025.datum099 hm1) ⟨72516, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum100 (mem362 Elkies28.K28Z025.datum100 hm2) ⟨72517, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145758

namespace Row145759
local instance : Fact (Nat.Prime 918257) := ⟨Elkies28.K28Z025.datum104.prime⟩
noncomputable def split : SplitData 918257 where
  t0 := Elkies28.K28Z025.datum104.translatedRoot
  t1 := Elkies28.K28Z025.datum105.translatedRoot
  t2 := Elkies28.K28Z025.datum106.translatedRoot
  exponent := Elkies28.K28Z025.datum104.exponent
  root0 := Elkies28.K28Z025.datum104.root
  root1 := Elkies28.K28Z025.datum105.root
  root2 := Elkies28.K28Z025.datum106.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145759)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72521, by decide⟩ ⟨72522, by decide⟩ ⟨72523, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145759) = [(72521, 2), (72522, 2), (72523, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum104 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum105 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum106 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum104 (mem362 Elkies28.K28Z025.datum104 hm0) ⟨72521, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum105 (mem362 Elkies28.K28Z025.datum105 hm1) ⟨72522, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum106 (mem362 Elkies28.K28Z025.datum106 hm2) ⟨72523, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145759

namespace Row145760
local instance : Fact (Nat.Prime 918263) := ⟨Elkies28.K28Z025.datum107.prime⟩
noncomputable def split : SplitData 918263 where
  t0 := Elkies28.K28Z025.datum107.translatedRoot
  t1 := Elkies28.K28Z025.datum108.translatedRoot
  t2 := Elkies28.K28Z025.datum109.translatedRoot
  exponent := Elkies28.K28Z025.datum107.exponent
  root0 := Elkies28.K28Z025.datum107.root
  root1 := Elkies28.K28Z025.datum108.root
  root2 := Elkies28.K28Z025.datum109.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145760)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72524, by decide⟩ ⟨72525, by decide⟩ ⟨72526, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145760) = [(72524, 2), (72525, 2), (72526, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum107 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum108 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum109 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum107 (mem362 Elkies28.K28Z025.datum107 hm0) ⟨72524, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum108 (mem362 Elkies28.K28Z025.datum108 hm1) ⟨72525, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum109 (mem362 Elkies28.K28Z025.datum109 hm2) ⟨72526, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145760

namespace Row145761
local instance : Fact (Nat.Prime 918319) := ⟨Elkies28.K28Z025.datum111.prime⟩
noncomputable def split : SplitData 918319 where
  t0 := Elkies28.K28Z025.datum111.translatedRoot
  t1 := Elkies28.K28Z025.datum112.translatedRoot
  t2 := Elkies28.K28Z025.datum113.translatedRoot
  exponent := Elkies28.K28Z025.datum111.exponent
  root0 := Elkies28.K28Z025.datum111.root
  root1 := Elkies28.K28Z025.datum112.root
  root2 := Elkies28.K28Z025.datum113.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145761)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72528, by decide⟩ ⟨72529, by decide⟩ ⟨72530, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145761) = [(72528, 2), (72529, 2), (72530, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum111 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum112 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum113 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum111 (mem362 Elkies28.K28Z025.datum111 hm0) ⟨72528, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum112 (mem362 Elkies28.K28Z025.datum112 hm1) ⟨72529, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum113 (mem362 Elkies28.K28Z025.datum113 hm2) ⟨72530, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145761

namespace Row145762
local instance : Fact (Nat.Prime 918361) := ⟨Elkies28.K28Z025.datum116.prime⟩
noncomputable def split : SplitData 918361 where
  t0 := Elkies28.K28Z025.datum116.translatedRoot
  t1 := Elkies28.K28Z025.datum117.translatedRoot
  t2 := Elkies28.K28Z025.datum118.translatedRoot
  exponent := Elkies28.K28Z025.datum116.exponent
  root0 := Elkies28.K28Z025.datum116.root
  root1 := Elkies28.K28Z025.datum117.root
  root2 := Elkies28.K28Z025.datum118.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145762)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72533, by decide⟩ ⟨72534, by decide⟩ ⟨72535, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145762) = [(72533, 2), (72534, 2), (72535, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum116 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum117 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum118 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum116 (mem362 Elkies28.K28Z025.datum116 hm0) ⟨72533, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum117 (mem362 Elkies28.K28Z025.datum117 hm1) ⟨72534, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum118 (mem362 Elkies28.K28Z025.datum118 hm2) ⟨72535, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145762

namespace Row145763
local instance : Fact (Nat.Prime 918371) := ⟨Elkies28.K28Z025.datum119.prime⟩
noncomputable def split : SplitData 918371 where
  t0 := Elkies28.K28Z025.datum119.translatedRoot
  t1 := Elkies28.K28Z025.datum120.translatedRoot
  t2 := Elkies28.K28Z025.datum121.translatedRoot
  exponent := Elkies28.K28Z025.datum119.exponent
  root0 := Elkies28.K28Z025.datum119.root
  root1 := Elkies28.K28Z025.datum120.root
  root2 := Elkies28.K28Z025.datum121.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145763)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72536, by decide⟩ ⟨72537, by decide⟩ ⟨72538, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145763) = [(72536, 2), (72537, 2), (72538, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum119 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum120 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum121 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum119 (mem362 Elkies28.K28Z025.datum119 hm0) ⟨72536, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum120 (mem362 Elkies28.K28Z025.datum120 hm1) ⟨72537, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum121 (mem362 Elkies28.K28Z025.datum121 hm2) ⟨72538, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145763

namespace Row145764
local instance : Fact (Nat.Prime 918389) := ⟨Elkies28.K28Z025.datum122.prime⟩
noncomputable def split : SplitData 918389 where
  t0 := Elkies28.K28Z025.datum122.translatedRoot
  t1 := Elkies28.K28Z025.datum123.translatedRoot
  t2 := Elkies28.K28Z025.datum124.translatedRoot
  exponent := Elkies28.K28Z025.datum122.exponent
  root0 := Elkies28.K28Z025.datum122.root
  root1 := Elkies28.K28Z025.datum123.root
  root2 := Elkies28.K28Z025.datum124.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145764)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72539, by decide⟩ ⟨72540, by decide⟩ ⟨72541, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145764) = [(72539, 2), (72540, 2), (72541, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum122 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum123 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum124 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum122 (mem362 Elkies28.K28Z025.datum122 hm0) ⟨72539, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum123 (mem362 Elkies28.K28Z025.datum123 hm1) ⟨72540, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum124 (mem362 Elkies28.K28Z025.datum124 hm2) ⟨72541, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145764

namespace Row145765
local instance : Fact (Nat.Prime 918433) := ⟨Elkies28.K28Z025.datum125.prime⟩
noncomputable def split : SplitData 918433 where
  t0 := Elkies28.K28Z025.datum125.translatedRoot
  t1 := Elkies28.K28Z025.datum126.translatedRoot
  t2 := Elkies28.K28Z025.datum127.translatedRoot
  exponent := Elkies28.K28Z025.datum125.exponent
  root0 := Elkies28.K28Z025.datum125.root
  root1 := Elkies28.K28Z025.datum126.root
  root2 := Elkies28.K28Z025.datum127.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145765)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72542, by decide⟩ ⟨72543, by decide⟩ ⟨72544, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145765) = [(72542, 2), (72543, 2), (72544, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum125 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum126 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum127 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum125 (mem362 Elkies28.K28Z025.datum125 hm0) ⟨72542, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum126 (mem362 Elkies28.K28Z025.datum126 hm1) ⟨72543, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum127 (mem362 Elkies28.K28Z025.datum127 hm2) ⟨72544, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145765

namespace Row145766
local instance : Fact (Nat.Prime 918469) := ⟨Elkies28.K28Z025.datum129.prime⟩
noncomputable def split : SplitData 918469 where
  t0 := Elkies28.K28Z025.datum129.translatedRoot
  t1 := Elkies28.K28Z025.datum130.translatedRoot
  t2 := Elkies28.K28Z025.datum131.translatedRoot
  exponent := Elkies28.K28Z025.datum129.exponent
  root0 := Elkies28.K28Z025.datum129.root
  root1 := Elkies28.K28Z025.datum130.root
  root2 := Elkies28.K28Z025.datum131.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145766)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72546, by decide⟩ ⟨72547, by decide⟩ ⟨72548, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145766) = [(72546, 2), (72547, 2), (72548, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum129 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum130 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum131 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum129 (mem362 Elkies28.K28Z025.datum129 hm0) ⟨72546, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum130 (mem362 Elkies28.K28Z025.datum130 hm1) ⟨72547, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum131 (mem362 Elkies28.K28Z025.datum131 hm2) ⟨72548, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145766

namespace Row145767
local instance : Fact (Nat.Prime 918539) := ⟨Elkies28.K28Z025.datum133.prime⟩
noncomputable def split : SplitData 918539 where
  t0 := Elkies28.K28Z025.datum133.translatedRoot
  t1 := Elkies28.K28Z025.datum134.translatedRoot
  t2 := Elkies28.K28Z025.datum135.translatedRoot
  exponent := Elkies28.K28Z025.datum133.exponent
  root0 := Elkies28.K28Z025.datum133.root
  root1 := Elkies28.K28Z025.datum134.root
  root2 := Elkies28.K28Z025.datum135.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145767)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72550, by decide⟩ ⟨72551, by decide⟩ ⟨72552, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145767) = [(72550, 2), (72551, 2), (72552, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum133 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum134 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum135 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum133 (mem362 Elkies28.K28Z025.datum133 hm0) ⟨72550, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum134 (mem362 Elkies28.K28Z025.datum134 hm1) ⟨72551, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum135 (mem362 Elkies28.K28Z025.datum135 hm2) ⟨72552, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145767

namespace Row145768
local instance : Fact (Nat.Prime 918581) := ⟨Elkies28.K28Z025.datum136.prime⟩
noncomputable def split : SplitData 918581 where
  t0 := Elkies28.K28Z025.datum136.translatedRoot
  t1 := Elkies28.K28Z025.datum137.translatedRoot
  t2 := Elkies28.K28Z025.datum138.translatedRoot
  exponent := Elkies28.K28Z025.datum136.exponent
  root0 := Elkies28.K28Z025.datum136.root
  root1 := Elkies28.K28Z025.datum137.root
  root2 := Elkies28.K28Z025.datum138.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145768)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72553, by decide⟩ ⟨72554, by decide⟩ ⟨72555, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145768) = [(72553, 2), (72554, 2), (72555, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum136 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum137 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum138 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum136 (mem362 Elkies28.K28Z025.datum136 hm0) ⟨72553, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum137 (mem362 Elkies28.K28Z025.datum137 hm1) ⟨72554, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum138 (mem362 Elkies28.K28Z025.datum138 hm2) ⟨72555, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145768

namespace Row145769
local instance : Fact (Nat.Prime 918647) := ⟨Elkies28.K28Z025.datum141.prime⟩
noncomputable def split : SplitData 918647 where
  t0 := Elkies28.K28Z025.datum141.translatedRoot
  t1 := Elkies28.K28Z025.datum142.translatedRoot
  t2 := Elkies28.K28Z025.datum143.translatedRoot
  exponent := Elkies28.K28Z025.datum141.exponent
  root0 := Elkies28.K28Z025.datum141.root
  root1 := Elkies28.K28Z025.datum142.root
  root2 := Elkies28.K28Z025.datum143.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145769)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72558, by decide⟩ ⟨72559, by decide⟩ ⟨72560, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145769) = [(72558, 2), (72559, 2), (72560, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum141 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum142 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum143 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum141 (mem362 Elkies28.K28Z025.datum141 hm0) ⟨72558, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum142 (mem362 Elkies28.K28Z025.datum142 hm1) ⟨72559, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum143 (mem362 Elkies28.K28Z025.datum143 hm2) ⟨72560, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145769

namespace Row145770
local instance : Fact (Nat.Prime 918763) := ⟨Elkies28.K28Z025.datum148.prime⟩
noncomputable def split : SplitData 918763 where
  t0 := Elkies28.K28Z025.datum148.translatedRoot
  t1 := Elkies28.K28Z025.datum149.translatedRoot
  t2 := Elkies28.K28Z025.datum150.translatedRoot
  exponent := Elkies28.K28Z025.datum148.exponent
  root0 := Elkies28.K28Z025.datum148.root
  root1 := Elkies28.K28Z025.datum149.root
  root2 := Elkies28.K28Z025.datum150.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145770)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72565, by decide⟩ ⟨72566, by decide⟩ ⟨72567, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145770) = [(72565, 2), (72566, 2), (72567, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum148 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum149 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum150 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum148 (mem362 Elkies28.K28Z025.datum148 hm0) ⟨72565, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum149 (mem362 Elkies28.K28Z025.datum149 hm1) ⟨72566, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum150 (mem362 Elkies28.K28Z025.datum150 hm2) ⟨72567, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145770

namespace Row145771
local instance : Fact (Nat.Prime 918899) := ⟨Elkies28.K28Z025.datum158.prime⟩
noncomputable def split : SplitData 918899 where
  t0 := Elkies28.K28Z025.datum158.translatedRoot
  t1 := Elkies28.K28Z025.datum159.translatedRoot
  t2 := Elkies28.K28Z025.datum160.translatedRoot
  exponent := Elkies28.K28Z025.datum158.exponent
  root0 := Elkies28.K28Z025.datum158.root
  root1 := Elkies28.K28Z025.datum159.root
  root2 := Elkies28.K28Z025.datum160.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145771)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72575, by decide⟩ ⟨72576, by decide⟩ ⟨72577, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145771) = [(72575, 2), (72576, 2), (72577, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum158 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum159 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum160 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum158 (mem362 Elkies28.K28Z025.datum158 hm0) ⟨72575, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum159 (mem362 Elkies28.K28Z025.datum159 hm1) ⟨72576, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum160 (mem362 Elkies28.K28Z025.datum160 hm2) ⟨72577, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145771

namespace Row145772
local instance : Fact (Nat.Prime 918943) := ⟨Elkies28.K28Z025.datum162.prime⟩
noncomputable def split : SplitData 918943 where
  t0 := Elkies28.K28Z025.datum162.translatedRoot
  t1 := Elkies28.K28Z025.datum163.translatedRoot
  t2 := Elkies28.K28Z025.datum164.translatedRoot
  exponent := Elkies28.K28Z025.datum162.exponent
  root0 := Elkies28.K28Z025.datum162.root
  root1 := Elkies28.K28Z025.datum163.root
  root2 := Elkies28.K28Z025.datum164.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145772)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72579, by decide⟩ ⟨72580, by decide⟩ ⟨72581, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145772) = [(72579, 2), (72580, 2), (72581, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum162 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum163 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum164 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum162 (mem362 Elkies28.K28Z025.datum162 hm0) ⟨72579, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum163 (mem362 Elkies28.K28Z025.datum163 hm1) ⟨72580, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum164 (mem362 Elkies28.K28Z025.datum164 hm2) ⟨72581, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145772

namespace Row145773
local instance : Fact (Nat.Prime 918959) := ⟨Elkies28.K28Z025.datum167.prime⟩
noncomputable def split : SplitData 918959 where
  t0 := Elkies28.K28Z025.datum167.translatedRoot
  t1 := Elkies28.K28Z025.datum168.translatedRoot
  t2 := Elkies28.K28Z025.datum169.translatedRoot
  exponent := Elkies28.K28Z025.datum167.exponent
  root0 := Elkies28.K28Z025.datum167.root
  root1 := Elkies28.K28Z025.datum168.root
  root2 := Elkies28.K28Z025.datum169.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145773)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72584, by decide⟩ ⟨72585, by decide⟩ ⟨72586, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145773) = [(72584, 2), (72585, 2), (72586, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum167 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum168 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum169 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum167 (mem362 Elkies28.K28Z025.datum167 hm0) ⟨72584, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum168 (mem362 Elkies28.K28Z025.datum168 hm1) ⟨72585, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum169 (mem362 Elkies28.K28Z025.datum169 hm2) ⟨72586, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145773

namespace Row145774
local instance : Fact (Nat.Prime 919021) := ⟨Elkies28.K28Z025.datum172.prime⟩
noncomputable def split : SplitData 919021 where
  t0 := Elkies28.K28Z025.datum172.translatedRoot
  t1 := Elkies28.K28Z025.datum173.translatedRoot
  t2 := Elkies28.K28Z025.datum174.translatedRoot
  exponent := Elkies28.K28Z025.datum172.exponent
  root0 := Elkies28.K28Z025.datum172.root
  root1 := Elkies28.K28Z025.datum173.root
  root2 := Elkies28.K28Z025.datum174.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145774)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72589, by decide⟩ ⟨72590, by decide⟩ ⟨72591, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145774) = [(72589, 2), (72590, 2), (72591, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum172 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum173 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum174 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum172 (mem362 Elkies28.K28Z025.datum172 hm0) ⟨72589, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum173 (mem362 Elkies28.K28Z025.datum173 hm1) ⟨72590, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum174 (mem362 Elkies28.K28Z025.datum174 hm2) ⟨72591, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145774

namespace Row145775
local instance : Fact (Nat.Prime 919033) := ⟨Elkies28.K28Z025.datum176.prime⟩
noncomputable def split : SplitData 919033 where
  t0 := Elkies28.K28Z025.datum176.translatedRoot
  t1 := Elkies28.K28Z025.datum177.translatedRoot
  t2 := Elkies28.K28Z025.datum178.translatedRoot
  exponent := Elkies28.K28Z025.datum176.exponent
  root0 := Elkies28.K28Z025.datum176.root
  root1 := Elkies28.K28Z025.datum177.root
  root2 := Elkies28.K28Z025.datum178.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145775)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72593, by decide⟩ ⟨72594, by decide⟩ ⟨72595, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145775) = [(72593, 2), (72594, 2), (72595, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum176 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum177 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum178 ∈ Elkies28.K28C362.rawData := by simp [Elkies28.K28C362.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum176 (mem362 Elkies28.K28Z025.datum176 hm0) ⟨72593, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum177 (mem362 Elkies28.K28Z025.datum177 hm1) ⟨72594, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum178 (mem362 Elkies28.K28Z025.datum178 hm2) ⟨72595, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145775

namespace Row145776
local instance : Fact (Nat.Prime 919153) := ⟨Elkies28.K28Z025.datum184.prime⟩
noncomputable def split : SplitData 919153 where
  t0 := Elkies28.K28Z025.datum184.translatedRoot
  t1 := Elkies28.K28Z025.datum185.translatedRoot
  t2 := Elkies28.K28Z025.datum186.translatedRoot
  exponent := Elkies28.K28Z025.datum184.exponent
  root0 := Elkies28.K28Z025.datum184.root
  root1 := Elkies28.K28Z025.datum185.root
  root2 := Elkies28.K28Z025.datum186.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145776)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72601, by decide⟩ ⟨72602, by decide⟩ ⟨72603, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145776) = [(72601, 2), (72602, 2), (72603, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum184 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum185 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum186 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum184 (mem363 Elkies28.K28Z025.datum184 hm0) ⟨72601, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum185 (mem363 Elkies28.K28Z025.datum185 hm1) ⟨72602, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum186 (mem363 Elkies28.K28Z025.datum186 hm2) ⟨72603, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145776

namespace Row145777
local instance : Fact (Nat.Prime 919169) := ⟨Elkies28.K28Z025.datum187.prime⟩
noncomputable def split : SplitData 919169 where
  t0 := Elkies28.K28Z025.datum187.translatedRoot
  t1 := Elkies28.K28Z025.datum188.translatedRoot
  t2 := Elkies28.K28Z025.datum189.translatedRoot
  exponent := Elkies28.K28Z025.datum187.exponent
  root0 := Elkies28.K28Z025.datum187.root
  root1 := Elkies28.K28Z025.datum188.root
  root2 := Elkies28.K28Z025.datum189.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145777)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72604, by decide⟩ ⟨72605, by decide⟩ ⟨72606, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145777) = [(72604, 2), (72605, 2), (72606, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum187 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum188 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum189 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum187 (mem363 Elkies28.K28Z025.datum187 hm0) ⟨72604, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum188 (mem363 Elkies28.K28Z025.datum188 hm1) ⟨72605, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum189 (mem363 Elkies28.K28Z025.datum189 hm2) ⟨72606, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145777

namespace Row145778
local instance : Fact (Nat.Prime 919229) := ⟨Elkies28.K28Z025.datum192.prime⟩
noncomputable def split : SplitData 919229 where
  t0 := Elkies28.K28Z025.datum192.translatedRoot
  t1 := Elkies28.K28Z025.datum193.translatedRoot
  t2 := Elkies28.K28Z025.datum194.translatedRoot
  exponent := Elkies28.K28Z025.datum192.exponent
  root0 := Elkies28.K28Z025.datum192.root
  root1 := Elkies28.K28Z025.datum193.root
  root2 := Elkies28.K28Z025.datum194.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145778)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72609, by decide⟩ ⟨72610, by decide⟩ ⟨72611, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145778) = [(72609, 2), (72610, 2), (72611, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum192 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum193 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum194 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum192 (mem363 Elkies28.K28Z025.datum192 hm0) ⟨72609, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum193 (mem363 Elkies28.K28Z025.datum193 hm1) ⟨72610, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum194 (mem363 Elkies28.K28Z025.datum194 hm2) ⟨72611, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145778

namespace Row145779
local instance : Fact (Nat.Prime 919267) := ⟨Elkies28.K28Z025.datum196.prime⟩
noncomputable def split : SplitData 919267 where
  t0 := Elkies28.K28Z025.datum196.translatedRoot
  t1 := Elkies28.K28Z025.datum197.translatedRoot
  t2 := Elkies28.K28Z025.datum198.translatedRoot
  exponent := Elkies28.K28Z025.datum196.exponent
  root0 := Elkies28.K28Z025.datum196.root
  root1 := Elkies28.K28Z025.datum197.root
  root2 := Elkies28.K28Z025.datum198.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145779)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72613, by decide⟩ ⟨72614, by decide⟩ ⟨72615, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145779) = [(72613, 2), (72614, 2), (72615, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum196 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum197 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum198 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum196 (mem363 Elkies28.K28Z025.datum196 hm0) ⟨72613, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum197 (mem363 Elkies28.K28Z025.datum197 hm1) ⟨72614, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum198 (mem363 Elkies28.K28Z025.datum198 hm2) ⟨72615, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145779

namespace Row145780
local instance : Fact (Nat.Prime 919393) := ⟨Elkies28.K28Z025.datum203.prime⟩
noncomputable def split : SplitData 919393 where
  t0 := Elkies28.K28Z025.datum203.translatedRoot
  t1 := Elkies28.K28Z025.datum204.translatedRoot
  t2 := Elkies28.K28Z025.datum205.translatedRoot
  exponent := Elkies28.K28Z025.datum203.exponent
  root0 := Elkies28.K28Z025.datum203.root
  root1 := Elkies28.K28Z025.datum204.root
  root2 := Elkies28.K28Z025.datum205.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145780)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72620, by decide⟩ ⟨72621, by decide⟩ ⟨72622, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145780) = [(72620, 2), (72621, 2), (72622, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum203 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum204 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum205 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum203 (mem363 Elkies28.K28Z025.datum203 hm0) ⟨72620, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum204 (mem363 Elkies28.K28Z025.datum204 hm1) ⟨72621, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum205 (mem363 Elkies28.K28Z025.datum205 hm2) ⟨72622, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145780

namespace Row145781
local instance : Fact (Nat.Prime 919417) := ⟨Elkies28.K28Z025.datum206.prime⟩
noncomputable def split : SplitData 919417 where
  t0 := Elkies28.K28Z025.datum206.translatedRoot
  t1 := Elkies28.K28Z025.datum207.translatedRoot
  t2 := Elkies28.K28Z025.datum208.translatedRoot
  exponent := Elkies28.K28Z025.datum206.exponent
  root0 := Elkies28.K28Z025.datum206.root
  root1 := Elkies28.K28Z025.datum207.root
  root2 := Elkies28.K28Z025.datum208.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145781)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72623, by decide⟩ ⟨72624, by decide⟩ ⟨72625, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145781) = [(72623, 2), (72624, 2), (72625, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum206 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum207 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum208 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum206 (mem363 Elkies28.K28Z025.datum206 hm0) ⟨72623, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum207 (mem363 Elkies28.K28Z025.datum207 hm1) ⟨72624, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum208 (mem363 Elkies28.K28Z025.datum208 hm2) ⟨72625, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145781

namespace Row145782
local instance : Fact (Nat.Prime 919769) := ⟨Elkies28.K28Z025.datum220.prime⟩
noncomputable def split : SplitData 919769 where
  t0 := Elkies28.K28Z025.datum220.translatedRoot
  t1 := Elkies28.K28Z025.datum221.translatedRoot
  t2 := Elkies28.K28Z025.datum222.translatedRoot
  exponent := Elkies28.K28Z025.datum220.exponent
  root0 := Elkies28.K28Z025.datum220.root
  root1 := Elkies28.K28Z025.datum221.root
  root2 := Elkies28.K28Z025.datum222.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145782)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72637, by decide⟩ ⟨72638, by decide⟩ ⟨72639, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145782) = [(72637, 2), (72638, 2), (72639, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum220 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum221 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum222 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum220 (mem363 Elkies28.K28Z025.datum220 hm0) ⟨72637, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum221 (mem363 Elkies28.K28Z025.datum221 hm1) ⟨72638, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum222 (mem363 Elkies28.K28Z025.datum222 hm2) ⟨72639, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145782

namespace Row145783
local instance : Fact (Nat.Prime 919811) := ⟨Elkies28.K28Z025.datum225.prime⟩
noncomputable def split : SplitData 919811 where
  t0 := Elkies28.K28Z025.datum225.translatedRoot
  t1 := Elkies28.K28Z025.datum226.translatedRoot
  t2 := Elkies28.K28Z025.datum227.translatedRoot
  exponent := Elkies28.K28Z025.datum225.exponent
  root0 := Elkies28.K28Z025.datum225.root
  root1 := Elkies28.K28Z025.datum226.root
  root2 := Elkies28.K28Z025.datum227.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145783)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72642, by decide⟩ ⟨72643, by decide⟩ ⟨72644, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145783) = [(72642, 2), (72643, 2), (72644, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum225 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum226 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum227 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum225 (mem363 Elkies28.K28Z025.datum225 hm0) ⟨72642, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum226 (mem363 Elkies28.K28Z025.datum226 hm1) ⟨72643, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum227 (mem363 Elkies28.K28Z025.datum227 hm2) ⟨72644, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145783

namespace Row145784
local instance : Fact (Nat.Prime 919939) := ⟨Elkies28.K28Z025.datum237.prime⟩
noncomputable def split : SplitData 919939 where
  t0 := Elkies28.K28Z025.datum237.translatedRoot
  t1 := Elkies28.K28Z025.datum238.translatedRoot
  t2 := Elkies28.K28Z025.datum239.translatedRoot
  exponent := Elkies28.K28Z025.datum237.exponent
  root0 := Elkies28.K28Z025.datum237.root
  root1 := Elkies28.K28Z025.datum238.root
  root2 := Elkies28.K28Z025.datum239.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145784)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72654, by decide⟩ ⟨72655, by decide⟩ ⟨72656, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145784) = [(72654, 2), (72655, 2), (72656, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum237 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum238 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum239 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum237 (mem363 Elkies28.K28Z025.datum237 hm0) ⟨72654, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum238 (mem363 Elkies28.K28Z025.datum238 hm1) ⟨72655, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum239 (mem363 Elkies28.K28Z025.datum239 hm2) ⟨72656, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145784

namespace Row145785
local instance : Fact (Nat.Prime 919949) := ⟨Elkies28.K28Z025.datum240.prime⟩
noncomputable def split : SplitData 919949 where
  t0 := Elkies28.K28Z025.datum240.translatedRoot
  t1 := Elkies28.K28Z025.datum241.translatedRoot
  t2 := Elkies28.K28Z025.datum242.translatedRoot
  exponent := Elkies28.K28Z025.datum240.exponent
  root0 := Elkies28.K28Z025.datum240.root
  root1 := Elkies28.K28Z025.datum241.root
  root2 := Elkies28.K28Z025.datum242.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145785)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72657, by decide⟩ ⟨72658, by decide⟩ ⟨72659, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145785) = [(72657, 2), (72658, 2), (72659, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum240 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum241 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum242 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum240 (mem363 Elkies28.K28Z025.datum240 hm0) ⟨72657, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum241 (mem363 Elkies28.K28Z025.datum241 hm1) ⟨72658, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum242 (mem363 Elkies28.K28Z025.datum242 hm2) ⟨72659, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145785

namespace Row145786
local instance : Fact (Nat.Prime 919951) := ⟨Elkies28.K28Z025.datum243.prime⟩
noncomputable def split : SplitData 919951 where
  t0 := Elkies28.K28Z025.datum243.translatedRoot
  t1 := Elkies28.K28Z025.datum244.translatedRoot
  t2 := Elkies28.K28Z025.datum245.translatedRoot
  exponent := Elkies28.K28Z025.datum243.exponent
  root0 := Elkies28.K28Z025.datum243.root
  root1 := Elkies28.K28Z025.datum244.root
  root2 := Elkies28.K28Z025.datum245.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145786)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72660, by decide⟩ ⟨72661, by decide⟩ ⟨72662, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145786) = [(72660, 2), (72661, 2), (72662, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum243 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum244 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum245 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum243 (mem363 Elkies28.K28Z025.datum243 hm0) ⟨72660, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum244 (mem363 Elkies28.K28Z025.datum244 hm1) ⟨72661, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum245 (mem363 Elkies28.K28Z025.datum245 hm2) ⟨72662, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145786

namespace Row145787
local instance : Fact (Nat.Prime 920167) := ⟨Elkies28.K28Z025.datum251.prime⟩
noncomputable def split : SplitData 920167 where
  t0 := Elkies28.K28Z025.datum251.translatedRoot
  t1 := Elkies28.K28Z025.datum252.translatedRoot
  t2 := Elkies28.K28Z025.datum253.translatedRoot
  exponent := Elkies28.K28Z025.datum251.exponent
  root0 := Elkies28.K28Z025.datum251.root
  root1 := Elkies28.K28Z025.datum252.root
  root2 := Elkies28.K28Z025.datum253.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145787)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72668, by decide⟩ ⟨72669, by decide⟩ ⟨72670, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145787) = [(72668, 2), (72669, 2), (72670, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum251 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum252 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum253 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum251 (mem363 Elkies28.K28Z025.datum251 hm0) ⟨72668, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum252 (mem363 Elkies28.K28Z025.datum252 hm1) ⟨72669, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum253 (mem363 Elkies28.K28Z025.datum253 hm2) ⟨72670, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145787

namespace Row145788
local instance : Fact (Nat.Prime 920219) := ⟨Elkies28.K28Z025.datum257.prime⟩
noncomputable def split : SplitData 920219 where
  t0 := Elkies28.K28Z025.datum257.translatedRoot
  t1 := Elkies28.K28Z025.datum258.translatedRoot
  t2 := Elkies28.K28Z025.datum259.translatedRoot
  exponent := Elkies28.K28Z025.datum257.exponent
  root0 := Elkies28.K28Z025.datum257.root
  root1 := Elkies28.K28Z025.datum258.root
  root2 := Elkies28.K28Z025.datum259.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145788)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72674, by decide⟩ ⟨72675, by decide⟩ ⟨72676, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145788) = [(72674, 2), (72675, 2), (72676, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum257 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum258 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum259 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum257 (mem363 Elkies28.K28Z025.datum257 hm0) ⟨72674, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum258 (mem363 Elkies28.K28Z025.datum258 hm1) ⟨72675, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum259 (mem363 Elkies28.K28Z025.datum259 hm2) ⟨72676, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145788

namespace Row145789
local instance : Fact (Nat.Prime 920273) := ⟨Elkies28.K28Z025.datum261.prime⟩
noncomputable def split : SplitData 920273 where
  t0 := Elkies28.K28Z025.datum261.translatedRoot
  t1 := Elkies28.K28Z025.datum262.translatedRoot
  t2 := Elkies28.K28Z025.datum263.translatedRoot
  exponent := Elkies28.K28Z025.datum261.exponent
  root0 := Elkies28.K28Z025.datum261.root
  root1 := Elkies28.K28Z025.datum262.root
  root2 := Elkies28.K28Z025.datum263.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145789)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72678, by decide⟩ ⟨72679, by decide⟩ ⟨72680, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145789) = [(72678, 2), (72679, 2), (72680, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum261 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum262 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum263 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum261 (mem363 Elkies28.K28Z025.datum261 hm0) ⟨72678, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum262 (mem363 Elkies28.K28Z025.datum262 hm1) ⟨72679, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum263 (mem363 Elkies28.K28Z025.datum263 hm2) ⟨72680, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145789

namespace Row145790
local instance : Fact (Nat.Prime 920323) := ⟨Elkies28.K28Z025.datum266.prime⟩
noncomputable def split : SplitData 920323 where
  t0 := Elkies28.K28Z025.datum266.translatedRoot
  t1 := Elkies28.K28Z025.datum267.translatedRoot
  t2 := Elkies28.K28Z025.datum268.translatedRoot
  exponent := Elkies28.K28Z025.datum266.exponent
  root0 := Elkies28.K28Z025.datum266.root
  root1 := Elkies28.K28Z025.datum267.root
  root2 := Elkies28.K28Z025.datum268.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145790)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72683, by decide⟩ ⟨72684, by decide⟩ ⟨72685, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145790) = [(72683, 2), (72684, 2), (72685, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum266 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum267 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum268 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum266 (mem363 Elkies28.K28Z025.datum266 hm0) ⟨72683, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum267 (mem363 Elkies28.K28Z025.datum267 hm1) ⟨72684, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum268 (mem363 Elkies28.K28Z025.datum268 hm2) ⟨72685, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145790

namespace Row145791
local instance : Fact (Nat.Prime 920377) := ⟨Elkies28.K28Z025.datum270.prime⟩
noncomputable def split : SplitData 920377 where
  t0 := Elkies28.K28Z025.datum270.translatedRoot
  t1 := Elkies28.K28Z025.datum271.translatedRoot
  t2 := Elkies28.K28Z025.datum272.translatedRoot
  exponent := Elkies28.K28Z025.datum270.exponent
  root0 := Elkies28.K28Z025.datum270.root
  root1 := Elkies28.K28Z025.datum271.root
  root2 := Elkies28.K28Z025.datum272.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145791)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72687, by decide⟩ ⟨72688, by decide⟩ ⟨72689, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145791) = [(72687, 2), (72688, 2), (72689, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum270 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum271 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum272 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum270 (mem363 Elkies28.K28Z025.datum270 hm0) ⟨72687, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum271 (mem363 Elkies28.K28Z025.datum271 hm1) ⟨72688, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum272 (mem363 Elkies28.K28Z025.datum272 hm2) ⟨72689, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145791

namespace Row145792
local instance : Fact (Nat.Prime 920467) := ⟨Elkies28.K28Z025.datum277.prime⟩
noncomputable def split : SplitData 920467 where
  t0 := Elkies28.K28Z025.datum277.translatedRoot
  t1 := Elkies28.K28Z025.datum278.translatedRoot
  t2 := Elkies28.K28Z025.datum279.translatedRoot
  exponent := Elkies28.K28Z025.datum277.exponent
  root0 := Elkies28.K28Z025.datum277.root
  root1 := Elkies28.K28Z025.datum278.root
  root2 := Elkies28.K28Z025.datum279.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145792)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72694, by decide⟩ ⟨72695, by decide⟩ ⟨72696, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145792) = [(72694, 2), (72695, 2), (72696, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum277 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum278 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum279 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum277 (mem363 Elkies28.K28Z025.datum277 hm0) ⟨72694, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum278 (mem363 Elkies28.K28Z025.datum278 hm1) ⟨72695, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum279 (mem363 Elkies28.K28Z025.datum279 hm2) ⟨72696, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145792

namespace Row145793
local instance : Fact (Nat.Prime 920519) := ⟨Elkies28.K28Z025.datum281.prime⟩
noncomputable def split : SplitData 920519 where
  t0 := Elkies28.K28Z025.datum281.translatedRoot
  t1 := Elkies28.K28Z025.datum282.translatedRoot
  t2 := Elkies28.K28Z025.datum283.translatedRoot
  exponent := Elkies28.K28Z025.datum281.exponent
  root0 := Elkies28.K28Z025.datum281.root
  root1 := Elkies28.K28Z025.datum282.root
  root2 := Elkies28.K28Z025.datum283.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145793)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72698, by decide⟩ ⟨72699, by decide⟩ ⟨72700, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145793) = [(72698, 2), (72699, 2), (72700, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum281 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum282 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum283 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum281 (mem363 Elkies28.K28Z025.datum281 hm0) ⟨72698, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum282 (mem363 Elkies28.K28Z025.datum282 hm1) ⟨72699, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum283 (mem363 Elkies28.K28Z025.datum283 hm2) ⟨72700, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145793

namespace Row145794
local instance : Fact (Nat.Prime 920741) := ⟨Elkies28.K28Z025.datum290.prime⟩
noncomputable def split : SplitData 920741 where
  t0 := Elkies28.K28Z025.datum290.translatedRoot
  t1 := Elkies28.K28Z025.datum291.translatedRoot
  t2 := Elkies28.K28Z025.datum292.translatedRoot
  exponent := Elkies28.K28Z025.datum290.exponent
  root0 := Elkies28.K28Z025.datum290.root
  root1 := Elkies28.K28Z025.datum291.root
  root2 := Elkies28.K28Z025.datum292.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145794)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72707, by decide⟩ ⟨72708, by decide⟩ ⟨72709, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145794) = [(72707, 2), (72708, 2), (72709, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum290 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum291 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum292 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum290 (mem363 Elkies28.K28Z025.datum290 hm0) ⟨72707, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum291 (mem363 Elkies28.K28Z025.datum291 hm1) ⟨72708, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum292 (mem363 Elkies28.K28Z025.datum292 hm2) ⟨72709, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145794

namespace Row145795
local instance : Fact (Nat.Prime 920761) := ⟨Elkies28.K28Z025.datum293.prime⟩
noncomputable def split : SplitData 920761 where
  t0 := Elkies28.K28Z025.datum293.translatedRoot
  t1 := Elkies28.K28Z025.datum294.translatedRoot
  t2 := Elkies28.K28Z025.datum295.translatedRoot
  exponent := Elkies28.K28Z025.datum293.exponent
  root0 := Elkies28.K28Z025.datum293.root
  root1 := Elkies28.K28Z025.datum294.root
  root2 := Elkies28.K28Z025.datum295.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145795)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72710, by decide⟩ ⟨72711, by decide⟩ ⟨72712, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145795) = [(72710, 2), (72711, 2), (72712, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum293 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum294 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum295 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum293 (mem363 Elkies28.K28Z025.datum293 hm0) ⟨72710, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum294 (mem363 Elkies28.K28Z025.datum294 hm1) ⟨72711, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum295 (mem363 Elkies28.K28Z025.datum295 hm2) ⟨72712, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145795

namespace Row145796
local instance : Fact (Nat.Prime 920833) := ⟨Elkies28.K28Z025.datum300.prime⟩
noncomputable def split : SplitData 920833 where
  t0 := Elkies28.K28Z025.datum300.translatedRoot
  t1 := Elkies28.K28Z025.datum301.translatedRoot
  t2 := Elkies28.K28Z025.datum302.translatedRoot
  exponent := Elkies28.K28Z025.datum300.exponent
  root0 := Elkies28.K28Z025.datum300.root
  root1 := Elkies28.K28Z025.datum301.root
  root2 := Elkies28.K28Z025.datum302.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145796)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72717, by decide⟩ ⟨72718, by decide⟩ ⟨72719, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145796) = [(72717, 2), (72718, 2), (72719, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum300 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum301 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum302 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum300 (mem363 Elkies28.K28Z025.datum300 hm0) ⟨72717, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum301 (mem363 Elkies28.K28Z025.datum301 hm1) ⟨72718, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum302 (mem363 Elkies28.K28Z025.datum302 hm2) ⟨72719, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145796

namespace Row145797
local instance : Fact (Nat.Prime 920947) := ⟨Elkies28.K28Z025.datum306.prime⟩
noncomputable def split : SplitData 920947 where
  t0 := Elkies28.K28Z025.datum306.translatedRoot
  t1 := Elkies28.K28Z025.datum307.translatedRoot
  t2 := Elkies28.K28Z025.datum308.translatedRoot
  exponent := Elkies28.K28Z025.datum306.exponent
  root0 := Elkies28.K28Z025.datum306.root
  root1 := Elkies28.K28Z025.datum307.root
  root2 := Elkies28.K28Z025.datum308.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145797)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72723, by decide⟩ ⟨72724, by decide⟩ ⟨72725, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145797) = [(72723, 2), (72724, 2), (72725, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum306 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum307 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum308 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum306 (mem363 Elkies28.K28Z025.datum306 hm0) ⟨72723, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum307 (mem363 Elkies28.K28Z025.datum307 hm1) ⟨72724, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum308 (mem363 Elkies28.K28Z025.datum308 hm2) ⟨72725, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145797

namespace Row145798
local instance : Fact (Nat.Prime 921029) := ⟨Elkies28.K28Z025.datum315.prime⟩
noncomputable def split : SplitData 921029 where
  t0 := Elkies28.K28Z025.datum315.translatedRoot
  t1 := Elkies28.K28Z025.datum316.translatedRoot
  t2 := Elkies28.K28Z025.datum317.translatedRoot
  exponent := Elkies28.K28Z025.datum315.exponent
  root0 := Elkies28.K28Z025.datum315.root
  root1 := Elkies28.K28Z025.datum316.root
  root2 := Elkies28.K28Z025.datum317.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145798)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72732, by decide⟩ ⟨72733, by decide⟩ ⟨72734, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145798) = [(72732, 2), (72733, 2), (72734, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum315 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum316 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum317 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum315 (mem363 Elkies28.K28Z025.datum315 hm0) ⟨72732, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum316 (mem363 Elkies28.K28Z025.datum316 hm1) ⟨72733, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum317 (mem363 Elkies28.K28Z025.datum317 hm2) ⟨72734, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145798

namespace Row145799
local instance : Fact (Nat.Prime 921407) := ⟨Elkies28.K28Z025.datum335.prime⟩
noncomputable def split : SplitData 921407 where
  t0 := Elkies28.K28Z025.datum335.translatedRoot
  t1 := Elkies28.K28Z025.datum336.translatedRoot
  t2 := Elkies28.K28Z025.datum337.translatedRoot
  exponent := Elkies28.K28Z025.datum335.exponent
  root0 := Elkies28.K28Z025.datum335.root
  root1 := Elkies28.K28Z025.datum336.root
  root2 := Elkies28.K28Z025.datum337.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145799)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72752, by decide⟩ ⟨72753, by decide⟩ ⟨72754, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145799) = [(72752, 2), (72753, 2), (72754, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum335 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum336 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum337 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum335 (mem363 Elkies28.K28Z025.datum335 hm0) ⟨72752, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum336 (mem363 Elkies28.K28Z025.datum336 hm1) ⟨72753, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum337 (mem363 Elkies28.K28Z025.datum337 hm2) ⟨72754, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145799

namespace Row145800
local instance : Fact (Nat.Prime 921457) := ⟨Elkies28.K28Z025.datum339.prime⟩
noncomputable def split : SplitData 921457 where
  t0 := Elkies28.K28Z025.datum339.translatedRoot
  t1 := Elkies28.K28Z025.datum340.translatedRoot
  t2 := Elkies28.K28Z025.datum341.translatedRoot
  exponent := Elkies28.K28Z025.datum339.exponent
  root0 := Elkies28.K28Z025.datum339.root
  root1 := Elkies28.K28Z025.datum340.root
  root2 := Elkies28.K28Z025.datum341.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145800)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72756, by decide⟩ ⟨72757, by decide⟩ ⟨72758, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145800) = [(72756, 2), (72757, 2), (72758, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum339 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum340 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum341 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum339 (mem363 Elkies28.K28Z025.datum339 hm0) ⟨72756, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum340 (mem363 Elkies28.K28Z025.datum340 hm1) ⟨72757, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum341 (mem363 Elkies28.K28Z025.datum341 hm2) ⟨72758, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145800

namespace Row145801
local instance : Fact (Nat.Prime 921491) := ⟨Elkies28.K28Z025.datum343.prime⟩
noncomputable def split : SplitData 921491 where
  t0 := Elkies28.K28Z025.datum343.translatedRoot
  t1 := Elkies28.K28Z025.datum344.translatedRoot
  t2 := Elkies28.K28Z025.datum345.translatedRoot
  exponent := Elkies28.K28Z025.datum343.exponent
  root0 := Elkies28.K28Z025.datum343.root
  root1 := Elkies28.K28Z025.datum344.root
  root2 := Elkies28.K28Z025.datum345.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145801)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72760, by decide⟩ ⟨72761, by decide⟩ ⟨72762, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145801) = [(72760, 2), (72761, 2), (72762, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum343 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum344 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum345 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum343 (mem363 Elkies28.K28Z025.datum343 hm0) ⟨72760, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum344 (mem363 Elkies28.K28Z025.datum344 hm1) ⟨72761, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum345 (mem363 Elkies28.K28Z025.datum345 hm2) ⟨72762, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145801

namespace Row145802
local instance : Fact (Nat.Prime 921499) := ⟨Elkies28.K28Z025.datum347.prime⟩
noncomputable def split : SplitData 921499 where
  t0 := Elkies28.K28Z025.datum347.translatedRoot
  t1 := Elkies28.K28Z025.datum348.translatedRoot
  t2 := Elkies28.K28Z025.datum349.translatedRoot
  exponent := Elkies28.K28Z025.datum347.exponent
  root0 := Elkies28.K28Z025.datum347.root
  root1 := Elkies28.K28Z025.datum348.root
  root2 := Elkies28.K28Z025.datum349.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145802)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72764, by decide⟩ ⟨72765, by decide⟩ ⟨72766, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145802) = [(72764, 2), (72765, 2), (72766, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum347 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum348 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum349 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum347 (mem363 Elkies28.K28Z025.datum347 hm0) ⟨72764, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum348 (mem363 Elkies28.K28Z025.datum348 hm1) ⟨72765, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum349 (mem363 Elkies28.K28Z025.datum349 hm2) ⟨72766, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145802

namespace Row145803
local instance : Fact (Nat.Prime 921629) := ⟨Elkies28.K28Z025.datum356.prime⟩
noncomputable def split : SplitData 921629 where
  t0 := Elkies28.K28Z025.datum356.translatedRoot
  t1 := Elkies28.K28Z025.datum357.translatedRoot
  t2 := Elkies28.K28Z025.datum358.translatedRoot
  exponent := Elkies28.K28Z025.datum356.exponent
  root0 := Elkies28.K28Z025.datum356.root
  root1 := Elkies28.K28Z025.datum357.root
  root2 := Elkies28.K28Z025.datum358.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145803)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72773, by decide⟩ ⟨72774, by decide⟩ ⟨72775, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145803) = [(72773, 2), (72774, 2), (72775, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum356 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum357 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum358 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum356 (mem363 Elkies28.K28Z025.datum356 hm0) ⟨72773, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum357 (mem363 Elkies28.K28Z025.datum357 hm1) ⟨72774, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum358 (mem363 Elkies28.K28Z025.datum358 hm2) ⟨72775, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145803

namespace Row145804
local instance : Fact (Nat.Prime 921643) := ⟨Elkies28.K28Z025.datum360.prime⟩
noncomputable def split : SplitData 921643 where
  t0 := Elkies28.K28Z025.datum360.translatedRoot
  t1 := Elkies28.K28Z025.datum361.translatedRoot
  t2 := Elkies28.K28Z025.datum362.translatedRoot
  exponent := Elkies28.K28Z025.datum360.exponent
  root0 := Elkies28.K28Z025.datum360.root
  root1 := Elkies28.K28Z025.datum361.root
  root2 := Elkies28.K28Z025.datum362.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145804)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72777, by decide⟩ ⟨72778, by decide⟩ ⟨72779, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145804) = [(72777, 2), (72778, 2), (72779, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum360 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum361 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum362 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum360 (mem363 Elkies28.K28Z025.datum360 hm0) ⟨72777, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum361 (mem363 Elkies28.K28Z025.datum361 hm1) ⟨72778, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum362 (mem363 Elkies28.K28Z025.datum362 hm2) ⟨72779, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145804

namespace Row145805
local instance : Fact (Nat.Prime 921737) := ⟨Elkies28.K28Z025.datum366.prime⟩
noncomputable def split : SplitData 921737 where
  t0 := Elkies28.K28Z025.datum366.translatedRoot
  t1 := Elkies28.K28Z025.datum367.translatedRoot
  t2 := Elkies28.K28Z025.datum368.translatedRoot
  exponent := Elkies28.K28Z025.datum366.exponent
  root0 := Elkies28.K28Z025.datum366.root
  root1 := Elkies28.K28Z025.datum367.root
  root2 := Elkies28.K28Z025.datum368.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145805)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72783, by decide⟩ ⟨72784, by decide⟩ ⟨72785, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145805) = [(72783, 2), (72784, 2), (72785, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum366 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum367 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum368 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum366 (mem363 Elkies28.K28Z025.datum366 hm0) ⟨72783, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum367 (mem363 Elkies28.K28Z025.datum367 hm1) ⟨72784, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum368 (mem363 Elkies28.K28Z025.datum368 hm2) ⟨72785, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145805

namespace Row145806
local instance : Fact (Nat.Prime 921749) := ⟨Elkies28.K28Z025.datum370.prime⟩
noncomputable def split : SplitData 921749 where
  t0 := Elkies28.K28Z025.datum370.translatedRoot
  t1 := Elkies28.K28Z025.datum371.translatedRoot
  t2 := Elkies28.K28Z025.datum372.translatedRoot
  exponent := Elkies28.K28Z025.datum370.exponent
  root0 := Elkies28.K28Z025.datum370.root
  root1 := Elkies28.K28Z025.datum371.root
  root2 := Elkies28.K28Z025.datum372.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145806)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72787, by decide⟩ ⟨72788, by decide⟩ ⟨72789, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145806) = [(72787, 2), (72788, 2), (72789, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum370 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum371 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum372 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum370 (mem363 Elkies28.K28Z025.datum370 hm0) ⟨72787, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum371 (mem363 Elkies28.K28Z025.datum371 hm1) ⟨72788, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum372 (mem363 Elkies28.K28Z025.datum372 hm2) ⟨72789, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145806

namespace Row145807
local instance : Fact (Nat.Prime 921751) := ⟨Elkies28.K28Z025.datum373.prime⟩
noncomputable def split : SplitData 921751 where
  t0 := Elkies28.K28Z025.datum373.translatedRoot
  t1 := Elkies28.K28Z025.datum374.translatedRoot
  t2 := Elkies28.K28Z025.datum375.translatedRoot
  exponent := Elkies28.K28Z025.datum373.exponent
  root0 := Elkies28.K28Z025.datum373.root
  root1 := Elkies28.K28Z025.datum374.root
  root2 := Elkies28.K28Z025.datum375.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145807)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72790, by decide⟩ ⟨72791, by decide⟩ ⟨72792, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145807) = [(72790, 2), (72791, 2), (72792, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum373 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum374 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum375 ∈ Elkies28.K28C363.rawData := by simp [Elkies28.K28C363.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum373 (mem363 Elkies28.K28Z025.datum373 hm0) ⟨72790, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum374 (mem363 Elkies28.K28Z025.datum374 hm1) ⟨72791, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum375 (mem363 Elkies28.K28Z025.datum375 hm2) ⟨72792, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145807

namespace Row145808
local instance : Fact (Nat.Prime 922037) := ⟨Elkies28.K28Z025.datum386.prime⟩
noncomputable def split : SplitData 922037 where
  t0 := Elkies28.K28Z025.datum386.translatedRoot
  t1 := Elkies28.K28Z025.datum387.translatedRoot
  t2 := Elkies28.K28Z025.datum388.translatedRoot
  exponent := Elkies28.K28Z025.datum386.exponent
  root0 := Elkies28.K28Z025.datum386.root
  root1 := Elkies28.K28Z025.datum387.root
  root2 := Elkies28.K28Z025.datum388.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145808)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72803, by decide⟩ ⟨72804, by decide⟩ ⟨72805, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145808) = [(72803, 2), (72804, 2), (72805, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum386 ∈ Elkies28.K28C364.rawData := by simp [Elkies28.K28C364.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum387 ∈ Elkies28.K28C364.rawData := by simp [Elkies28.K28C364.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum388 ∈ Elkies28.K28C364.rawData := by simp [Elkies28.K28C364.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum386 (mem364 Elkies28.K28Z025.datum386 hm0) ⟨72803, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum387 (mem364 Elkies28.K28Z025.datum387 hm1) ⟨72804, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum388 (mem364 Elkies28.K28Z025.datum388 hm2) ⟨72805, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145808

namespace Row145809
local instance : Fact (Nat.Prime 922211) := ⟨Elkies28.K28Z025.datum398.prime⟩
noncomputable def split : SplitData 922211 where
  t0 := Elkies28.K28Z025.datum398.translatedRoot
  t1 := Elkies28.K28Z025.datum399.translatedRoot
  t2 := Elkies28.K28Z025.datum400.translatedRoot
  exponent := Elkies28.K28Z025.datum398.exponent
  root0 := Elkies28.K28Z025.datum398.root
  root1 := Elkies28.K28Z025.datum399.root
  root2 := Elkies28.K28Z025.datum400.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145809)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72815, by decide⟩ ⟨72816, by decide⟩ ⟨72817, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145809) = [(72815, 2), (72816, 2), (72817, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum398 ∈ Elkies28.K28C364.rawData := by simp [Elkies28.K28C364.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum399 ∈ Elkies28.K28C364.rawData := by simp [Elkies28.K28C364.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum400 ∈ Elkies28.K28C364.rawData := by simp [Elkies28.K28C364.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum398 (mem364 Elkies28.K28Z025.datum398 hm0) ⟨72815, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum399 (mem364 Elkies28.K28Z025.datum399 hm1) ⟨72816, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum400 (mem364 Elkies28.K28Z025.datum400 hm2) ⟨72817, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145809

namespace Row145810
local instance : Fact (Nat.Prime 922237) := ⟨Elkies28.K28Z025.datum403.prime⟩
noncomputable def split : SplitData 922237 where
  t0 := Elkies28.K28Z025.datum403.translatedRoot
  t1 := Elkies28.K28Z025.datum404.translatedRoot
  t2 := Elkies28.K28Z025.datum405.translatedRoot
  exponent := Elkies28.K28Z025.datum403.exponent
  root0 := Elkies28.K28Z025.datum403.root
  root1 := Elkies28.K28Z025.datum404.root
  root2 := Elkies28.K28Z025.datum405.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145810)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72820, by decide⟩ ⟨72821, by decide⟩ ⟨72822, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145810) = [(72820, 2), (72821, 2), (72822, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum403 ∈ Elkies28.K28C364.rawData := by simp [Elkies28.K28C364.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum404 ∈ Elkies28.K28C364.rawData := by simp [Elkies28.K28C364.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum405 ∈ Elkies28.K28C364.rawData := by simp [Elkies28.K28C364.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum403 (mem364 Elkies28.K28Z025.datum403 hm0) ⟨72820, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum404 (mem364 Elkies28.K28Z025.datum404 hm1) ⟨72821, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum405 (mem364 Elkies28.K28Z025.datum405 hm2) ⟨72822, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145810

namespace Row145811
local instance : Fact (Nat.Prime 922289) := ⟨Elkies28.K28Z025.datum407.prime⟩
noncomputable def split : SplitData 922289 where
  t0 := Elkies28.K28Z025.datum407.translatedRoot
  t1 := Elkies28.K28Z025.datum408.translatedRoot
  t2 := Elkies28.K28Z025.datum409.translatedRoot
  exponent := Elkies28.K28Z025.datum407.exponent
  root0 := Elkies28.K28Z025.datum407.root
  root1 := Elkies28.K28Z025.datum408.root
  root2 := Elkies28.K28Z025.datum409.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145811)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72824, by decide⟩ ⟨72825, by decide⟩ ⟨72826, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145811) = [(72824, 2), (72825, 2), (72826, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum407 ∈ Elkies28.K28C364.rawData := by simp [Elkies28.K28C364.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum408 ∈ Elkies28.K28C364.rawData := by simp [Elkies28.K28C364.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum409 ∈ Elkies28.K28C364.rawData := by simp [Elkies28.K28C364.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum407 (mem364 Elkies28.K28Z025.datum407 hm0) ⟨72824, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum408 (mem364 Elkies28.K28Z025.datum408 hm1) ⟨72825, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum409 (mem364 Elkies28.K28Z025.datum409 hm2) ⟨72826, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145811

namespace Row145812
local instance : Fact (Nat.Prime 922303) := ⟨Elkies28.K28Z025.datum411.prime⟩
noncomputable def split : SplitData 922303 where
  t0 := Elkies28.K28Z025.datum411.translatedRoot
  t1 := Elkies28.K28Z025.datum412.translatedRoot
  t2 := Elkies28.K28Z025.datum413.translatedRoot
  exponent := Elkies28.K28Z025.datum411.exponent
  root0 := Elkies28.K28Z025.datum411.root
  root1 := Elkies28.K28Z025.datum412.root
  root2 := Elkies28.K28Z025.datum413.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145812)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72828, by decide⟩ ⟨72829, by decide⟩ ⟨72830, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145812) = [(72828, 2), (72829, 2), (72830, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum411 ∈ Elkies28.K28C364.rawData := by simp [Elkies28.K28C364.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum412 ∈ Elkies28.K28C364.rawData := by simp [Elkies28.K28C364.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum413 ∈ Elkies28.K28C364.rawData := by simp [Elkies28.K28C364.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum411 (mem364 Elkies28.K28Z025.datum411 hm0) ⟨72828, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum412 (mem364 Elkies28.K28Z025.datum412 hm1) ⟨72829, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum413 (mem364 Elkies28.K28Z025.datum413 hm2) ⟨72830, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145812

namespace Row145813
local instance : Fact (Nat.Prime 922321) := ⟨Elkies28.K28Z025.datum415.prime⟩
noncomputable def split : SplitData 922321 where
  t0 := Elkies28.K28Z025.datum415.translatedRoot
  t1 := Elkies28.K28Z025.datum416.translatedRoot
  t2 := Elkies28.K28Z025.datum417.translatedRoot
  exponent := Elkies28.K28Z025.datum415.exponent
  root0 := Elkies28.K28Z025.datum415.root
  root1 := Elkies28.K28Z025.datum416.root
  root2 := Elkies28.K28Z025.datum417.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145813)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72832, by decide⟩ ⟨72833, by decide⟩ ⟨72834, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145813) = [(72832, 2), (72833, 2), (72834, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum415 ∈ Elkies28.K28C364.rawData := by simp [Elkies28.K28C364.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum416 ∈ Elkies28.K28C364.rawData := by simp [Elkies28.K28C364.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum417 ∈ Elkies28.K28C364.rawData := by simp [Elkies28.K28C364.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum415 (mem364 Elkies28.K28Z025.datum415 hm0) ⟨72832, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum416 (mem364 Elkies28.K28Z025.datum416 hm1) ⟨72833, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum417 (mem364 Elkies28.K28Z025.datum417 hm2) ⟨72834, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145813

namespace Row145814
local instance : Fact (Nat.Prime 922463) := ⟨Elkies28.K28Z025.datum426.prime⟩
noncomputable def split : SplitData 922463 where
  t0 := Elkies28.K28Z025.datum426.translatedRoot
  t1 := Elkies28.K28Z025.datum427.translatedRoot
  t2 := Elkies28.K28Z025.datum428.translatedRoot
  exponent := Elkies28.K28Z025.datum426.exponent
  root0 := Elkies28.K28Z025.datum426.root
  root1 := Elkies28.K28Z025.datum427.root
  root2 := Elkies28.K28Z025.datum428.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145814)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72843, by decide⟩ ⟨72844, by decide⟩ ⟨72845, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145814) = [(72843, 2), (72844, 2), (72845, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum426 ∈ Elkies28.K28C364.rawData := by simp [Elkies28.K28C364.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum427 ∈ Elkies28.K28C364.rawData := by simp [Elkies28.K28C364.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum428 ∈ Elkies28.K28C364.rawData := by simp [Elkies28.K28C364.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum426 (mem364 Elkies28.K28Z025.datum426 hm0) ⟨72843, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum427 (mem364 Elkies28.K28Z025.datum427 hm1) ⟨72844, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum428 (mem364 Elkies28.K28Z025.datum428 hm2) ⟨72845, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145814

namespace Row145815
local instance : Fact (Nat.Prime 922499) := ⟨Elkies28.K28Z025.datum431.prime⟩
noncomputable def split : SplitData 922499 where
  t0 := Elkies28.K28Z025.datum431.translatedRoot
  t1 := Elkies28.K28Z025.datum432.translatedRoot
  t2 := Elkies28.K28Z025.datum433.translatedRoot
  exponent := Elkies28.K28Z025.datum431.exponent
  root0 := Elkies28.K28Z025.datum431.root
  root1 := Elkies28.K28Z025.datum432.root
  root2 := Elkies28.K28Z025.datum433.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145815)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72848, by decide⟩ ⟨72849, by decide⟩ ⟨72850, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145815) = [(72848, 2), (72849, 2), (72850, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum431 ∈ Elkies28.K28C364.rawData := by simp [Elkies28.K28C364.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum432 ∈ Elkies28.K28C364.rawData := by simp [Elkies28.K28C364.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum433 ∈ Elkies28.K28C364.rawData := by simp [Elkies28.K28C364.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum431 (mem364 Elkies28.K28Z025.datum431 hm0) ⟨72848, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum432 (mem364 Elkies28.K28Z025.datum432 hm1) ⟨72849, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum433 (mem364 Elkies28.K28Z025.datum433 hm2) ⟨72850, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145815

namespace Row145816
local instance : Fact (Nat.Prime 922513) := ⟨Elkies28.K28Z025.datum434.prime⟩
noncomputable def split : SplitData 922513 where
  t0 := Elkies28.K28Z025.datum434.translatedRoot
  t1 := Elkies28.K28Z025.datum435.translatedRoot
  t2 := Elkies28.K28Z025.datum436.translatedRoot
  exponent := Elkies28.K28Z025.datum434.exponent
  root0 := Elkies28.K28Z025.datum434.root
  root1 := Elkies28.K28Z025.datum435.root
  root2 := Elkies28.K28Z025.datum436.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145816)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72851, by decide⟩ ⟨72852, by decide⟩ ⟨72853, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145816) = [(72851, 2), (72852, 2), (72853, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum434 ∈ Elkies28.K28C364.rawData := by simp [Elkies28.K28C364.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum435 ∈ Elkies28.K28C364.rawData := by simp [Elkies28.K28C364.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum436 ∈ Elkies28.K28C364.rawData := by simp [Elkies28.K28C364.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum434 (mem364 Elkies28.K28Z025.datum434 hm0) ⟨72851, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum435 (mem364 Elkies28.K28Z025.datum435 hm1) ⟨72852, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum436 (mem364 Elkies28.K28Z025.datum436 hm2) ⟨72853, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145816

namespace Row145817
local instance : Fact (Nat.Prime 922561) := ⟨Elkies28.K28Z025.datum439.prime⟩
noncomputable def split : SplitData 922561 where
  t0 := Elkies28.K28Z025.datum439.translatedRoot
  t1 := Elkies28.K28Z025.datum440.translatedRoot
  t2 := Elkies28.K28Z025.datum441.translatedRoot
  exponent := Elkies28.K28Z025.datum439.exponent
  root0 := Elkies28.K28Z025.datum439.root
  root1 := Elkies28.K28Z025.datum440.root
  root2 := Elkies28.K28Z025.datum441.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145817)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72856, by decide⟩ ⟨72857, by decide⟩ ⟨72858, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145817) = [(72856, 2), (72857, 2), (72858, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum439 ∈ Elkies28.K28C364.rawData := by simp [Elkies28.K28C364.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum440 ∈ Elkies28.K28C364.rawData := by simp [Elkies28.K28C364.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum441 ∈ Elkies28.K28C364.rawData := by simp [Elkies28.K28C364.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum439 (mem364 Elkies28.K28Z025.datum439 hm0) ⟨72856, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum440 (mem364 Elkies28.K28Z025.datum440 hm1) ⟨72857, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum441 (mem364 Elkies28.K28Z025.datum441 hm2) ⟨72858, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145817

namespace Row145818
local instance : Fact (Nat.Prime 922619) := ⟨Elkies28.K28Z025.datum444.prime⟩
noncomputable def split : SplitData 922619 where
  t0 := Elkies28.K28Z025.datum444.translatedRoot
  t1 := Elkies28.K28Z025.datum445.translatedRoot
  t2 := Elkies28.K28Z025.datum446.translatedRoot
  exponent := Elkies28.K28Z025.datum444.exponent
  root0 := Elkies28.K28Z025.datum444.root
  root1 := Elkies28.K28Z025.datum445.root
  root2 := Elkies28.K28Z025.datum446.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145818)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72861, by decide⟩ ⟨72862, by decide⟩ ⟨72863, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145818) = [(72861, 2), (72862, 2), (72863, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum444 ∈ Elkies28.K28C364.rawData := by simp [Elkies28.K28C364.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum445 ∈ Elkies28.K28C364.rawData := by simp [Elkies28.K28C364.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum446 ∈ Elkies28.K28C364.rawData := by simp [Elkies28.K28C364.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum444 (mem364 Elkies28.K28Z025.datum444 hm0) ⟨72861, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum445 (mem364 Elkies28.K28Z025.datum445 hm1) ⟨72862, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum446 (mem364 Elkies28.K28Z025.datum446 hm2) ⟨72863, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145818

namespace Row145819
local instance : Fact (Nat.Prime 922681) := ⟨Elkies28.K28Z025.datum454.prime⟩
noncomputable def split : SplitData 922681 where
  t0 := Elkies28.K28Z025.datum454.translatedRoot
  t1 := Elkies28.K28Z025.datum455.translatedRoot
  t2 := Elkies28.K28Z025.datum456.translatedRoot
  exponent := Elkies28.K28Z025.datum454.exponent
  root0 := Elkies28.K28Z025.datum454.root
  root1 := Elkies28.K28Z025.datum455.root
  root2 := Elkies28.K28Z025.datum456.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145819)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72871, by decide⟩ ⟨72872, by decide⟩ ⟨72873, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145819) = [(72871, 2), (72872, 2), (72873, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum454 ∈ Elkies28.K28C364.rawData := by simp [Elkies28.K28C364.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum455 ∈ Elkies28.K28C364.rawData := by simp [Elkies28.K28C364.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum456 ∈ Elkies28.K28C364.rawData := by simp [Elkies28.K28C364.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum454 (mem364 Elkies28.K28Z025.datum454 hm0) ⟨72871, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum455 (mem364 Elkies28.K28Z025.datum455 hm1) ⟨72872, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum456 (mem364 Elkies28.K28Z025.datum456 hm2) ⟨72873, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145819

namespace Row145820
local instance : Fact (Nat.Prime 922741) := ⟨Elkies28.K28Z025.datum460.prime⟩
noncomputable def split : SplitData 922741 where
  t0 := Elkies28.K28Z025.datum460.translatedRoot
  t1 := Elkies28.K28Z025.datum461.translatedRoot
  t2 := Elkies28.K28Z025.datum462.translatedRoot
  exponent := Elkies28.K28Z025.datum460.exponent
  root0 := Elkies28.K28Z025.datum460.root
  root1 := Elkies28.K28Z025.datum461.root
  root2 := Elkies28.K28Z025.datum462.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145820)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72877, by decide⟩ ⟨72878, by decide⟩ ⟨72879, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145820) = [(72877, 2), (72878, 2), (72879, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum460 ∈ Elkies28.K28C364.rawData := by simp [Elkies28.K28C364.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum461 ∈ Elkies28.K28C364.rawData := by simp [Elkies28.K28C364.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum462 ∈ Elkies28.K28C364.rawData := by simp [Elkies28.K28C364.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum460 (mem364 Elkies28.K28Z025.datum460 hm0) ⟨72877, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum461 (mem364 Elkies28.K28Z025.datum461 hm1) ⟨72878, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum462 (mem364 Elkies28.K28Z025.datum462 hm2) ⟨72879, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145820

namespace Row145821
local instance : Fact (Nat.Prime 922781) := ⟨Elkies28.K28Z025.datum463.prime⟩
noncomputable def split : SplitData 922781 where
  t0 := Elkies28.K28Z025.datum463.translatedRoot
  t1 := Elkies28.K28Z025.datum464.translatedRoot
  t2 := Elkies28.K28Z025.datum465.translatedRoot
  exponent := Elkies28.K28Z025.datum463.exponent
  root0 := Elkies28.K28Z025.datum463.root
  root1 := Elkies28.K28Z025.datum464.root
  root2 := Elkies28.K28Z025.datum465.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145821)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72880, by decide⟩ ⟨72881, by decide⟩ ⟨72882, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145821) = [(72880, 2), (72881, 2), (72882, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum463 ∈ Elkies28.K28C364.rawData := by simp [Elkies28.K28C364.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum464 ∈ Elkies28.K28C364.rawData := by simp [Elkies28.K28C364.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum465 ∈ Elkies28.K28C364.rawData := by simp [Elkies28.K28C364.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum463 (mem364 Elkies28.K28Z025.datum463 hm0) ⟨72880, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum464 (mem364 Elkies28.K28Z025.datum464 hm1) ⟨72881, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum465 (mem364 Elkies28.K28Z025.datum465 hm2) ⟨72882, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145821

namespace Row145822
local instance : Fact (Nat.Prime 923249) := ⟨Elkies28.K28Z025.datum482.prime⟩
noncomputable def split : SplitData 923249 where
  t0 := Elkies28.K28Z025.datum482.translatedRoot
  t1 := Elkies28.K28Z025.datum483.translatedRoot
  t2 := Elkies28.K28Z025.datum484.translatedRoot
  exponent := Elkies28.K28Z025.datum482.exponent
  root0 := Elkies28.K28Z025.datum482.root
  root1 := Elkies28.K28Z025.datum483.root
  root2 := Elkies28.K28Z025.datum484.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145822)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72899, by decide⟩ ⟨72900, by decide⟩ ⟨72901, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145822) = [(72899, 2), (72900, 2), (72901, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum482 ∈ Elkies28.K28C364.rawData := by simp [Elkies28.K28C364.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum483 ∈ Elkies28.K28C364.rawData := by simp [Elkies28.K28C364.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum484 ∈ Elkies28.K28C364.rawData := by simp [Elkies28.K28C364.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum482 (mem364 Elkies28.K28Z025.datum482 hm0) ⟨72899, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum483 (mem364 Elkies28.K28Z025.datum483 hm1) ⟨72900, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum484 (mem364 Elkies28.K28Z025.datum484 hm2) ⟨72901, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145822

namespace Row145823
local instance : Fact (Nat.Prime 923311) := ⟨Elkies28.K28Z025.datum485.prime⟩
noncomputable def split : SplitData 923311 where
  t0 := Elkies28.K28Z025.datum485.translatedRoot
  t1 := Elkies28.K28Z025.datum486.translatedRoot
  t2 := Elkies28.K28Z025.datum487.translatedRoot
  exponent := Elkies28.K28Z025.datum485.exponent
  root0 := Elkies28.K28Z025.datum485.root
  root1 := Elkies28.K28Z025.datum486.root
  root2 := Elkies28.K28Z025.datum487.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145823)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72902, by decide⟩ ⟨72903, by decide⟩ ⟨72904, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145823) = [(72902, 2), (72903, 2), (72904, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum485 ∈ Elkies28.K28C364.rawData := by simp [Elkies28.K28C364.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum486 ∈ Elkies28.K28C364.rawData := by simp [Elkies28.K28C364.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum487 ∈ Elkies28.K28C364.rawData := by simp [Elkies28.K28C364.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum485 (mem364 Elkies28.K28Z025.datum485 hm0) ⟨72902, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum486 (mem364 Elkies28.K28Z025.datum486 hm1) ⟨72903, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum487 (mem364 Elkies28.K28Z025.datum487 hm2) ⟨72904, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145823

namespace Row145824
local instance : Fact (Nat.Prime 923441) := ⟨Elkies28.K28Z025.datum493.prime⟩
noncomputable def split : SplitData 923441 where
  t0 := Elkies28.K28Z025.datum493.translatedRoot
  t1 := Elkies28.K28Z025.datum494.translatedRoot
  t2 := Elkies28.K28Z025.datum495.translatedRoot
  exponent := Elkies28.K28Z025.datum493.exponent
  root0 := Elkies28.K28Z025.datum493.root
  root1 := Elkies28.K28Z025.datum494.root
  root2 := Elkies28.K28Z025.datum495.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145824)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72910, by decide⟩ ⟨72911, by decide⟩ ⟨72912, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145824) = [(72910, 2), (72911, 2), (72912, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum493 ∈ Elkies28.K28C364.rawData := by simp [Elkies28.K28C364.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum494 ∈ Elkies28.K28C364.rawData := by simp [Elkies28.K28C364.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum495 ∈ Elkies28.K28C364.rawData := by simp [Elkies28.K28C364.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum493 (mem364 Elkies28.K28Z025.datum493 hm0) ⟨72910, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum494 (mem364 Elkies28.K28Z025.datum494 hm1) ⟨72911, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum495 (mem364 Elkies28.K28Z025.datum495 hm2) ⟨72912, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145824

namespace Row145825
local instance : Fact (Nat.Prime 923471) := ⟨Elkies28.K28Z025.datum497.prime⟩
noncomputable def split : SplitData 923471 where
  t0 := Elkies28.K28Z025.datum497.translatedRoot
  t1 := Elkies28.K28Z025.datum498.translatedRoot
  t2 := Elkies28.K28Z025.datum499.translatedRoot
  exponent := Elkies28.K28Z025.datum497.exponent
  root0 := Elkies28.K28Z025.datum497.root
  root1 := Elkies28.K28Z025.datum498.root
  root2 := Elkies28.K28Z025.datum499.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145825)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72914, by decide⟩ ⟨72915, by decide⟩ ⟨72916, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145825) = [(72914, 2), (72915, 2), (72916, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum497 ∈ Elkies28.K28C364.rawData := by simp [Elkies28.K28C364.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum498 ∈ Elkies28.K28C364.rawData := by simp [Elkies28.K28C364.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum499 ∈ Elkies28.K28C364.rawData := by simp [Elkies28.K28C364.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum497 (mem364 Elkies28.K28Z025.datum497 hm0) ⟨72914, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum498 (mem364 Elkies28.K28Z025.datum498 hm1) ⟨72915, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum499 (mem364 Elkies28.K28Z025.datum499 hm2) ⟨72916, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145825

namespace Row145826
local instance : Fact (Nat.Prime 923641) := ⟨Elkies28.K28Z025.datum510.prime⟩
noncomputable def split : SplitData 923641 where
  t0 := Elkies28.K28Z025.datum510.translatedRoot
  t1 := Elkies28.K28Z025.datum511.translatedRoot
  t2 := Elkies28.K28Z025.datum512.translatedRoot
  exponent := Elkies28.K28Z025.datum510.exponent
  root0 := Elkies28.K28Z025.datum510.root
  root1 := Elkies28.K28Z025.datum511.root
  root2 := Elkies28.K28Z025.datum512.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145826)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72927, by decide⟩ ⟨72928, by decide⟩ ⟨72929, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145826) = [(72927, 2), (72928, 2), (72929, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum510 ∈ Elkies28.K28C364.rawData := by simp [Elkies28.K28C364.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum511 ∈ Elkies28.K28C364.rawData := by simp [Elkies28.K28C364.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum512 ∈ Elkies28.K28C364.rawData := by simp [Elkies28.K28C364.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum510 (mem364 Elkies28.K28Z025.datum510 hm0) ⟨72927, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum511 (mem364 Elkies28.K28Z025.datum511 hm1) ⟨72928, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum512 (mem364 Elkies28.K28Z025.datum512 hm2) ⟨72929, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145826

namespace Row145827
local instance : Fact (Nat.Prime 923939) := ⟨Elkies28.K28Z025.datum526.prime⟩
noncomputable def split : SplitData 923939 where
  t0 := Elkies28.K28Z025.datum526.translatedRoot
  t1 := Elkies28.K28Z025.datum527.translatedRoot
  t2 := Elkies28.K28Z025.datum528.translatedRoot
  exponent := Elkies28.K28Z025.datum526.exponent
  root0 := Elkies28.K28Z025.datum526.root
  root1 := Elkies28.K28Z025.datum527.root
  root2 := Elkies28.K28Z025.datum528.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145827)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72943, by decide⟩ ⟨72944, by decide⟩ ⟨72945, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145827) = [(72943, 2), (72944, 2), (72945, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum526 ∈ Elkies28.K28C364.rawData := by simp [Elkies28.K28C364.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum527 ∈ Elkies28.K28C364.rawData := by simp [Elkies28.K28C364.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum528 ∈ Elkies28.K28C364.rawData := by simp [Elkies28.K28C364.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum526 (mem364 Elkies28.K28Z025.datum526 hm0) ⟨72943, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum527 (mem364 Elkies28.K28Z025.datum527 hm1) ⟨72944, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum528 (mem364 Elkies28.K28Z025.datum528 hm2) ⟨72945, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145827

namespace Row145828
local instance : Fact (Nat.Prime 923959) := ⟨Elkies28.K28Z025.datum531.prime⟩
noncomputable def split : SplitData 923959 where
  t0 := Elkies28.K28Z025.datum531.translatedRoot
  t1 := Elkies28.K28Z025.datum532.translatedRoot
  t2 := Elkies28.K28Z025.datum533.translatedRoot
  exponent := Elkies28.K28Z025.datum531.exponent
  root0 := Elkies28.K28Z025.datum531.root
  root1 := Elkies28.K28Z025.datum532.root
  root2 := Elkies28.K28Z025.datum533.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145828)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72948, by decide⟩ ⟨72949, by decide⟩ ⟨72950, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145828) = [(72948, 2), (72949, 2), (72950, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum531 ∈ Elkies28.K28C364.rawData := by simp [Elkies28.K28C364.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum532 ∈ Elkies28.K28C364.rawData := by simp [Elkies28.K28C364.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum533 ∈ Elkies28.K28C364.rawData := by simp [Elkies28.K28C364.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum531 (mem364 Elkies28.K28Z025.datum531 hm0) ⟨72948, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum532 (mem364 Elkies28.K28Z025.datum532 hm1) ⟨72949, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum533 (mem364 Elkies28.K28Z025.datum533 hm2) ⟨72950, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145828

namespace Row145829
local instance : Fact (Nat.Prime 924059) := ⟨Elkies28.K28Z025.datum537.prime⟩
noncomputable def split : SplitData 924059 where
  t0 := Elkies28.K28Z025.datum537.translatedRoot
  t1 := Elkies28.K28Z025.datum538.translatedRoot
  t2 := Elkies28.K28Z025.datum539.translatedRoot
  exponent := Elkies28.K28Z025.datum537.exponent
  root0 := Elkies28.K28Z025.datum537.root
  root1 := Elkies28.K28Z025.datum538.root
  root2 := Elkies28.K28Z025.datum539.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145829)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72954, by decide⟩ ⟨72955, by decide⟩ ⟨72956, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145829) = [(72954, 2), (72955, 2), (72956, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum537 ∈ Elkies28.K28C364.rawData := by simp [Elkies28.K28C364.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum538 ∈ Elkies28.K28C364.rawData := by simp [Elkies28.K28C364.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum539 ∈ Elkies28.K28C364.rawData := by simp [Elkies28.K28C364.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum537 (mem364 Elkies28.K28Z025.datum537 hm0) ⟨72954, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum538 (mem364 Elkies28.K28Z025.datum538 hm1) ⟨72955, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum539 (mem364 Elkies28.K28Z025.datum539 hm2) ⟨72956, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145829

namespace Row145830
local instance : Fact (Nat.Prime 924083) := ⟨Elkies28.K28Z025.datum541.prime⟩
noncomputable def split : SplitData 924083 where
  t0 := Elkies28.K28Z025.datum541.translatedRoot
  t1 := Elkies28.K28Z025.datum542.translatedRoot
  t2 := Elkies28.K28Z025.datum543.translatedRoot
  exponent := Elkies28.K28Z025.datum541.exponent
  root0 := Elkies28.K28Z025.datum541.root
  root1 := Elkies28.K28Z025.datum542.root
  root2 := Elkies28.K28Z025.datum543.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145830)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72958, by decide⟩ ⟨72959, by decide⟩ ⟨72960, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145830) = [(72958, 2), (72959, 2), (72960, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum541 ∈ Elkies28.K28C364.rawData := by simp [Elkies28.K28C364.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum542 ∈ Elkies28.K28C364.rawData := by simp [Elkies28.K28C364.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum543 ∈ Elkies28.K28C364.rawData := by simp [Elkies28.K28C364.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum541 (mem364 Elkies28.K28Z025.datum541 hm0) ⟨72958, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum542 (mem364 Elkies28.K28Z025.datum542 hm1) ⟨72959, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum543 (mem364 Elkies28.K28Z025.datum543 hm2) ⟨72960, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145830

namespace Row145831
local instance : Fact (Nat.Prime 924191) := ⟨Elkies28.K28Z025.datum546.prime⟩
noncomputable def split : SplitData 924191 where
  t0 := Elkies28.K28Z025.datum546.translatedRoot
  t1 := Elkies28.K28Z025.datum547.translatedRoot
  t2 := Elkies28.K28Z025.datum548.translatedRoot
  exponent := Elkies28.K28Z025.datum546.exponent
  root0 := Elkies28.K28Z025.datum546.root
  root1 := Elkies28.K28Z025.datum547.root
  root2 := Elkies28.K28Z025.datum548.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145831)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72963, by decide⟩ ⟨72964, by decide⟩ ⟨72965, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145831) = [(72963, 2), (72964, 2), (72965, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum546 ∈ Elkies28.K28C364.rawData := by simp [Elkies28.K28C364.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum547 ∈ Elkies28.K28C364.rawData := by simp [Elkies28.K28C364.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum548 ∈ Elkies28.K28C364.rawData := by simp [Elkies28.K28C364.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum546 (mem364 Elkies28.K28Z025.datum546 hm0) ⟨72963, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum547 (mem364 Elkies28.K28Z025.datum547 hm1) ⟨72964, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum548 (mem364 Elkies28.K28Z025.datum548 hm2) ⟨72965, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145831

namespace Row145832
local instance : Fact (Nat.Prime 924241) := ⟨Elkies28.K28Z025.datum550.prime⟩
noncomputable def split : SplitData 924241 where
  t0 := Elkies28.K28Z025.datum550.translatedRoot
  t1 := Elkies28.K28Z025.datum551.translatedRoot
  t2 := Elkies28.K28Z025.datum552.translatedRoot
  exponent := Elkies28.K28Z025.datum550.exponent
  root0 := Elkies28.K28Z025.datum550.root
  root1 := Elkies28.K28Z025.datum551.root
  root2 := Elkies28.K28Z025.datum552.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145832)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72967, by decide⟩ ⟨72968, by decide⟩ ⟨72969, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145832) = [(72967, 2), (72968, 2), (72969, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum550 ∈ Elkies28.K28C364.rawData := by simp [Elkies28.K28C364.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum551 ∈ Elkies28.K28C364.rawData := by simp [Elkies28.K28C364.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum552 ∈ Elkies28.K28C364.rawData := by simp [Elkies28.K28C364.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum550 (mem364 Elkies28.K28Z025.datum550 hm0) ⟨72967, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum551 (mem364 Elkies28.K28Z025.datum551 hm1) ⟨72968, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum552 (mem364 Elkies28.K28Z025.datum552 hm2) ⟨72969, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145832

namespace Row145833
local instance : Fact (Nat.Prime 924281) := ⟨Elkies28.K28Z025.datum554.prime⟩
noncomputable def split : SplitData 924281 where
  t0 := Elkies28.K28Z025.datum554.translatedRoot
  t1 := Elkies28.K28Z025.datum555.translatedRoot
  t2 := Elkies28.K28Z025.datum556.translatedRoot
  exponent := Elkies28.K28Z025.datum554.exponent
  root0 := Elkies28.K28Z025.datum554.root
  root1 := Elkies28.K28Z025.datum555.root
  root2 := Elkies28.K28Z025.datum556.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145833)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72971, by decide⟩ ⟨72972, by decide⟩ ⟨72973, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145833) = [(72971, 2), (72972, 2), (72973, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum554 ∈ Elkies28.K28C364.rawData := by simp [Elkies28.K28C364.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum555 ∈ Elkies28.K28C364.rawData := by simp [Elkies28.K28C364.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum556 ∈ Elkies28.K28C364.rawData := by simp [Elkies28.K28C364.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum554 (mem364 Elkies28.K28Z025.datum554 hm0) ⟨72971, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum555 (mem364 Elkies28.K28Z025.datum555 hm1) ⟨72972, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum556 (mem364 Elkies28.K28Z025.datum556 hm2) ⟨72973, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145833

namespace Row145834
local instance : Fact (Nat.Prime 924283) := ⟨Elkies28.K28Z025.datum557.prime⟩
noncomputable def split : SplitData 924283 where
  t0 := Elkies28.K28Z025.datum557.translatedRoot
  t1 := Elkies28.K28Z025.datum558.translatedRoot
  t2 := Elkies28.K28Z025.datum559.translatedRoot
  exponent := Elkies28.K28Z025.datum557.exponent
  root0 := Elkies28.K28Z025.datum557.root
  root1 := Elkies28.K28Z025.datum558.root
  root2 := Elkies28.K28Z025.datum559.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145834)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72974, by decide⟩ ⟨72975, by decide⟩ ⟨72976, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145834) = [(72974, 2), (72975, 2), (72976, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum557 ∈ Elkies28.K28C364.rawData := by simp [Elkies28.K28C364.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum558 ∈ Elkies28.K28C364.rawData := by simp [Elkies28.K28C364.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum559 ∈ Elkies28.K28C364.rawData := by simp [Elkies28.K28C364.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum557 (mem364 Elkies28.K28Z025.datum557 hm0) ⟨72974, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum558 (mem364 Elkies28.K28Z025.datum558 hm1) ⟨72975, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum559 (mem364 Elkies28.K28Z025.datum559 hm2) ⟨72976, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145834

namespace Row145835
local instance : Fact (Nat.Prime 924551) := ⟨Elkies28.K28Z025.datum574.prime⟩
noncomputable def split : SplitData 924551 where
  t0 := Elkies28.K28Z025.datum574.translatedRoot
  t1 := Elkies28.K28Z025.datum575.translatedRoot
  t2 := Elkies28.K28Z025.datum576.translatedRoot
  exponent := Elkies28.K28Z025.datum574.exponent
  root0 := Elkies28.K28Z025.datum574.root
  root1 := Elkies28.K28Z025.datum575.root
  root2 := Elkies28.K28Z025.datum576.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145835)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72991, by decide⟩ ⟨72992, by decide⟩ ⟨72993, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145835) = [(72991, 2), (72992, 2), (72993, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum574 ∈ Elkies28.K28C364.rawData := by simp [Elkies28.K28C364.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum575 ∈ Elkies28.K28C364.rawData := by simp [Elkies28.K28C364.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum576 ∈ Elkies28.K28C364.rawData := by simp [Elkies28.K28C364.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum574 (mem364 Elkies28.K28Z025.datum574 hm0) ⟨72991, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum575 (mem364 Elkies28.K28Z025.datum575 hm1) ⟨72992, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum576 (mem364 Elkies28.K28Z025.datum576 hm2) ⟨72993, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145835

namespace Row145836
local instance : Fact (Nat.Prime 924601) := ⟨Elkies28.K28Z025.datum577.prime⟩
noncomputable def split : SplitData 924601 where
  t0 := Elkies28.K28Z025.datum577.translatedRoot
  t1 := Elkies28.K28Z025.datum578.translatedRoot
  t2 := Elkies28.K28Z025.datum579.translatedRoot
  exponent := Elkies28.K28Z025.datum577.exponent
  root0 := Elkies28.K28Z025.datum577.root
  root1 := Elkies28.K28Z025.datum578.root
  root2 := Elkies28.K28Z025.datum579.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145836)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨72994, by decide⟩ ⟨72995, by decide⟩ ⟨72996, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145836) = [(72994, 2), (72995, 2), (72996, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum577 ∈ Elkies28.K28C364.rawData := by simp [Elkies28.K28C364.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum578 ∈ Elkies28.K28C364.rawData := by simp [Elkies28.K28C364.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum579 ∈ Elkies28.K28C364.rawData := by simp [Elkies28.K28C364.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum577 (mem364 Elkies28.K28Z025.datum577 hm0) ⟨72994, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum578 (mem364 Elkies28.K28Z025.datum578 hm1) ⟨72995, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum579 (mem364 Elkies28.K28Z025.datum579 hm2) ⟨72996, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145836

namespace Row145837
local instance : Fact (Nat.Prime 924743) := ⟨Elkies28.K28Z025.datum586.prime⟩
noncomputable def split : SplitData 924743 where
  t0 := Elkies28.K28Z025.datum586.translatedRoot
  t1 := Elkies28.K28Z025.datum587.translatedRoot
  t2 := Elkies28.K28Z025.datum588.translatedRoot
  exponent := Elkies28.K28Z025.datum586.exponent
  root0 := Elkies28.K28Z025.datum586.root
  root1 := Elkies28.K28Z025.datum587.root
  root2 := Elkies28.K28Z025.datum588.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145837)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73003, by decide⟩ ⟨73004, by decide⟩ ⟨73005, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145837) = [(73003, 2), (73004, 2), (73005, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum586 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum587 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum588 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum586 (mem365 Elkies28.K28Z025.datum586 hm0) ⟨73003, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum587 (mem365 Elkies28.K28Z025.datum587 hm1) ⟨73004, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum588 (mem365 Elkies28.K28Z025.datum588 hm2) ⟨73005, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145837

namespace Row145838
local instance : Fact (Nat.Prime 924757) := ⟨Elkies28.K28Z025.datum590.prime⟩
noncomputable def split : SplitData 924757 where
  t0 := Elkies28.K28Z025.datum590.translatedRoot
  t1 := Elkies28.K28Z025.datum591.translatedRoot
  t2 := Elkies28.K28Z025.datum592.translatedRoot
  exponent := Elkies28.K28Z025.datum590.exponent
  root0 := Elkies28.K28Z025.datum590.root
  root1 := Elkies28.K28Z025.datum591.root
  root2 := Elkies28.K28Z025.datum592.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145838)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73007, by decide⟩ ⟨73008, by decide⟩ ⟨73009, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145838) = [(73007, 2), (73008, 2), (73009, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum590 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum591 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum592 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum590 (mem365 Elkies28.K28Z025.datum590 hm0) ⟨73007, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum591 (mem365 Elkies28.K28Z025.datum591 hm1) ⟨73008, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum592 (mem365 Elkies28.K28Z025.datum592 hm2) ⟨73009, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145838

namespace Row145839
local instance : Fact (Nat.Prime 924779) := ⟨Elkies28.K28Z025.datum595.prime⟩
noncomputable def split : SplitData 924779 where
  t0 := Elkies28.K28Z025.datum595.translatedRoot
  t1 := Elkies28.K28Z025.datum596.translatedRoot
  t2 := Elkies28.K28Z025.datum597.translatedRoot
  exponent := Elkies28.K28Z025.datum595.exponent
  root0 := Elkies28.K28Z025.datum595.root
  root1 := Elkies28.K28Z025.datum596.root
  root2 := Elkies28.K28Z025.datum597.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145839)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73012, by decide⟩ ⟨73013, by decide⟩ ⟨73014, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145839) = [(73012, 2), (73013, 2), (73014, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum595 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum596 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum597 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum595 (mem365 Elkies28.K28Z025.datum595 hm0) ⟨73012, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum596 (mem365 Elkies28.K28Z025.datum596 hm1) ⟨73013, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum597 (mem365 Elkies28.K28Z025.datum597 hm2) ⟨73014, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145839

namespace Row145840
local instance : Fact (Nat.Prime 924809) := ⟨Elkies28.K28Z025.datum599.prime⟩
noncomputable def split : SplitData 924809 where
  t0 := Elkies28.K28Z025.datum599.translatedRoot
  t1 := Elkies28.K28Z025.datum600.translatedRoot
  t2 := Elkies28.K28Z025.datum601.translatedRoot
  exponent := Elkies28.K28Z025.datum599.exponent
  root0 := Elkies28.K28Z025.datum599.root
  root1 := Elkies28.K28Z025.datum600.root
  root2 := Elkies28.K28Z025.datum601.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145840)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73016, by decide⟩ ⟨73017, by decide⟩ ⟨73018, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145840) = [(73016, 2), (73017, 2), (73018, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum599 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum600 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum601 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum599 (mem365 Elkies28.K28Z025.datum599 hm0) ⟨73016, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum600 (mem365 Elkies28.K28Z025.datum600 hm1) ⟨73017, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum601 (mem365 Elkies28.K28Z025.datum601 hm2) ⟨73018, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145840

namespace Row145841
local instance : Fact (Nat.Prime 924907) := ⟨Elkies28.K28Z025.datum605.prime⟩
noncomputable def split : SplitData 924907 where
  t0 := Elkies28.K28Z025.datum605.translatedRoot
  t1 := Elkies28.K28Z025.datum606.translatedRoot
  t2 := Elkies28.K28Z025.datum607.translatedRoot
  exponent := Elkies28.K28Z025.datum605.exponent
  root0 := Elkies28.K28Z025.datum605.root
  root1 := Elkies28.K28Z025.datum606.root
  root2 := Elkies28.K28Z025.datum607.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145841)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73022, by decide⟩ ⟨73023, by decide⟩ ⟨73024, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145841) = [(73022, 2), (73023, 2), (73024, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum605 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum606 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum607 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum605 (mem365 Elkies28.K28Z025.datum605 hm0) ⟨73022, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum606 (mem365 Elkies28.K28Z025.datum606 hm1) ⟨73023, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum607 (mem365 Elkies28.K28Z025.datum607 hm2) ⟨73024, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145841

namespace Row145842
local instance : Fact (Nat.Prime 925033) := ⟨Elkies28.K28Z025.datum610.prime⟩
noncomputable def split : SplitData 925033 where
  t0 := Elkies28.K28Z025.datum610.translatedRoot
  t1 := Elkies28.K28Z025.datum611.translatedRoot
  t2 := Elkies28.K28Z025.datum612.translatedRoot
  exponent := Elkies28.K28Z025.datum610.exponent
  root0 := Elkies28.K28Z025.datum610.root
  root1 := Elkies28.K28Z025.datum611.root
  root2 := Elkies28.K28Z025.datum612.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145842)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73027, by decide⟩ ⟨73028, by decide⟩ ⟨73029, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145842) = [(73027, 2), (73028, 2), (73029, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum610 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum611 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum612 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum610 (mem365 Elkies28.K28Z025.datum610 hm0) ⟨73027, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum611 (mem365 Elkies28.K28Z025.datum611 hm1) ⟨73028, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum612 (mem365 Elkies28.K28Z025.datum612 hm2) ⟨73029, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145842

namespace Row145843
local instance : Fact (Nat.Prime 925237) := ⟨Elkies28.K28Z025.datum622.prime⟩
noncomputable def split : SplitData 925237 where
  t0 := Elkies28.K28Z025.datum622.translatedRoot
  t1 := Elkies28.K28Z025.datum623.translatedRoot
  t2 := Elkies28.K28Z025.datum624.translatedRoot
  exponent := Elkies28.K28Z025.datum622.exponent
  root0 := Elkies28.K28Z025.datum622.root
  root1 := Elkies28.K28Z025.datum623.root
  root2 := Elkies28.K28Z025.datum624.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145843)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73039, by decide⟩ ⟨73040, by decide⟩ ⟨73041, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145843) = [(73039, 2), (73040, 2), (73041, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum622 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum623 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum624 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum622 (mem365 Elkies28.K28Z025.datum622 hm0) ⟨73039, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum623 (mem365 Elkies28.K28Z025.datum623 hm1) ⟨73040, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum624 (mem365 Elkies28.K28Z025.datum624 hm2) ⟨73041, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145843

namespace Row145844
local instance : Fact (Nat.Prime 925391) := ⟨Elkies28.K28Z025.datum631.prime⟩
noncomputable def split : SplitData 925391 where
  t0 := Elkies28.K28Z025.datum631.translatedRoot
  t1 := Elkies28.K28Z025.datum632.translatedRoot
  t2 := Elkies28.K28Z025.datum633.translatedRoot
  exponent := Elkies28.K28Z025.datum631.exponent
  root0 := Elkies28.K28Z025.datum631.root
  root1 := Elkies28.K28Z025.datum632.root
  root2 := Elkies28.K28Z025.datum633.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145844)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73048, by decide⟩ ⟨73049, by decide⟩ ⟨73050, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145844) = [(73048, 2), (73049, 2), (73050, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum631 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum632 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum633 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum631 (mem365 Elkies28.K28Z025.datum631 hm0) ⟨73048, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum632 (mem365 Elkies28.K28Z025.datum632 hm1) ⟨73049, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum633 (mem365 Elkies28.K28Z025.datum633 hm2) ⟨73050, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145844

namespace Row145845
local instance : Fact (Nat.Prime 925607) := ⟨Elkies28.K28Z025.datum644.prime⟩
noncomputable def split : SplitData 925607 where
  t0 := Elkies28.K28Z025.datum644.translatedRoot
  t1 := Elkies28.K28Z025.datum645.translatedRoot
  t2 := Elkies28.K28Z025.datum646.translatedRoot
  exponent := Elkies28.K28Z025.datum644.exponent
  root0 := Elkies28.K28Z025.datum644.root
  root1 := Elkies28.K28Z025.datum645.root
  root2 := Elkies28.K28Z025.datum646.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145845)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73061, by decide⟩ ⟨73062, by decide⟩ ⟨73063, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145845) = [(73061, 2), (73062, 2), (73063, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum644 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum645 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum646 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum644 (mem365 Elkies28.K28Z025.datum644 hm0) ⟨73061, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum645 (mem365 Elkies28.K28Z025.datum645 hm1) ⟨73062, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum646 (mem365 Elkies28.K28Z025.datum646 hm2) ⟨73063, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145845

namespace Row145846
local instance : Fact (Nat.Prime 925679) := ⟨Elkies28.K28Z025.datum652.prime⟩
noncomputable def split : SplitData 925679 where
  t0 := Elkies28.K28Z025.datum652.translatedRoot
  t1 := Elkies28.K28Z025.datum653.translatedRoot
  t2 := Elkies28.K28Z025.datum654.translatedRoot
  exponent := Elkies28.K28Z025.datum652.exponent
  root0 := Elkies28.K28Z025.datum652.root
  root1 := Elkies28.K28Z025.datum653.root
  root2 := Elkies28.K28Z025.datum654.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145846)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73069, by decide⟩ ⟨73070, by decide⟩ ⟨73071, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145846) = [(73069, 2), (73070, 2), (73071, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum652 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum653 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum654 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum652 (mem365 Elkies28.K28Z025.datum652 hm0) ⟨73069, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum653 (mem365 Elkies28.K28Z025.datum653 hm1) ⟨73070, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum654 (mem365 Elkies28.K28Z025.datum654 hm2) ⟨73071, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145846

namespace Row145847
local instance : Fact (Nat.Prime 925721) := ⟨Elkies28.K28Z025.datum655.prime⟩
noncomputable def split : SplitData 925721 where
  t0 := Elkies28.K28Z025.datum655.translatedRoot
  t1 := Elkies28.K28Z025.datum656.translatedRoot
  t2 := Elkies28.K28Z025.datum657.translatedRoot
  exponent := Elkies28.K28Z025.datum655.exponent
  root0 := Elkies28.K28Z025.datum655.root
  root1 := Elkies28.K28Z025.datum656.root
  root2 := Elkies28.K28Z025.datum657.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145847)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73072, by decide⟩ ⟨73073, by decide⟩ ⟨73074, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145847) = [(73072, 2), (73073, 2), (73074, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum655 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum656 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum657 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum655 (mem365 Elkies28.K28Z025.datum655 hm0) ⟨73072, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum656 (mem365 Elkies28.K28Z025.datum656 hm1) ⟨73073, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum657 (mem365 Elkies28.K28Z025.datum657 hm2) ⟨73074, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145847

def part000 : List (Fin 149155) := [rowFin 145748, rowFin 145749, rowFin 145750, rowFin 145751, rowFin 145752, rowFin 145753, rowFin 145754, rowFin 145755, rowFin 145756, rowFin 145757]

def part001 : List (Fin 149155) := [rowFin 145758, rowFin 145759, rowFin 145760, rowFin 145761, rowFin 145762, rowFin 145763, rowFin 145764, rowFin 145765, rowFin 145766, rowFin 145767]

def part002 : List (Fin 149155) := [rowFin 145768, rowFin 145769, rowFin 145770, rowFin 145771, rowFin 145772, rowFin 145773, rowFin 145774, rowFin 145775, rowFin 145776, rowFin 145777]

def part003 : List (Fin 149155) := [rowFin 145778, rowFin 145779, rowFin 145780, rowFin 145781, rowFin 145782, rowFin 145783, rowFin 145784, rowFin 145785, rowFin 145786, rowFin 145787]

def part004 : List (Fin 149155) := [rowFin 145788, rowFin 145789, rowFin 145790, rowFin 145791, rowFin 145792, rowFin 145793, rowFin 145794, rowFin 145795, rowFin 145796, rowFin 145797]

def part005 : List (Fin 149155) := [rowFin 145798, rowFin 145799, rowFin 145800, rowFin 145801, rowFin 145802, rowFin 145803, rowFin 145804, rowFin 145805, rowFin 145806, rowFin 145807]

def part006 : List (Fin 149155) := [rowFin 145808, rowFin 145809, rowFin 145810, rowFin 145811, rowFin 145812, rowFin 145813, rowFin 145814, rowFin 145815, rowFin 145816, rowFin 145817]

def part007 : List (Fin 149155) := [rowFin 145818, rowFin 145819, rowFin 145820, rowFin 145821, rowFin 145822, rowFin 145823, rowFin 145824, rowFin 145825, rowFin 145826, rowFin 145827]

def part008 : List (Fin 149155) := [rowFin 145828, rowFin 145829, rowFin 145830, rowFin 145831, rowFin 145832, rowFin 145833, rowFin 145834, rowFin 145835, rowFin 145836, rowFin 145837]

def part009 : List (Fin 149155) := [rowFin 145838, rowFin 145839, rowFin 145840, rowFin 145841, rowFin 145842, rowFin 145843, rowFin 145844, rowFin 145845, rowFin 145846, rowFin 145847]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145748.done (And.intro Row145749.done (And.intro Row145750.done (And.intro Row145751.done (And.intro Row145752.done (And.intro Row145753.done (And.intro Row145754.done (And.intro Row145755.done (And.intro Row145756.done (Row145757.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145758.done (And.intro Row145759.done (And.intro Row145760.done (And.intro Row145761.done (And.intro Row145762.done (And.intro Row145763.done (And.intro Row145764.done (And.intro Row145765.done (And.intro Row145766.done (Row145767.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145768.done (And.intro Row145769.done (And.intro Row145770.done (And.intro Row145771.done (And.intro Row145772.done (And.intro Row145773.done (And.intro Row145774.done (And.intro Row145775.done (And.intro Row145776.done (Row145777.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145778.done (And.intro Row145779.done (And.intro Row145780.done (And.intro Row145781.done (And.intro Row145782.done (And.intro Row145783.done (And.intro Row145784.done (And.intro Row145785.done (And.intro Row145786.done (Row145787.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145788.done (And.intro Row145789.done (And.intro Row145790.done (And.intro Row145791.done (And.intro Row145792.done (And.intro Row145793.done (And.intro Row145794.done (And.intro Row145795.done (And.intro Row145796.done (Row145797.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145798.done (And.intro Row145799.done (And.intro Row145800.done (And.intro Row145801.done (And.intro Row145802.done (And.intro Row145803.done (And.intro Row145804.done (And.intro Row145805.done (And.intro Row145806.done (Row145807.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145808.done (And.intro Row145809.done (And.intro Row145810.done (And.intro Row145811.done (And.intro Row145812.done (And.intro Row145813.done (And.intro Row145814.done (And.intro Row145815.done (And.intro Row145816.done (Row145817.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145818.done (And.intro Row145819.done (And.intro Row145820.done (And.intro Row145821.done (And.intro Row145822.done (And.intro Row145823.done (And.intro Row145824.done (And.intro Row145825.done (And.intro Row145826.done (Row145827.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145828.done (And.intro Row145829.done (And.intro Row145830.done (And.intro Row145831.done (And.intro Row145832.done (And.intro Row145833.done (And.intro Row145834.done (And.intro Row145835.done (And.intro Row145836.done (Row145837.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145838.done (And.intro Row145839.done (And.intro Row145840.done (And.intro Row145841.done (And.intro Row145842.done (And.intro Row145843.done (And.intro Row145844.done (And.intro Row145845.done (And.intro Row145846.done (Row145847.done)))))))))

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
end Elkies28.ScalarShards.G122
