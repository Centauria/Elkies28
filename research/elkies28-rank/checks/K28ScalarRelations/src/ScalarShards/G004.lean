import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28R011
import roots.K28R012
import roots.K28R013
import roots.K28R014
import roots.K28R015

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G004
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem012 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C012.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N001.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))))

private lemma mem013 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C013.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N001.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))))

private lemma mem014 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C014.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N001.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr h)))))))))))))))))))

private lemma mem015 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C015.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N001.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr h))))))))))))))))))

namespace Row134045
local instance : Fact (Nat.Prime 21521) := ⟨Elkies28.K28R011.datum196.prime⟩
noncomputable def split : SplitData 21521 where
  t0 := Elkies28.K28R011.datum196.translatedRoot
  t1 := Elkies28.K28R011.datum197.translatedRoot
  t2 := Elkies28.K28R011.datum198.translatedRoot
  exponent := Elkies28.K28R011.datum196.exponent
  root0 := Elkies28.K28R011.datum196.root
  root1 := Elkies28.K28R011.datum197.root
  root2 := Elkies28.K28R011.datum198.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134045)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2411, by decide⟩ ⟨2412, by decide⟩ ⟨2413, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134045) = [(2411, 2), (2412, 2), (2413, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum196 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum197 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum198 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R011.datum196 (mem012 Elkies28.K28R011.datum196 hm0) ⟨2411, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R011.datum197 (mem012 Elkies28.K28R011.datum197 hm1) ⟨2412, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R011.datum198 (mem012 Elkies28.K28R011.datum198 hm2) ⟨2413, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134045

namespace Row134046
local instance : Fact (Nat.Prime 21577) := ⟨Elkies28.K28R012.datum004.prime⟩
noncomputable def split : SplitData 21577 where
  t0 := Elkies28.K28R012.datum004.translatedRoot
  t1 := Elkies28.K28R012.datum005.translatedRoot
  t2 := Elkies28.K28R012.datum006.translatedRoot
  exponent := Elkies28.K28R012.datum004.exponent
  root0 := Elkies28.K28R012.datum004.root
  root1 := Elkies28.K28R012.datum005.root
  root2 := Elkies28.K28R012.datum006.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134046)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2419, by decide⟩ ⟨2420, by decide⟩ ⟨2421, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134046) = [(2419, 2), (2420, 2), (2421, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum004 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum005 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum006 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R012.datum004 (mem012 Elkies28.K28R012.datum004 hm0) ⟨2419, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R012.datum005 (mem012 Elkies28.K28R012.datum005 hm1) ⟨2420, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R012.datum006 (mem012 Elkies28.K28R012.datum006 hm2) ⟨2421, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134046

namespace Row134047
local instance : Fact (Nat.Prime 21601) := ⟨Elkies28.K28R012.datum009.prime⟩
noncomputable def split : SplitData 21601 where
  t0 := Elkies28.K28R012.datum009.translatedRoot
  t1 := Elkies28.K28R012.datum010.translatedRoot
  t2 := Elkies28.K28R012.datum011.translatedRoot
  exponent := Elkies28.K28R012.datum009.exponent
  root0 := Elkies28.K28R012.datum009.root
  root1 := Elkies28.K28R012.datum010.root
  root2 := Elkies28.K28R012.datum011.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134047)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2424, by decide⟩ ⟨2425, by decide⟩ ⟨2426, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134047) = [(2424, 2), (2425, 2), (2426, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum009 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum010 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum011 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R012.datum009 (mem012 Elkies28.K28R012.datum009 hm0) ⟨2424, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R012.datum010 (mem012 Elkies28.K28R012.datum010 hm1) ⟨2425, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R012.datum011 (mem012 Elkies28.K28R012.datum011 hm2) ⟨2426, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134047

namespace Row134048
local instance : Fact (Nat.Prime 21739) := ⟨Elkies28.K28R012.datum018.prime⟩
noncomputable def split : SplitData 21739 where
  t0 := Elkies28.K28R012.datum018.translatedRoot
  t1 := Elkies28.K28R012.datum019.translatedRoot
  t2 := Elkies28.K28R012.datum020.translatedRoot
  exponent := Elkies28.K28R012.datum018.exponent
  root0 := Elkies28.K28R012.datum018.root
  root1 := Elkies28.K28R012.datum019.root
  root2 := Elkies28.K28R012.datum020.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134048)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2433, by decide⟩ ⟨2434, by decide⟩ ⟨2435, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134048) = [(2433, 2), (2434, 2), (2435, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum018 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum019 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum020 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R012.datum018 (mem012 Elkies28.K28R012.datum018 hm0) ⟨2433, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R012.datum019 (mem012 Elkies28.K28R012.datum019 hm1) ⟨2434, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R012.datum020 (mem012 Elkies28.K28R012.datum020 hm2) ⟨2435, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134048

namespace Row134049
local instance : Fact (Nat.Prime 21863) := ⟨Elkies28.K28R012.datum027.prime⟩
noncomputable def split : SplitData 21863 where
  t0 := Elkies28.K28R012.datum027.translatedRoot
  t1 := Elkies28.K28R012.datum028.translatedRoot
  t2 := Elkies28.K28R012.datum029.translatedRoot
  exponent := Elkies28.K28R012.datum027.exponent
  root0 := Elkies28.K28R012.datum027.root
  root1 := Elkies28.K28R012.datum028.root
  root2 := Elkies28.K28R012.datum029.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134049)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2442, by decide⟩ ⟨2443, by decide⟩ ⟨2444, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134049) = [(2442, 2), (2443, 2), (2444, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum027 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum028 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum029 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R012.datum027 (mem012 Elkies28.K28R012.datum027 hm0) ⟨2442, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R012.datum028 (mem012 Elkies28.K28R012.datum028 hm1) ⟨2443, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R012.datum029 (mem012 Elkies28.K28R012.datum029 hm2) ⟨2444, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134049

namespace Row134050
local instance : Fact (Nat.Prime 21911) := ⟨Elkies28.K28R012.datum032.prime⟩
noncomputable def split : SplitData 21911 where
  t0 := Elkies28.K28R012.datum032.translatedRoot
  t1 := Elkies28.K28R012.datum033.translatedRoot
  t2 := Elkies28.K28R012.datum034.translatedRoot
  exponent := Elkies28.K28R012.datum032.exponent
  root0 := Elkies28.K28R012.datum032.root
  root1 := Elkies28.K28R012.datum033.root
  root2 := Elkies28.K28R012.datum034.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134050)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2447, by decide⟩ ⟨2448, by decide⟩ ⟨2449, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134050) = [(2447, 2), (2448, 2), (2449, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum032 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum033 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum034 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R012.datum032 (mem012 Elkies28.K28R012.datum032 hm0) ⟨2447, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R012.datum033 (mem012 Elkies28.K28R012.datum033 hm1) ⟨2448, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R012.datum034 (mem012 Elkies28.K28R012.datum034 hm2) ⟨2449, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134050

namespace Row134051
local instance : Fact (Nat.Prime 21961) := ⟨Elkies28.K28R012.datum037.prime⟩
noncomputable def split : SplitData 21961 where
  t0 := Elkies28.K28R012.datum037.translatedRoot
  t1 := Elkies28.K28R012.datum038.translatedRoot
  t2 := Elkies28.K28R012.datum039.translatedRoot
  exponent := Elkies28.K28R012.datum037.exponent
  root0 := Elkies28.K28R012.datum037.root
  root1 := Elkies28.K28R012.datum038.root
  root2 := Elkies28.K28R012.datum039.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134051)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2452, by decide⟩ ⟨2453, by decide⟩ ⟨2454, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134051) = [(2452, 2), (2453, 2), (2454, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum037 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum038 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum039 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R012.datum037 (mem012 Elkies28.K28R012.datum037 hm0) ⟨2452, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R012.datum038 (mem012 Elkies28.K28R012.datum038 hm1) ⟨2453, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R012.datum039 (mem012 Elkies28.K28R012.datum039 hm2) ⟨2454, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134051

namespace Row134052
local instance : Fact (Nat.Prime 22037) := ⟨Elkies28.K28R012.datum044.prime⟩
noncomputable def split : SplitData 22037 where
  t0 := Elkies28.K28R012.datum044.translatedRoot
  t1 := Elkies28.K28R012.datum045.translatedRoot
  t2 := Elkies28.K28R012.datum046.translatedRoot
  exponent := Elkies28.K28R012.datum044.exponent
  root0 := Elkies28.K28R012.datum044.root
  root1 := Elkies28.K28R012.datum045.root
  root2 := Elkies28.K28R012.datum046.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134052)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2459, by decide⟩ ⟨2460, by decide⟩ ⟨2461, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134052) = [(2459, 2), (2460, 2), (2461, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum044 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum045 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum046 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R012.datum044 (mem012 Elkies28.K28R012.datum044 hm0) ⟨2459, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R012.datum045 (mem012 Elkies28.K28R012.datum045 hm1) ⟨2460, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R012.datum046 (mem012 Elkies28.K28R012.datum046 hm2) ⟨2461, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134052

namespace Row134053
local instance : Fact (Nat.Prime 22039) := ⟨Elkies28.K28R012.datum047.prime⟩
noncomputable def split : SplitData 22039 where
  t0 := Elkies28.K28R012.datum047.translatedRoot
  t1 := Elkies28.K28R012.datum048.translatedRoot
  t2 := Elkies28.K28R012.datum049.translatedRoot
  exponent := Elkies28.K28R012.datum047.exponent
  root0 := Elkies28.K28R012.datum047.root
  root1 := Elkies28.K28R012.datum048.root
  root2 := Elkies28.K28R012.datum049.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134053)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2462, by decide⟩ ⟨2463, by decide⟩ ⟨2464, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134053) = [(2462, 2), (2463, 2), (2464, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum047 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum048 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum049 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R012.datum047 (mem012 Elkies28.K28R012.datum047 hm0) ⟨2462, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R012.datum048 (mem012 Elkies28.K28R012.datum048 hm1) ⟨2463, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R012.datum049 (mem012 Elkies28.K28R012.datum049 hm2) ⟨2464, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134053

namespace Row134054
local instance : Fact (Nat.Prime 22063) := ⟨Elkies28.K28R012.datum051.prime⟩
noncomputable def split : SplitData 22063 where
  t0 := Elkies28.K28R012.datum051.translatedRoot
  t1 := Elkies28.K28R012.datum052.translatedRoot
  t2 := Elkies28.K28R012.datum053.translatedRoot
  exponent := Elkies28.K28R012.datum051.exponent
  root0 := Elkies28.K28R012.datum051.root
  root1 := Elkies28.K28R012.datum052.root
  root2 := Elkies28.K28R012.datum053.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134054)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2466, by decide⟩ ⟨2467, by decide⟩ ⟨2468, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134054) = [(2466, 2), (2467, 2), (2468, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum051 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum052 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum053 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R012.datum051 (mem012 Elkies28.K28R012.datum051 hm0) ⟨2466, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R012.datum052 (mem012 Elkies28.K28R012.datum052 hm1) ⟨2467, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R012.datum053 (mem012 Elkies28.K28R012.datum053 hm2) ⟨2468, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134054

namespace Row134055
local instance : Fact (Nat.Prime 22147) := ⟨Elkies28.K28R012.datum059.prime⟩
noncomputable def split : SplitData 22147 where
  t0 := Elkies28.K28R012.datum059.translatedRoot
  t1 := Elkies28.K28R012.datum060.translatedRoot
  t2 := Elkies28.K28R012.datum061.translatedRoot
  exponent := Elkies28.K28R012.datum059.exponent
  root0 := Elkies28.K28R012.datum059.root
  root1 := Elkies28.K28R012.datum060.root
  root2 := Elkies28.K28R012.datum061.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134055)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2474, by decide⟩ ⟨2475, by decide⟩ ⟨2476, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134055) = [(2474, 2), (2475, 2), (2476, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum059 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum060 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum061 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R012.datum059 (mem012 Elkies28.K28R012.datum059 hm0) ⟨2474, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R012.datum060 (mem012 Elkies28.K28R012.datum060 hm1) ⟨2475, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R012.datum061 (mem012 Elkies28.K28R012.datum061 hm2) ⟨2476, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134055

namespace Row134056
local instance : Fact (Nat.Prime 22159) := ⟨Elkies28.K28R012.datum064.prime⟩
noncomputable def split : SplitData 22159 where
  t0 := Elkies28.K28R012.datum064.translatedRoot
  t1 := Elkies28.K28R012.datum065.translatedRoot
  t2 := Elkies28.K28R012.datum066.translatedRoot
  exponent := Elkies28.K28R012.datum064.exponent
  root0 := Elkies28.K28R012.datum064.root
  root1 := Elkies28.K28R012.datum065.root
  root2 := Elkies28.K28R012.datum066.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134056)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2479, by decide⟩ ⟨2480, by decide⟩ ⟨2481, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134056) = [(2479, 2), (2480, 2), (2481, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum064 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum065 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum066 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R012.datum064 (mem012 Elkies28.K28R012.datum064 hm0) ⟨2479, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R012.datum065 (mem012 Elkies28.K28R012.datum065 hm1) ⟨2480, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R012.datum066 (mem012 Elkies28.K28R012.datum066 hm2) ⟨2481, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134056

namespace Row134057
local instance : Fact (Nat.Prime 22279) := ⟨Elkies28.K28R012.datum070.prime⟩
noncomputable def split : SplitData 22279 where
  t0 := Elkies28.K28R012.datum070.translatedRoot
  t1 := Elkies28.K28R012.datum071.translatedRoot
  t2 := Elkies28.K28R012.datum072.translatedRoot
  exponent := Elkies28.K28R012.datum070.exponent
  root0 := Elkies28.K28R012.datum070.root
  root1 := Elkies28.K28R012.datum071.root
  root2 := Elkies28.K28R012.datum072.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134057)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2485, by decide⟩ ⟨2486, by decide⟩ ⟨2487, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134057) = [(2485, 2), (2486, 2), (2487, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum070 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum071 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum072 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R012.datum070 (mem012 Elkies28.K28R012.datum070 hm0) ⟨2485, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R012.datum071 (mem012 Elkies28.K28R012.datum071 hm1) ⟨2486, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R012.datum072 (mem012 Elkies28.K28R012.datum072 hm2) ⟨2487, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134057

namespace Row134058
local instance : Fact (Nat.Prime 22291) := ⟨Elkies28.K28R012.datum074.prime⟩
noncomputable def split : SplitData 22291 where
  t0 := Elkies28.K28R012.datum074.translatedRoot
  t1 := Elkies28.K28R012.datum075.translatedRoot
  t2 := Elkies28.K28R012.datum076.translatedRoot
  exponent := Elkies28.K28R012.datum074.exponent
  root0 := Elkies28.K28R012.datum074.root
  root1 := Elkies28.K28R012.datum075.root
  root2 := Elkies28.K28R012.datum076.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134058)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2489, by decide⟩ ⟨2490, by decide⟩ ⟨2491, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134058) = [(2489, 2), (2490, 2), (2491, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum074 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum075 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum076 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R012.datum074 (mem012 Elkies28.K28R012.datum074 hm0) ⟨2489, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R012.datum075 (mem012 Elkies28.K28R012.datum075 hm1) ⟨2490, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R012.datum076 (mem012 Elkies28.K28R012.datum076 hm2) ⟨2491, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134058

namespace Row134059
local instance : Fact (Nat.Prime 22307) := ⟨Elkies28.K28R012.datum077.prime⟩
noncomputable def split : SplitData 22307 where
  t0 := Elkies28.K28R012.datum077.translatedRoot
  t1 := Elkies28.K28R012.datum078.translatedRoot
  t2 := Elkies28.K28R012.datum079.translatedRoot
  exponent := Elkies28.K28R012.datum077.exponent
  root0 := Elkies28.K28R012.datum077.root
  root1 := Elkies28.K28R012.datum078.root
  root2 := Elkies28.K28R012.datum079.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134059)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2492, by decide⟩ ⟨2493, by decide⟩ ⟨2494, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134059) = [(2492, 2), (2493, 2), (2494, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum077 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum078 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum079 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R012.datum077 (mem012 Elkies28.K28R012.datum077 hm0) ⟨2492, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R012.datum078 (mem012 Elkies28.K28R012.datum078 hm1) ⟨2493, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R012.datum079 (mem012 Elkies28.K28R012.datum079 hm2) ⟨2494, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134059

namespace Row134060
local instance : Fact (Nat.Prime 22367) := ⟨Elkies28.K28R012.datum082.prime⟩
noncomputable def split : SplitData 22367 where
  t0 := Elkies28.K28R012.datum082.translatedRoot
  t1 := Elkies28.K28R012.datum083.translatedRoot
  t2 := Elkies28.K28R012.datum084.translatedRoot
  exponent := Elkies28.K28R012.datum082.exponent
  root0 := Elkies28.K28R012.datum082.root
  root1 := Elkies28.K28R012.datum083.root
  root2 := Elkies28.K28R012.datum084.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134060)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2497, by decide⟩ ⟨2498, by decide⟩ ⟨2499, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134060) = [(2497, 2), (2498, 2), (2499, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum082 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum083 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum084 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R012.datum082 (mem012 Elkies28.K28R012.datum082 hm0) ⟨2497, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R012.datum083 (mem012 Elkies28.K28R012.datum083 hm1) ⟨2498, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R012.datum084 (mem012 Elkies28.K28R012.datum084 hm2) ⟨2499, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134060

namespace Row134061
local instance : Fact (Nat.Prime 22391) := ⟨Elkies28.K28R012.datum086.prime⟩
noncomputable def split : SplitData 22391 where
  t0 := Elkies28.K28R012.datum086.translatedRoot
  t1 := Elkies28.K28R012.datum087.translatedRoot
  t2 := Elkies28.K28R012.datum088.translatedRoot
  exponent := Elkies28.K28R012.datum086.exponent
  root0 := Elkies28.K28R012.datum086.root
  root1 := Elkies28.K28R012.datum087.root
  root2 := Elkies28.K28R012.datum088.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134061)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2501, by decide⟩ ⟨2502, by decide⟩ ⟨2503, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134061) = [(2501, 2), (2502, 2), (2503, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum086 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum087 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum088 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R012.datum086 (mem012 Elkies28.K28R012.datum086 hm0) ⟨2501, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R012.datum087 (mem012 Elkies28.K28R012.datum087 hm1) ⟨2502, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R012.datum088 (mem012 Elkies28.K28R012.datum088 hm2) ⟨2503, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134061

namespace Row134062
local instance : Fact (Nat.Prime 22409) := ⟨Elkies28.K28R012.datum090.prime⟩
noncomputable def split : SplitData 22409 where
  t0 := Elkies28.K28R012.datum090.translatedRoot
  t1 := Elkies28.K28R012.datum091.translatedRoot
  t2 := Elkies28.K28R012.datum092.translatedRoot
  exponent := Elkies28.K28R012.datum090.exponent
  root0 := Elkies28.K28R012.datum090.root
  root1 := Elkies28.K28R012.datum091.root
  root2 := Elkies28.K28R012.datum092.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134062)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2505, by decide⟩ ⟨2506, by decide⟩ ⟨2507, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134062) = [(2505, 2), (2506, 2), (2507, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum090 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum091 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum092 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R012.datum090 (mem012 Elkies28.K28R012.datum090 hm0) ⟨2505, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R012.datum091 (mem012 Elkies28.K28R012.datum091 hm1) ⟨2506, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R012.datum092 (mem012 Elkies28.K28R012.datum092 hm2) ⟨2507, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134062

namespace Row134063
local instance : Fact (Nat.Prime 22501) := ⟨Elkies28.K28R012.datum098.prime⟩
noncomputable def split : SplitData 22501 where
  t0 := Elkies28.K28R012.datum098.translatedRoot
  t1 := Elkies28.K28R012.datum099.translatedRoot
  t2 := Elkies28.K28R012.datum100.translatedRoot
  exponent := Elkies28.K28R012.datum098.exponent
  root0 := Elkies28.K28R012.datum098.root
  root1 := Elkies28.K28R012.datum099.root
  root2 := Elkies28.K28R012.datum100.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134063)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2513, by decide⟩ ⟨2514, by decide⟩ ⟨2515, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134063) = [(2513, 2), (2514, 2), (2515, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum098 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum099 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum100 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R012.datum098 (mem012 Elkies28.K28R012.datum098 hm0) ⟨2513, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R012.datum099 (mem012 Elkies28.K28R012.datum099 hm1) ⟨2514, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R012.datum100 (mem012 Elkies28.K28R012.datum100 hm2) ⟨2515, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134063

namespace Row134064
local instance : Fact (Nat.Prime 22543) := ⟨Elkies28.K28R012.datum103.prime⟩
noncomputable def split : SplitData 22543 where
  t0 := Elkies28.K28R012.datum103.translatedRoot
  t1 := Elkies28.K28R012.datum104.translatedRoot
  t2 := Elkies28.K28R012.datum105.translatedRoot
  exponent := Elkies28.K28R012.datum103.exponent
  root0 := Elkies28.K28R012.datum103.root
  root1 := Elkies28.K28R012.datum104.root
  root2 := Elkies28.K28R012.datum105.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134064)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2518, by decide⟩ ⟨2519, by decide⟩ ⟨2520, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134064) = [(2518, 2), (2519, 2), (2520, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum103 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum104 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum105 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R012.datum103 (mem012 Elkies28.K28R012.datum103 hm0) ⟨2518, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R012.datum104 (mem012 Elkies28.K28R012.datum104 hm1) ⟨2519, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R012.datum105 (mem012 Elkies28.K28R012.datum105 hm2) ⟨2520, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134064

namespace Row134065
local instance : Fact (Nat.Prime 22549) := ⟨Elkies28.K28R012.datum106.prime⟩
noncomputable def split : SplitData 22549 where
  t0 := Elkies28.K28R012.datum106.translatedRoot
  t1 := Elkies28.K28R012.datum107.translatedRoot
  t2 := Elkies28.K28R012.datum108.translatedRoot
  exponent := Elkies28.K28R012.datum106.exponent
  root0 := Elkies28.K28R012.datum106.root
  root1 := Elkies28.K28R012.datum107.root
  root2 := Elkies28.K28R012.datum108.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134065)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2521, by decide⟩ ⟨2522, by decide⟩ ⟨2523, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134065) = [(2521, 2), (2522, 2), (2523, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum106 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum107 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum108 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R012.datum106 (mem012 Elkies28.K28R012.datum106 hm0) ⟨2521, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R012.datum107 (mem012 Elkies28.K28R012.datum107 hm1) ⟨2522, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R012.datum108 (mem012 Elkies28.K28R012.datum108 hm2) ⟨2523, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134065

namespace Row134066
local instance : Fact (Nat.Prime 22571) := ⟨Elkies28.K28R012.datum110.prime⟩
noncomputable def split : SplitData 22571 where
  t0 := Elkies28.K28R012.datum110.translatedRoot
  t1 := Elkies28.K28R012.datum111.translatedRoot
  t2 := Elkies28.K28R012.datum112.translatedRoot
  exponent := Elkies28.K28R012.datum110.exponent
  root0 := Elkies28.K28R012.datum110.root
  root1 := Elkies28.K28R012.datum111.root
  root2 := Elkies28.K28R012.datum112.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134066)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2525, by decide⟩ ⟨2526, by decide⟩ ⟨2527, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134066) = [(2525, 2), (2526, 2), (2527, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum110 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum111 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum112 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R012.datum110 (mem012 Elkies28.K28R012.datum110 hm0) ⟨2525, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R012.datum111 (mem012 Elkies28.K28R012.datum111 hm1) ⟨2526, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R012.datum112 (mem012 Elkies28.K28R012.datum112 hm2) ⟨2527, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134066

namespace Row134067
local instance : Fact (Nat.Prime 22699) := ⟨Elkies28.K28R012.datum120.prime⟩
noncomputable def split : SplitData 22699 where
  t0 := Elkies28.K28R012.datum120.translatedRoot
  t1 := Elkies28.K28R012.datum121.translatedRoot
  t2 := Elkies28.K28R012.datum122.translatedRoot
  exponent := Elkies28.K28R012.datum120.exponent
  root0 := Elkies28.K28R012.datum120.root
  root1 := Elkies28.K28R012.datum121.root
  root2 := Elkies28.K28R012.datum122.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134067)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2535, by decide⟩ ⟨2536, by decide⟩ ⟨2537, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134067) = [(2535, 2), (2536, 2), (2537, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum120 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum121 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum122 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R012.datum120 (mem012 Elkies28.K28R012.datum120 hm0) ⟨2535, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R012.datum121 (mem012 Elkies28.K28R012.datum121 hm1) ⟨2536, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R012.datum122 (mem012 Elkies28.K28R012.datum122 hm2) ⟨2537, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134067

namespace Row134068
local instance : Fact (Nat.Prime 22721) := ⟨Elkies28.K28R012.datum124.prime⟩
noncomputable def split : SplitData 22721 where
  t0 := Elkies28.K28R012.datum124.translatedRoot
  t1 := Elkies28.K28R012.datum125.translatedRoot
  t2 := Elkies28.K28R012.datum126.translatedRoot
  exponent := Elkies28.K28R012.datum124.exponent
  root0 := Elkies28.K28R012.datum124.root
  root1 := Elkies28.K28R012.datum125.root
  root2 := Elkies28.K28R012.datum126.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134068)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2539, by decide⟩ ⟨2540, by decide⟩ ⟨2541, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134068) = [(2539, 2), (2540, 2), (2541, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum124 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum125 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum126 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R012.datum124 (mem012 Elkies28.K28R012.datum124 hm0) ⟨2539, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R012.datum125 (mem012 Elkies28.K28R012.datum125 hm1) ⟨2540, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R012.datum126 (mem012 Elkies28.K28R012.datum126 hm2) ⟨2541, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134068

namespace Row134069
local instance : Fact (Nat.Prime 22861) := ⟨Elkies28.K28R012.datum134.prime⟩
noncomputable def split : SplitData 22861 where
  t0 := Elkies28.K28R012.datum134.translatedRoot
  t1 := Elkies28.K28R012.datum135.translatedRoot
  t2 := Elkies28.K28R012.datum136.translatedRoot
  exponent := Elkies28.K28R012.datum134.exponent
  root0 := Elkies28.K28R012.datum134.root
  root1 := Elkies28.K28R012.datum135.root
  root2 := Elkies28.K28R012.datum136.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134069)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2549, by decide⟩ ⟨2550, by decide⟩ ⟨2551, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134069) = [(2549, 2), (2550, 2), (2551, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum134 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum135 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum136 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R012.datum134 (mem012 Elkies28.K28R012.datum134 hm0) ⟨2549, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R012.datum135 (mem012 Elkies28.K28R012.datum135 hm1) ⟨2550, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R012.datum136 (mem012 Elkies28.K28R012.datum136 hm2) ⟨2551, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134069

namespace Row134070
local instance : Fact (Nat.Prime 22877) := ⟨Elkies28.K28R012.datum138.prime⟩
noncomputable def split : SplitData 22877 where
  t0 := Elkies28.K28R012.datum138.translatedRoot
  t1 := Elkies28.K28R012.datum139.translatedRoot
  t2 := Elkies28.K28R012.datum140.translatedRoot
  exponent := Elkies28.K28R012.datum138.exponent
  root0 := Elkies28.K28R012.datum138.root
  root1 := Elkies28.K28R012.datum139.root
  root2 := Elkies28.K28R012.datum140.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134070)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2553, by decide⟩ ⟨2554, by decide⟩ ⟨2555, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134070) = [(2553, 2), (2554, 2), (2555, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum138 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum139 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum140 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R012.datum138 (mem012 Elkies28.K28R012.datum138 hm0) ⟨2553, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R012.datum139 (mem012 Elkies28.K28R012.datum139 hm1) ⟨2554, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R012.datum140 (mem012 Elkies28.K28R012.datum140 hm2) ⟨2555, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134070

namespace Row134071
local instance : Fact (Nat.Prime 22921) := ⟨Elkies28.K28R012.datum143.prime⟩
noncomputable def split : SplitData 22921 where
  t0 := Elkies28.K28R012.datum143.translatedRoot
  t1 := Elkies28.K28R012.datum144.translatedRoot
  t2 := Elkies28.K28R012.datum145.translatedRoot
  exponent := Elkies28.K28R012.datum143.exponent
  root0 := Elkies28.K28R012.datum143.root
  root1 := Elkies28.K28R012.datum144.root
  root2 := Elkies28.K28R012.datum145.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134071)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2558, by decide⟩ ⟨2559, by decide⟩ ⟨2560, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134071) = [(2558, 2), (2559, 2), (2560, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum143 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum144 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum145 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R012.datum143 (mem012 Elkies28.K28R012.datum143 hm0) ⟨2558, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R012.datum144 (mem012 Elkies28.K28R012.datum144 hm1) ⟨2559, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R012.datum145 (mem012 Elkies28.K28R012.datum145 hm2) ⟨2560, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134071

namespace Row134072
local instance : Fact (Nat.Prime 22963) := ⟨Elkies28.K28R012.datum148.prime⟩
noncomputable def split : SplitData 22963 where
  t0 := Elkies28.K28R012.datum148.translatedRoot
  t1 := Elkies28.K28R012.datum149.translatedRoot
  t2 := Elkies28.K28R012.datum150.translatedRoot
  exponent := Elkies28.K28R012.datum148.exponent
  root0 := Elkies28.K28R012.datum148.root
  root1 := Elkies28.K28R012.datum149.root
  root2 := Elkies28.K28R012.datum150.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134072)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2563, by decide⟩ ⟨2564, by decide⟩ ⟨2565, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134072) = [(2563, 2), (2564, 2), (2565, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum148 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum149 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum150 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R012.datum148 (mem012 Elkies28.K28R012.datum148 hm0) ⟨2563, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R012.datum149 (mem012 Elkies28.K28R012.datum149 hm1) ⟨2564, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R012.datum150 (mem012 Elkies28.K28R012.datum150 hm2) ⟨2565, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134072

namespace Row134073
local instance : Fact (Nat.Prime 23063) := ⟨Elkies28.K28R012.datum158.prime⟩
noncomputable def split : SplitData 23063 where
  t0 := Elkies28.K28R012.datum158.translatedRoot
  t1 := Elkies28.K28R012.datum159.translatedRoot
  t2 := Elkies28.K28R012.datum160.translatedRoot
  exponent := Elkies28.K28R012.datum158.exponent
  root0 := Elkies28.K28R012.datum158.root
  root1 := Elkies28.K28R012.datum159.root
  root2 := Elkies28.K28R012.datum160.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134073)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2573, by decide⟩ ⟨2574, by decide⟩ ⟨2575, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134073) = [(2573, 2), (2574, 2), (2575, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum158 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum159 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum160 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R012.datum158 (mem012 Elkies28.K28R012.datum158 hm0) ⟨2573, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R012.datum159 (mem012 Elkies28.K28R012.datum159 hm1) ⟨2574, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R012.datum160 (mem012 Elkies28.K28R012.datum160 hm2) ⟨2575, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134073

namespace Row134074
local instance : Fact (Nat.Prime 23143) := ⟨Elkies28.K28R012.datum166.prime⟩
noncomputable def split : SplitData 23143 where
  t0 := Elkies28.K28R012.datum166.translatedRoot
  t1 := Elkies28.K28R012.datum167.translatedRoot
  t2 := Elkies28.K28R012.datum168.translatedRoot
  exponent := Elkies28.K28R012.datum166.exponent
  root0 := Elkies28.K28R012.datum166.root
  root1 := Elkies28.K28R012.datum167.root
  root2 := Elkies28.K28R012.datum168.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134074)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2581, by decide⟩ ⟨2582, by decide⟩ ⟨2583, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134074) = [(2581, 2), (2582, 2), (2583, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum166 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum167 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum168 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R012.datum166 (mem012 Elkies28.K28R012.datum166 hm0) ⟨2581, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R012.datum167 (mem012 Elkies28.K28R012.datum167 hm1) ⟨2582, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R012.datum168 (mem012 Elkies28.K28R012.datum168 hm2) ⟨2583, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134074

namespace Row134075
local instance : Fact (Nat.Prime 23173) := ⟨Elkies28.K28R012.datum170.prime⟩
noncomputable def split : SplitData 23173 where
  t0 := Elkies28.K28R012.datum170.translatedRoot
  t1 := Elkies28.K28R012.datum171.translatedRoot
  t2 := Elkies28.K28R012.datum172.translatedRoot
  exponent := Elkies28.K28R012.datum170.exponent
  root0 := Elkies28.K28R012.datum170.root
  root1 := Elkies28.K28R012.datum171.root
  root2 := Elkies28.K28R012.datum172.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134075)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2585, by decide⟩ ⟨2586, by decide⟩ ⟨2587, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134075) = [(2585, 2), (2586, 2), (2587, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum170 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum171 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum172 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R012.datum170 (mem012 Elkies28.K28R012.datum170 hm0) ⟨2585, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R012.datum171 (mem012 Elkies28.K28R012.datum171 hm1) ⟨2586, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R012.datum172 (mem012 Elkies28.K28R012.datum172 hm2) ⟨2587, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134075

namespace Row134076
local instance : Fact (Nat.Prime 23197) := ⟨Elkies28.K28R012.datum174.prime⟩
noncomputable def split : SplitData 23197 where
  t0 := Elkies28.K28R012.datum174.translatedRoot
  t1 := Elkies28.K28R012.datum175.translatedRoot
  t2 := Elkies28.K28R012.datum176.translatedRoot
  exponent := Elkies28.K28R012.datum174.exponent
  root0 := Elkies28.K28R012.datum174.root
  root1 := Elkies28.K28R012.datum175.root
  root2 := Elkies28.K28R012.datum176.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134076)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2589, by decide⟩ ⟨2590, by decide⟩ ⟨2591, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134076) = [(2589, 2), (2590, 2), (2591, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum174 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum175 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum176 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R012.datum174 (mem012 Elkies28.K28R012.datum174 hm0) ⟨2589, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R012.datum175 (mem012 Elkies28.K28R012.datum175 hm1) ⟨2590, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R012.datum176 (mem012 Elkies28.K28R012.datum176 hm2) ⟨2591, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134076

namespace Row134077
local instance : Fact (Nat.Prime 23203) := ⟨Elkies28.K28R012.datum177.prime⟩
noncomputable def split : SplitData 23203 where
  t0 := Elkies28.K28R012.datum177.translatedRoot
  t1 := Elkies28.K28R012.datum178.translatedRoot
  t2 := Elkies28.K28R012.datum179.translatedRoot
  exponent := Elkies28.K28R012.datum177.exponent
  root0 := Elkies28.K28R012.datum177.root
  root1 := Elkies28.K28R012.datum178.root
  root2 := Elkies28.K28R012.datum179.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134077)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2592, by decide⟩ ⟨2593, by decide⟩ ⟨2594, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134077) = [(2592, 2), (2593, 2), (2594, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum177 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum178 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum179 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R012.datum177 (mem012 Elkies28.K28R012.datum177 hm0) ⟨2592, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R012.datum178 (mem012 Elkies28.K28R012.datum178 hm1) ⟨2593, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R012.datum179 (mem012 Elkies28.K28R012.datum179 hm2) ⟨2594, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134077

namespace Row134078
local instance : Fact (Nat.Prime 23251) := ⟨Elkies28.K28R012.datum182.prime⟩
noncomputable def split : SplitData 23251 where
  t0 := Elkies28.K28R012.datum182.translatedRoot
  t1 := Elkies28.K28R012.datum183.translatedRoot
  t2 := Elkies28.K28R012.datum184.translatedRoot
  exponent := Elkies28.K28R012.datum182.exponent
  root0 := Elkies28.K28R012.datum182.root
  root1 := Elkies28.K28R012.datum183.root
  root2 := Elkies28.K28R012.datum184.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134078)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2597, by decide⟩ ⟨2598, by decide⟩ ⟨2599, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134078) = [(2597, 2), (2598, 2), (2599, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum182 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum183 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum184 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R012.datum182 (mem012 Elkies28.K28R012.datum182 hm0) ⟨2597, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R012.datum183 (mem012 Elkies28.K28R012.datum183 hm1) ⟨2598, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R012.datum184 (mem012 Elkies28.K28R012.datum184 hm2) ⟨2599, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134078

namespace Row134079
local instance : Fact (Nat.Prime 23293) := ⟨Elkies28.K28R012.datum187.prime⟩
noncomputable def split : SplitData 23293 where
  t0 := Elkies28.K28R012.datum187.translatedRoot
  t1 := Elkies28.K28R012.datum188.translatedRoot
  t2 := Elkies28.K28R012.datum189.translatedRoot
  exponent := Elkies28.K28R012.datum187.exponent
  root0 := Elkies28.K28R012.datum187.root
  root1 := Elkies28.K28R012.datum188.root
  root2 := Elkies28.K28R012.datum189.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134079)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2602, by decide⟩ ⟨2603, by decide⟩ ⟨2604, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134079) = [(2602, 2), (2603, 2), (2604, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum187 ∈ Elkies28.K28C013.rawData := by simp [Elkies28.K28C013.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum188 ∈ Elkies28.K28C013.rawData := by simp [Elkies28.K28C013.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum189 ∈ Elkies28.K28C013.rawData := by simp [Elkies28.K28C013.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R012.datum187 (mem013 Elkies28.K28R012.datum187 hm0) ⟨2602, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R012.datum188 (mem013 Elkies28.K28R012.datum188 hm1) ⟨2603, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R012.datum189 (mem013 Elkies28.K28R012.datum189 hm2) ⟨2604, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134079

namespace Row134080
local instance : Fact (Nat.Prime 23339) := ⟨Elkies28.K28R012.datum193.prime⟩
noncomputable def split : SplitData 23339 where
  t0 := Elkies28.K28R012.datum193.translatedRoot
  t1 := Elkies28.K28R012.datum194.translatedRoot
  t2 := Elkies28.K28R012.datum195.translatedRoot
  exponent := Elkies28.K28R012.datum193.exponent
  root0 := Elkies28.K28R012.datum193.root
  root1 := Elkies28.K28R012.datum194.root
  root2 := Elkies28.K28R012.datum195.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134080)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2608, by decide⟩ ⟨2609, by decide⟩ ⟨2610, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134080) = [(2608, 2), (2609, 2), (2610, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum193 ∈ Elkies28.K28C013.rawData := by simp [Elkies28.K28C013.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum194 ∈ Elkies28.K28C013.rawData := by simp [Elkies28.K28C013.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum195 ∈ Elkies28.K28C013.rawData := by simp [Elkies28.K28C013.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R012.datum193 (mem013 Elkies28.K28R012.datum193 hm0) ⟨2608, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R012.datum194 (mem013 Elkies28.K28R012.datum194 hm1) ⟨2609, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R012.datum195 (mem013 Elkies28.K28R012.datum195 hm2) ⟨2610, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134080

namespace Row134081
local instance : Fact (Nat.Prime 23399) := ⟨Elkies28.K28R012.datum197.prime⟩
noncomputable def split : SplitData 23399 where
  t0 := Elkies28.K28R012.datum197.translatedRoot
  t1 := Elkies28.K28R012.datum198.translatedRoot
  t2 := Elkies28.K28R012.datum199.translatedRoot
  exponent := Elkies28.K28R012.datum197.exponent
  root0 := Elkies28.K28R012.datum197.root
  root1 := Elkies28.K28R012.datum198.root
  root2 := Elkies28.K28R012.datum199.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134081)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2612, by decide⟩ ⟨2613, by decide⟩ ⟨2614, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134081) = [(2612, 2), (2613, 2), (2614, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum197 ∈ Elkies28.K28C013.rawData := by simp [Elkies28.K28C013.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum198 ∈ Elkies28.K28C013.rawData := by simp [Elkies28.K28C013.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum199 ∈ Elkies28.K28C013.rawData := by simp [Elkies28.K28C013.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R012.datum197 (mem013 Elkies28.K28R012.datum197 hm0) ⟨2612, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R012.datum198 (mem013 Elkies28.K28R012.datum198 hm1) ⟨2613, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R012.datum199 (mem013 Elkies28.K28R012.datum199 hm2) ⟨2614, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134081

namespace Row134082
local instance : Fact (Nat.Prime 23561) := ⟨Elkies28.K28R013.datum006.prime⟩
noncomputable def split : SplitData 23561 where
  t0 := Elkies28.K28R013.datum006.translatedRoot
  t1 := Elkies28.K28R013.datum007.translatedRoot
  t2 := Elkies28.K28R013.datum008.translatedRoot
  exponent := Elkies28.K28R013.datum006.exponent
  root0 := Elkies28.K28R013.datum006.root
  root1 := Elkies28.K28R013.datum007.root
  root2 := Elkies28.K28R013.datum008.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134082)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2621, by decide⟩ ⟨2622, by decide⟩ ⟨2623, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134082) = [(2621, 2), (2622, 2), (2623, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum006 ∈ Elkies28.K28C013.rawData := by simp [Elkies28.K28C013.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum007 ∈ Elkies28.K28C013.rawData := by simp [Elkies28.K28C013.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum008 ∈ Elkies28.K28C013.rawData := by simp [Elkies28.K28C013.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R013.datum006 (mem013 Elkies28.K28R013.datum006 hm0) ⟨2621, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R013.datum007 (mem013 Elkies28.K28R013.datum007 hm1) ⟨2622, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R013.datum008 (mem013 Elkies28.K28R013.datum008 hm2) ⟨2623, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134082

namespace Row134083
local instance : Fact (Nat.Prime 23593) := ⟨Elkies28.K28R013.datum011.prime⟩
noncomputable def split : SplitData 23593 where
  t0 := Elkies28.K28R013.datum011.translatedRoot
  t1 := Elkies28.K28R013.datum012.translatedRoot
  t2 := Elkies28.K28R013.datum013.translatedRoot
  exponent := Elkies28.K28R013.datum011.exponent
  root0 := Elkies28.K28R013.datum011.root
  root1 := Elkies28.K28R013.datum012.root
  root2 := Elkies28.K28R013.datum013.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134083)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2626, by decide⟩ ⟨2627, by decide⟩ ⟨2628, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134083) = [(2626, 2), (2627, 2), (2628, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum011 ∈ Elkies28.K28C013.rawData := by simp [Elkies28.K28C013.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum012 ∈ Elkies28.K28C013.rawData := by simp [Elkies28.K28C013.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum013 ∈ Elkies28.K28C013.rawData := by simp [Elkies28.K28C013.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R013.datum011 (mem013 Elkies28.K28R013.datum011 hm0) ⟨2626, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R013.datum012 (mem013 Elkies28.K28R013.datum012 hm1) ⟨2627, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R013.datum013 (mem013 Elkies28.K28R013.datum013 hm2) ⟨2628, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134083

namespace Row134084
local instance : Fact (Nat.Prime 23623) := ⟨Elkies28.K28R013.datum016.prime⟩
noncomputable def split : SplitData 23623 where
  t0 := Elkies28.K28R013.datum016.translatedRoot
  t1 := Elkies28.K28R013.datum017.translatedRoot
  t2 := Elkies28.K28R013.datum018.translatedRoot
  exponent := Elkies28.K28R013.datum016.exponent
  root0 := Elkies28.K28R013.datum016.root
  root1 := Elkies28.K28R013.datum017.root
  root2 := Elkies28.K28R013.datum018.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134084)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2631, by decide⟩ ⟨2632, by decide⟩ ⟨2633, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134084) = [(2631, 2), (2632, 2), (2633, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum016 ∈ Elkies28.K28C013.rawData := by simp [Elkies28.K28C013.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum017 ∈ Elkies28.K28C013.rawData := by simp [Elkies28.K28C013.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum018 ∈ Elkies28.K28C013.rawData := by simp [Elkies28.K28C013.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R013.datum016 (mem013 Elkies28.K28R013.datum016 hm0) ⟨2631, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R013.datum017 (mem013 Elkies28.K28R013.datum017 hm1) ⟨2632, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R013.datum018 (mem013 Elkies28.K28R013.datum018 hm2) ⟨2633, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134084

namespace Row134085
local instance : Fact (Nat.Prime 23627) := ⟨Elkies28.K28R013.datum019.prime⟩
noncomputable def split : SplitData 23627 where
  t0 := Elkies28.K28R013.datum019.translatedRoot
  t1 := Elkies28.K28R013.datum020.translatedRoot
  t2 := Elkies28.K28R013.datum021.translatedRoot
  exponent := Elkies28.K28R013.datum019.exponent
  root0 := Elkies28.K28R013.datum019.root
  root1 := Elkies28.K28R013.datum020.root
  root2 := Elkies28.K28R013.datum021.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134085)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2634, by decide⟩ ⟨2635, by decide⟩ ⟨2636, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134085) = [(2634, 2), (2635, 2), (2636, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum019 ∈ Elkies28.K28C013.rawData := by simp [Elkies28.K28C013.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum020 ∈ Elkies28.K28C013.rawData := by simp [Elkies28.K28C013.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum021 ∈ Elkies28.K28C013.rawData := by simp [Elkies28.K28C013.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R013.datum019 (mem013 Elkies28.K28R013.datum019 hm0) ⟨2634, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R013.datum020 (mem013 Elkies28.K28R013.datum020 hm1) ⟨2635, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R013.datum021 (mem013 Elkies28.K28R013.datum021 hm2) ⟨2636, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134085

namespace Row134086
local instance : Fact (Nat.Prime 23663) := ⟨Elkies28.K28R013.datum024.prime⟩
noncomputable def split : SplitData 23663 where
  t0 := Elkies28.K28R013.datum024.translatedRoot
  t1 := Elkies28.K28R013.datum025.translatedRoot
  t2 := Elkies28.K28R013.datum026.translatedRoot
  exponent := Elkies28.K28R013.datum024.exponent
  root0 := Elkies28.K28R013.datum024.root
  root1 := Elkies28.K28R013.datum025.root
  root2 := Elkies28.K28R013.datum026.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134086)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2639, by decide⟩ ⟨2640, by decide⟩ ⟨2641, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134086) = [(2639, 2), (2640, 2), (2641, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum024 ∈ Elkies28.K28C013.rawData := by simp [Elkies28.K28C013.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum025 ∈ Elkies28.K28C013.rawData := by simp [Elkies28.K28C013.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum026 ∈ Elkies28.K28C013.rawData := by simp [Elkies28.K28C013.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R013.datum024 (mem013 Elkies28.K28R013.datum024 hm0) ⟨2639, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R013.datum025 (mem013 Elkies28.K28R013.datum025 hm1) ⟨2640, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R013.datum026 (mem013 Elkies28.K28R013.datum026 hm2) ⟨2641, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134086

namespace Row134087
local instance : Fact (Nat.Prime 23819) := ⟨Elkies28.K28R013.datum036.prime⟩
noncomputable def split : SplitData 23819 where
  t0 := Elkies28.K28R013.datum036.translatedRoot
  t1 := Elkies28.K28R013.datum037.translatedRoot
  t2 := Elkies28.K28R013.datum038.translatedRoot
  exponent := Elkies28.K28R013.datum036.exponent
  root0 := Elkies28.K28R013.datum036.root
  root1 := Elkies28.K28R013.datum037.root
  root2 := Elkies28.K28R013.datum038.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134087)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2651, by decide⟩ ⟨2652, by decide⟩ ⟨2653, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134087) = [(2651, 2), (2652, 2), (2653, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum036 ∈ Elkies28.K28C013.rawData := by simp [Elkies28.K28C013.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum037 ∈ Elkies28.K28C013.rawData := by simp [Elkies28.K28C013.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum038 ∈ Elkies28.K28C013.rawData := by simp [Elkies28.K28C013.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R013.datum036 (mem013 Elkies28.K28R013.datum036 hm0) ⟨2651, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R013.datum037 (mem013 Elkies28.K28R013.datum037 hm1) ⟨2652, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R013.datum038 (mem013 Elkies28.K28R013.datum038 hm2) ⟨2653, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134087

namespace Row134088
local instance : Fact (Nat.Prime 23909) := ⟨Elkies28.K28R013.datum047.prime⟩
noncomputable def split : SplitData 23909 where
  t0 := Elkies28.K28R013.datum047.translatedRoot
  t1 := Elkies28.K28R013.datum048.translatedRoot
  t2 := Elkies28.K28R013.datum049.translatedRoot
  exponent := Elkies28.K28R013.datum047.exponent
  root0 := Elkies28.K28R013.datum047.root
  root1 := Elkies28.K28R013.datum048.root
  root2 := Elkies28.K28R013.datum049.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134088)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2662, by decide⟩ ⟨2663, by decide⟩ ⟨2664, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134088) = [(2662, 2), (2663, 2), (2664, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum047 ∈ Elkies28.K28C013.rawData := by simp [Elkies28.K28C013.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum048 ∈ Elkies28.K28C013.rawData := by simp [Elkies28.K28C013.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum049 ∈ Elkies28.K28C013.rawData := by simp [Elkies28.K28C013.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R013.datum047 (mem013 Elkies28.K28R013.datum047 hm0) ⟨2662, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R013.datum048 (mem013 Elkies28.K28R013.datum048 hm1) ⟨2663, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R013.datum049 (mem013 Elkies28.K28R013.datum049 hm2) ⟨2664, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134088

namespace Row134089
local instance : Fact (Nat.Prime 24071) := ⟨Elkies28.K28R013.datum059.prime⟩
noncomputable def split : SplitData 24071 where
  t0 := Elkies28.K28R013.datum059.translatedRoot
  t1 := Elkies28.K28R013.datum060.translatedRoot
  t2 := Elkies28.K28R013.datum061.translatedRoot
  exponent := Elkies28.K28R013.datum059.exponent
  root0 := Elkies28.K28R013.datum059.root
  root1 := Elkies28.K28R013.datum060.root
  root2 := Elkies28.K28R013.datum061.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134089)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2674, by decide⟩ ⟨2675, by decide⟩ ⟨2676, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134089) = [(2674, 2), (2675, 2), (2676, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum059 ∈ Elkies28.K28C013.rawData := by simp [Elkies28.K28C013.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum060 ∈ Elkies28.K28C013.rawData := by simp [Elkies28.K28C013.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum061 ∈ Elkies28.K28C013.rawData := by simp [Elkies28.K28C013.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R013.datum059 (mem013 Elkies28.K28R013.datum059 hm0) ⟨2674, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R013.datum060 (mem013 Elkies28.K28R013.datum060 hm1) ⟨2675, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R013.datum061 (mem013 Elkies28.K28R013.datum061 hm2) ⟨2676, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134089

namespace Row134090
local instance : Fact (Nat.Prime 24113) := ⟨Elkies28.K28R013.datum067.prime⟩
noncomputable def split : SplitData 24113 where
  t0 := Elkies28.K28R013.datum067.translatedRoot
  t1 := Elkies28.K28R013.datum068.translatedRoot
  t2 := Elkies28.K28R013.datum069.translatedRoot
  exponent := Elkies28.K28R013.datum067.exponent
  root0 := Elkies28.K28R013.datum067.root
  root1 := Elkies28.K28R013.datum068.root
  root2 := Elkies28.K28R013.datum069.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134090)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2682, by decide⟩ ⟨2683, by decide⟩ ⟨2684, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134090) = [(2682, 2), (2683, 2), (2684, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum067 ∈ Elkies28.K28C013.rawData := by simp [Elkies28.K28C013.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum068 ∈ Elkies28.K28C013.rawData := by simp [Elkies28.K28C013.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum069 ∈ Elkies28.K28C013.rawData := by simp [Elkies28.K28C013.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R013.datum067 (mem013 Elkies28.K28R013.datum067 hm0) ⟨2682, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R013.datum068 (mem013 Elkies28.K28R013.datum068 hm1) ⟨2683, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R013.datum069 (mem013 Elkies28.K28R013.datum069 hm2) ⟨2684, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134090

namespace Row134091
local instance : Fact (Nat.Prime 24133) := ⟨Elkies28.K28R013.datum070.prime⟩
noncomputable def split : SplitData 24133 where
  t0 := Elkies28.K28R013.datum070.translatedRoot
  t1 := Elkies28.K28R013.datum071.translatedRoot
  t2 := Elkies28.K28R013.datum072.translatedRoot
  exponent := Elkies28.K28R013.datum070.exponent
  root0 := Elkies28.K28R013.datum070.root
  root1 := Elkies28.K28R013.datum071.root
  root2 := Elkies28.K28R013.datum072.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134091)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2685, by decide⟩ ⟨2686, by decide⟩ ⟨2687, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134091) = [(2685, 2), (2686, 2), (2687, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum070 ∈ Elkies28.K28C013.rawData := by simp [Elkies28.K28C013.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum071 ∈ Elkies28.K28C013.rawData := by simp [Elkies28.K28C013.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum072 ∈ Elkies28.K28C013.rawData := by simp [Elkies28.K28C013.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R013.datum070 (mem013 Elkies28.K28R013.datum070 hm0) ⟨2685, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R013.datum071 (mem013 Elkies28.K28R013.datum071 hm1) ⟨2686, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R013.datum072 (mem013 Elkies28.K28R013.datum072 hm2) ⟨2687, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134091

namespace Row134092
local instance : Fact (Nat.Prime 24223) := ⟨Elkies28.K28R013.datum076.prime⟩
noncomputable def split : SplitData 24223 where
  t0 := Elkies28.K28R013.datum076.translatedRoot
  t1 := Elkies28.K28R013.datum077.translatedRoot
  t2 := Elkies28.K28R013.datum078.translatedRoot
  exponent := Elkies28.K28R013.datum076.exponent
  root0 := Elkies28.K28R013.datum076.root
  root1 := Elkies28.K28R013.datum077.root
  root2 := Elkies28.K28R013.datum078.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134092)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2691, by decide⟩ ⟨2692, by decide⟩ ⟨2693, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134092) = [(2691, 2), (2692, 2), (2693, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum076 ∈ Elkies28.K28C013.rawData := by simp [Elkies28.K28C013.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum077 ∈ Elkies28.K28C013.rawData := by simp [Elkies28.K28C013.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum078 ∈ Elkies28.K28C013.rawData := by simp [Elkies28.K28C013.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R013.datum076 (mem013 Elkies28.K28R013.datum076 hm0) ⟨2691, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R013.datum077 (mem013 Elkies28.K28R013.datum077 hm1) ⟨2692, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R013.datum078 (mem013 Elkies28.K28R013.datum078 hm2) ⟨2693, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134092

namespace Row134093
local instance : Fact (Nat.Prime 24337) := ⟨Elkies28.K28R013.datum083.prime⟩
noncomputable def split : SplitData 24337 where
  t0 := Elkies28.K28R013.datum083.translatedRoot
  t1 := Elkies28.K28R013.datum084.translatedRoot
  t2 := Elkies28.K28R013.datum085.translatedRoot
  exponent := Elkies28.K28R013.datum083.exponent
  root0 := Elkies28.K28R013.datum083.root
  root1 := Elkies28.K28R013.datum084.root
  root2 := Elkies28.K28R013.datum085.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134093)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2698, by decide⟩ ⟨2699, by decide⟩ ⟨2700, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134093) = [(2698, 2), (2699, 2), (2700, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum083 ∈ Elkies28.K28C013.rawData := by simp [Elkies28.K28C013.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum084 ∈ Elkies28.K28C013.rawData := by simp [Elkies28.K28C013.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum085 ∈ Elkies28.K28C013.rawData := by simp [Elkies28.K28C013.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R013.datum083 (mem013 Elkies28.K28R013.datum083 hm0) ⟨2698, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R013.datum084 (mem013 Elkies28.K28R013.datum084 hm1) ⟨2699, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R013.datum085 (mem013 Elkies28.K28R013.datum085 hm2) ⟨2700, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134093

namespace Row134094
local instance : Fact (Nat.Prime 24371) := ⟨Elkies28.K28R013.datum086.prime⟩
noncomputable def split : SplitData 24371 where
  t0 := Elkies28.K28R013.datum086.translatedRoot
  t1 := Elkies28.K28R013.datum087.translatedRoot
  t2 := Elkies28.K28R013.datum088.translatedRoot
  exponent := Elkies28.K28R013.datum086.exponent
  root0 := Elkies28.K28R013.datum086.root
  root1 := Elkies28.K28R013.datum087.root
  root2 := Elkies28.K28R013.datum088.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134094)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2701, by decide⟩ ⟨2702, by decide⟩ ⟨2703, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134094) = [(2701, 2), (2702, 2), (2703, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum086 ∈ Elkies28.K28C013.rawData := by simp [Elkies28.K28C013.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum087 ∈ Elkies28.K28C013.rawData := by simp [Elkies28.K28C013.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum088 ∈ Elkies28.K28C013.rawData := by simp [Elkies28.K28C013.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R013.datum086 (mem013 Elkies28.K28R013.datum086 hm0) ⟨2701, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R013.datum087 (mem013 Elkies28.K28R013.datum087 hm1) ⟨2702, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R013.datum088 (mem013 Elkies28.K28R013.datum088 hm2) ⟨2703, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134094

namespace Row134095
local instance : Fact (Nat.Prime 24413) := ⟨Elkies28.K28R013.datum093.prime⟩
noncomputable def split : SplitData 24413 where
  t0 := Elkies28.K28R013.datum093.translatedRoot
  t1 := Elkies28.K28R013.datum094.translatedRoot
  t2 := Elkies28.K28R013.datum095.translatedRoot
  exponent := Elkies28.K28R013.datum093.exponent
  root0 := Elkies28.K28R013.datum093.root
  root1 := Elkies28.K28R013.datum094.root
  root2 := Elkies28.K28R013.datum095.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134095)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2708, by decide⟩ ⟨2709, by decide⟩ ⟨2710, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134095) = [(2708, 2), (2709, 2), (2710, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum093 ∈ Elkies28.K28C013.rawData := by simp [Elkies28.K28C013.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum094 ∈ Elkies28.K28C013.rawData := by simp [Elkies28.K28C013.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum095 ∈ Elkies28.K28C013.rawData := by simp [Elkies28.K28C013.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R013.datum093 (mem013 Elkies28.K28R013.datum093 hm0) ⟨2708, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R013.datum094 (mem013 Elkies28.K28R013.datum094 hm1) ⟨2709, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R013.datum095 (mem013 Elkies28.K28R013.datum095 hm2) ⟨2710, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134095

namespace Row134096
local instance : Fact (Nat.Prime 24481) := ⟨Elkies28.K28R013.datum101.prime⟩
noncomputable def split : SplitData 24481 where
  t0 := Elkies28.K28R013.datum101.translatedRoot
  t1 := Elkies28.K28R013.datum102.translatedRoot
  t2 := Elkies28.K28R013.datum103.translatedRoot
  exponent := Elkies28.K28R013.datum101.exponent
  root0 := Elkies28.K28R013.datum101.root
  root1 := Elkies28.K28R013.datum102.root
  root2 := Elkies28.K28R013.datum103.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134096)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2716, by decide⟩ ⟨2717, by decide⟩ ⟨2718, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134096) = [(2716, 2), (2717, 2), (2718, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum101 ∈ Elkies28.K28C013.rawData := by simp [Elkies28.K28C013.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum102 ∈ Elkies28.K28C013.rawData := by simp [Elkies28.K28C013.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum103 ∈ Elkies28.K28C013.rawData := by simp [Elkies28.K28C013.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R013.datum101 (mem013 Elkies28.K28R013.datum101 hm0) ⟨2716, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R013.datum102 (mem013 Elkies28.K28R013.datum102 hm1) ⟨2717, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R013.datum103 (mem013 Elkies28.K28R013.datum103 hm2) ⟨2718, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134096

namespace Row134097
local instance : Fact (Nat.Prime 24551) := ⟨Elkies28.K28R013.datum110.prime⟩
noncomputable def split : SplitData 24551 where
  t0 := Elkies28.K28R013.datum110.translatedRoot
  t1 := Elkies28.K28R013.datum111.translatedRoot
  t2 := Elkies28.K28R013.datum112.translatedRoot
  exponent := Elkies28.K28R013.datum110.exponent
  root0 := Elkies28.K28R013.datum110.root
  root1 := Elkies28.K28R013.datum111.root
  root2 := Elkies28.K28R013.datum112.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134097)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2725, by decide⟩ ⟨2726, by decide⟩ ⟨2727, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134097) = [(2725, 2), (2726, 2), (2727, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum110 ∈ Elkies28.K28C013.rawData := by simp [Elkies28.K28C013.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum111 ∈ Elkies28.K28C013.rawData := by simp [Elkies28.K28C013.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum112 ∈ Elkies28.K28C013.rawData := by simp [Elkies28.K28C013.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R013.datum110 (mem013 Elkies28.K28R013.datum110 hm0) ⟨2725, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R013.datum111 (mem013 Elkies28.K28R013.datum111 hm1) ⟨2726, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R013.datum112 (mem013 Elkies28.K28R013.datum112 hm2) ⟨2727, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134097

namespace Row134098
local instance : Fact (Nat.Prime 24571) := ⟨Elkies28.K28R013.datum113.prime⟩
noncomputable def split : SplitData 24571 where
  t0 := Elkies28.K28R013.datum113.translatedRoot
  t1 := Elkies28.K28R013.datum114.translatedRoot
  t2 := Elkies28.K28R013.datum115.translatedRoot
  exponent := Elkies28.K28R013.datum113.exponent
  root0 := Elkies28.K28R013.datum113.root
  root1 := Elkies28.K28R013.datum114.root
  root2 := Elkies28.K28R013.datum115.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134098)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2728, by decide⟩ ⟨2729, by decide⟩ ⟨2730, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134098) = [(2728, 2), (2729, 2), (2730, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum113 ∈ Elkies28.K28C013.rawData := by simp [Elkies28.K28C013.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum114 ∈ Elkies28.K28C013.rawData := by simp [Elkies28.K28C013.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum115 ∈ Elkies28.K28C013.rawData := by simp [Elkies28.K28C013.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R013.datum113 (mem013 Elkies28.K28R013.datum113 hm0) ⟨2728, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R013.datum114 (mem013 Elkies28.K28R013.datum114 hm1) ⟨2729, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R013.datum115 (mem013 Elkies28.K28R013.datum115 hm2) ⟨2730, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134098

namespace Row134099
local instance : Fact (Nat.Prime 24671) := ⟨Elkies28.K28R013.datum119.prime⟩
noncomputable def split : SplitData 24671 where
  t0 := Elkies28.K28R013.datum119.translatedRoot
  t1 := Elkies28.K28R013.datum120.translatedRoot
  t2 := Elkies28.K28R013.datum121.translatedRoot
  exponent := Elkies28.K28R013.datum119.exponent
  root0 := Elkies28.K28R013.datum119.root
  root1 := Elkies28.K28R013.datum120.root
  root2 := Elkies28.K28R013.datum121.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134099)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2734, by decide⟩ ⟨2735, by decide⟩ ⟨2736, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134099) = [(2734, 2), (2735, 2), (2736, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum119 ∈ Elkies28.K28C013.rawData := by simp [Elkies28.K28C013.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum120 ∈ Elkies28.K28C013.rawData := by simp [Elkies28.K28C013.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum121 ∈ Elkies28.K28C013.rawData := by simp [Elkies28.K28C013.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R013.datum119 (mem013 Elkies28.K28R013.datum119 hm0) ⟨2734, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R013.datum120 (mem013 Elkies28.K28R013.datum120 hm1) ⟨2735, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R013.datum121 (mem013 Elkies28.K28R013.datum121 hm2) ⟨2736, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134099

namespace Row134100
local instance : Fact (Nat.Prime 24709) := ⟨Elkies28.K28R013.datum123.prime⟩
noncomputable def split : SplitData 24709 where
  t0 := Elkies28.K28R013.datum123.translatedRoot
  t1 := Elkies28.K28R013.datum124.translatedRoot
  t2 := Elkies28.K28R013.datum125.translatedRoot
  exponent := Elkies28.K28R013.datum123.exponent
  root0 := Elkies28.K28R013.datum123.root
  root1 := Elkies28.K28R013.datum124.root
  root2 := Elkies28.K28R013.datum125.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134100)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2738, by decide⟩ ⟨2739, by decide⟩ ⟨2740, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134100) = [(2738, 2), (2739, 2), (2740, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum123 ∈ Elkies28.K28C013.rawData := by simp [Elkies28.K28C013.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum124 ∈ Elkies28.K28C013.rawData := by simp [Elkies28.K28C013.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum125 ∈ Elkies28.K28C013.rawData := by simp [Elkies28.K28C013.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R013.datum123 (mem013 Elkies28.K28R013.datum123 hm0) ⟨2738, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R013.datum124 (mem013 Elkies28.K28R013.datum124 hm1) ⟨2739, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R013.datum125 (mem013 Elkies28.K28R013.datum125 hm2) ⟨2740, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134100

namespace Row134101
local instance : Fact (Nat.Prime 24809) := ⟨Elkies28.K28R013.datum130.prime⟩
noncomputable def split : SplitData 24809 where
  t0 := Elkies28.K28R013.datum130.translatedRoot
  t1 := Elkies28.K28R013.datum131.translatedRoot
  t2 := Elkies28.K28R013.datum132.translatedRoot
  exponent := Elkies28.K28R013.datum130.exponent
  root0 := Elkies28.K28R013.datum130.root
  root1 := Elkies28.K28R013.datum131.root
  root2 := Elkies28.K28R013.datum132.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134101)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2745, by decide⟩ ⟨2746, by decide⟩ ⟨2747, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134101) = [(2745, 2), (2746, 2), (2747, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum130 ∈ Elkies28.K28C013.rawData := by simp [Elkies28.K28C013.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum131 ∈ Elkies28.K28C013.rawData := by simp [Elkies28.K28C013.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum132 ∈ Elkies28.K28C013.rawData := by simp [Elkies28.K28C013.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R013.datum130 (mem013 Elkies28.K28R013.datum130 hm0) ⟨2745, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R013.datum131 (mem013 Elkies28.K28R013.datum131 hm1) ⟨2746, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R013.datum132 (mem013 Elkies28.K28R013.datum132 hm2) ⟨2747, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134101

namespace Row134102
local instance : Fact (Nat.Prime 24851) := ⟨Elkies28.K28R013.datum135.prime⟩
noncomputable def split : SplitData 24851 where
  t0 := Elkies28.K28R013.datum135.translatedRoot
  t1 := Elkies28.K28R013.datum136.translatedRoot
  t2 := Elkies28.K28R013.datum137.translatedRoot
  exponent := Elkies28.K28R013.datum135.exponent
  root0 := Elkies28.K28R013.datum135.root
  root1 := Elkies28.K28R013.datum136.root
  root2 := Elkies28.K28R013.datum137.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134102)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2750, by decide⟩ ⟨2751, by decide⟩ ⟨2752, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134102) = [(2750, 2), (2751, 2), (2752, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum135 ∈ Elkies28.K28C013.rawData := by simp [Elkies28.K28C013.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum136 ∈ Elkies28.K28C013.rawData := by simp [Elkies28.K28C013.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum137 ∈ Elkies28.K28C013.rawData := by simp [Elkies28.K28C013.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R013.datum135 (mem013 Elkies28.K28R013.datum135 hm0) ⟨2750, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R013.datum136 (mem013 Elkies28.K28R013.datum136 hm1) ⟨2751, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R013.datum137 (mem013 Elkies28.K28R013.datum137 hm2) ⟨2752, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134102

namespace Row134103
local instance : Fact (Nat.Prime 24943) := ⟨Elkies28.K28R013.datum144.prime⟩
noncomputable def split : SplitData 24943 where
  t0 := Elkies28.K28R013.datum144.translatedRoot
  t1 := Elkies28.K28R013.datum145.translatedRoot
  t2 := Elkies28.K28R013.datum146.translatedRoot
  exponent := Elkies28.K28R013.datum144.exponent
  root0 := Elkies28.K28R013.datum144.root
  root1 := Elkies28.K28R013.datum145.root
  root2 := Elkies28.K28R013.datum146.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134103)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2759, by decide⟩ ⟨2760, by decide⟩ ⟨2761, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134103) = [(2759, 2), (2760, 2), (2761, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum144 ∈ Elkies28.K28C013.rawData := by simp [Elkies28.K28C013.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum145 ∈ Elkies28.K28C013.rawData := by simp [Elkies28.K28C013.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum146 ∈ Elkies28.K28C013.rawData := by simp [Elkies28.K28C013.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R013.datum144 (mem013 Elkies28.K28R013.datum144 hm0) ⟨2759, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R013.datum145 (mem013 Elkies28.K28R013.datum145 hm1) ⟨2760, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R013.datum146 (mem013 Elkies28.K28R013.datum146 hm2) ⟨2761, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134103

namespace Row134104
local instance : Fact (Nat.Prime 25037) := ⟨Elkies28.K28R013.datum152.prime⟩
noncomputable def split : SplitData 25037 where
  t0 := Elkies28.K28R013.datum152.translatedRoot
  t1 := Elkies28.K28R013.datum153.translatedRoot
  t2 := Elkies28.K28R013.datum154.translatedRoot
  exponent := Elkies28.K28R013.datum152.exponent
  root0 := Elkies28.K28R013.datum152.root
  root1 := Elkies28.K28R013.datum153.root
  root2 := Elkies28.K28R013.datum154.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134104)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2767, by decide⟩ ⟨2768, by decide⟩ ⟨2769, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134104) = [(2767, 2), (2768, 2), (2769, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum152 ∈ Elkies28.K28C013.rawData := by simp [Elkies28.K28C013.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum153 ∈ Elkies28.K28C013.rawData := by simp [Elkies28.K28C013.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum154 ∈ Elkies28.K28C013.rawData := by simp [Elkies28.K28C013.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R013.datum152 (mem013 Elkies28.K28R013.datum152 hm0) ⟨2767, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R013.datum153 (mem013 Elkies28.K28R013.datum153 hm1) ⟨2768, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R013.datum154 (mem013 Elkies28.K28R013.datum154 hm2) ⟨2769, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134104

namespace Row134105
local instance : Fact (Nat.Prime 25087) := ⟨Elkies28.K28R013.datum157.prime⟩
noncomputable def split : SplitData 25087 where
  t0 := Elkies28.K28R013.datum157.translatedRoot
  t1 := Elkies28.K28R013.datum158.translatedRoot
  t2 := Elkies28.K28R013.datum159.translatedRoot
  exponent := Elkies28.K28R013.datum157.exponent
  root0 := Elkies28.K28R013.datum157.root
  root1 := Elkies28.K28R013.datum158.root
  root2 := Elkies28.K28R013.datum159.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134105)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2772, by decide⟩ ⟨2773, by decide⟩ ⟨2774, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134105) = [(2772, 2), (2773, 2), (2774, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum157 ∈ Elkies28.K28C013.rawData := by simp [Elkies28.K28C013.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum158 ∈ Elkies28.K28C013.rawData := by simp [Elkies28.K28C013.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum159 ∈ Elkies28.K28C013.rawData := by simp [Elkies28.K28C013.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R013.datum157 (mem013 Elkies28.K28R013.datum157 hm0) ⟨2772, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R013.datum158 (mem013 Elkies28.K28R013.datum158 hm1) ⟨2773, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R013.datum159 (mem013 Elkies28.K28R013.datum159 hm2) ⟨2774, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134105

namespace Row134106
local instance : Fact (Nat.Prime 25391) := ⟨Elkies28.K28R013.datum174.prime⟩
noncomputable def split : SplitData 25391 where
  t0 := Elkies28.K28R013.datum174.translatedRoot
  t1 := Elkies28.K28R013.datum175.translatedRoot
  t2 := Elkies28.K28R013.datum176.translatedRoot
  exponent := Elkies28.K28R013.datum174.exponent
  root0 := Elkies28.K28R013.datum174.root
  root1 := Elkies28.K28R013.datum175.root
  root2 := Elkies28.K28R013.datum176.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134106)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2789, by decide⟩ ⟨2790, by decide⟩ ⟨2791, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134106) = [(2789, 2), (2790, 2), (2791, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum174 ∈ Elkies28.K28C013.rawData := by simp [Elkies28.K28C013.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum175 ∈ Elkies28.K28C013.rawData := by simp [Elkies28.K28C013.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum176 ∈ Elkies28.K28C013.rawData := by simp [Elkies28.K28C013.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R013.datum174 (mem013 Elkies28.K28R013.datum174 hm0) ⟨2789, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R013.datum175 (mem013 Elkies28.K28R013.datum175 hm1) ⟨2790, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R013.datum176 (mem013 Elkies28.K28R013.datum176 hm2) ⟨2791, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134106

namespace Row134107
local instance : Fact (Nat.Prime 25577) := ⟨Elkies28.K28R013.datum185.prime⟩
noncomputable def split : SplitData 25577 where
  t0 := Elkies28.K28R013.datum185.translatedRoot
  t1 := Elkies28.K28R013.datum186.translatedRoot
  t2 := Elkies28.K28R013.datum187.translatedRoot
  exponent := Elkies28.K28R013.datum185.exponent
  root0 := Elkies28.K28R013.datum185.root
  root1 := Elkies28.K28R013.datum186.root
  root2 := Elkies28.K28R013.datum187.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134107)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2800, by decide⟩ ⟨2801, by decide⟩ ⟨2802, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134107) = [(2800, 2), (2801, 2), (2802, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum185 ∈ Elkies28.K28C014.rawData := by simp [Elkies28.K28C014.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum186 ∈ Elkies28.K28C014.rawData := by simp [Elkies28.K28C014.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum187 ∈ Elkies28.K28C014.rawData := by simp [Elkies28.K28C014.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R013.datum185 (mem014 Elkies28.K28R013.datum185 hm0) ⟨2800, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R013.datum186 (mem014 Elkies28.K28R013.datum186 hm1) ⟨2801, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R013.datum187 (mem014 Elkies28.K28R013.datum187 hm2) ⟨2802, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134107

namespace Row134108
local instance : Fact (Nat.Prime 25609) := ⟨Elkies28.K28R013.datum190.prime⟩
noncomputable def split : SplitData 25609 where
  t0 := Elkies28.K28R013.datum190.translatedRoot
  t1 := Elkies28.K28R013.datum191.translatedRoot
  t2 := Elkies28.K28R013.datum192.translatedRoot
  exponent := Elkies28.K28R013.datum190.exponent
  root0 := Elkies28.K28R013.datum190.root
  root1 := Elkies28.K28R013.datum191.root
  root2 := Elkies28.K28R013.datum192.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134108)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2805, by decide⟩ ⟨2806, by decide⟩ ⟨2807, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134108) = [(2805, 2), (2806, 2), (2807, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum190 ∈ Elkies28.K28C014.rawData := by simp [Elkies28.K28C014.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum191 ∈ Elkies28.K28C014.rawData := by simp [Elkies28.K28C014.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum192 ∈ Elkies28.K28C014.rawData := by simp [Elkies28.K28C014.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R013.datum190 (mem014 Elkies28.K28R013.datum190 hm0) ⟨2805, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R013.datum191 (mem014 Elkies28.K28R013.datum191 hm1) ⟨2806, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R013.datum192 (mem014 Elkies28.K28R013.datum192 hm2) ⟨2807, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134108

namespace Row134109
local instance : Fact (Nat.Prime 25633) := ⟨Elkies28.K28R013.datum193.prime⟩
noncomputable def split : SplitData 25633 where
  t0 := Elkies28.K28R013.datum193.translatedRoot
  t1 := Elkies28.K28R013.datum194.translatedRoot
  t2 := Elkies28.K28R013.datum195.translatedRoot
  exponent := Elkies28.K28R013.datum193.exponent
  root0 := Elkies28.K28R013.datum193.root
  root1 := Elkies28.K28R013.datum194.root
  root2 := Elkies28.K28R013.datum195.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134109)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2808, by decide⟩ ⟨2809, by decide⟩ ⟨2810, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134109) = [(2808, 2), (2809, 2), (2810, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum193 ∈ Elkies28.K28C014.rawData := by simp [Elkies28.K28C014.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum194 ∈ Elkies28.K28C014.rawData := by simp [Elkies28.K28C014.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum195 ∈ Elkies28.K28C014.rawData := by simp [Elkies28.K28C014.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R013.datum193 (mem014 Elkies28.K28R013.datum193 hm0) ⟨2808, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R013.datum194 (mem014 Elkies28.K28R013.datum194 hm1) ⟨2809, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R013.datum195 (mem014 Elkies28.K28R013.datum195 hm2) ⟨2810, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134109

namespace Row134110
local instance : Fact (Nat.Prime 25657) := ⟨Elkies28.K28R013.datum196.prime⟩
noncomputable def split : SplitData 25657 where
  t0 := Elkies28.K28R013.datum196.translatedRoot
  t1 := Elkies28.K28R013.datum197.translatedRoot
  t2 := Elkies28.K28R013.datum198.translatedRoot
  exponent := Elkies28.K28R013.datum196.exponent
  root0 := Elkies28.K28R013.datum196.root
  root1 := Elkies28.K28R013.datum197.root
  root2 := Elkies28.K28R013.datum198.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134110)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2811, by decide⟩ ⟨2812, by decide⟩ ⟨2813, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134110) = [(2811, 2), (2812, 2), (2813, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum196 ∈ Elkies28.K28C014.rawData := by simp [Elkies28.K28C014.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum197 ∈ Elkies28.K28C014.rawData := by simp [Elkies28.K28C014.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum198 ∈ Elkies28.K28C014.rawData := by simp [Elkies28.K28C014.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R013.datum196 (mem014 Elkies28.K28R013.datum196 hm0) ⟨2811, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R013.datum197 (mem014 Elkies28.K28R013.datum197 hm1) ⟨2812, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R013.datum198 (mem014 Elkies28.K28R013.datum198 hm2) ⟨2813, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134110

namespace Row134111
local instance : Fact (Nat.Prime 25733) := ⟨Elkies28.K28R014.datum003.prime⟩
noncomputable def split : SplitData 25733 where
  t0 := Elkies28.K28R014.datum003.translatedRoot
  t1 := Elkies28.K28R014.datum004.translatedRoot
  t2 := Elkies28.K28R014.datum005.translatedRoot
  exponent := Elkies28.K28R014.datum003.exponent
  root0 := Elkies28.K28R014.datum003.root
  root1 := Elkies28.K28R014.datum004.root
  root2 := Elkies28.K28R014.datum005.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134111)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2818, by decide⟩ ⟨2819, by decide⟩ ⟨2820, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134111) = [(2818, 2), (2819, 2), (2820, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum003 ∈ Elkies28.K28C014.rawData := by simp [Elkies28.K28C014.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum004 ∈ Elkies28.K28C014.rawData := by simp [Elkies28.K28C014.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum005 ∈ Elkies28.K28C014.rawData := by simp [Elkies28.K28C014.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R014.datum003 (mem014 Elkies28.K28R014.datum003 hm0) ⟨2818, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R014.datum004 (mem014 Elkies28.K28R014.datum004 hm1) ⟨2819, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R014.datum005 (mem014 Elkies28.K28R014.datum005 hm2) ⟨2820, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134111

namespace Row134112
local instance : Fact (Nat.Prime 25849) := ⟨Elkies28.K28R014.datum015.prime⟩
noncomputable def split : SplitData 25849 where
  t0 := Elkies28.K28R014.datum015.translatedRoot
  t1 := Elkies28.K28R014.datum016.translatedRoot
  t2 := Elkies28.K28R014.datum017.translatedRoot
  exponent := Elkies28.K28R014.datum015.exponent
  root0 := Elkies28.K28R014.datum015.root
  root1 := Elkies28.K28R014.datum016.root
  root2 := Elkies28.K28R014.datum017.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134112)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2830, by decide⟩ ⟨2831, by decide⟩ ⟨2832, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134112) = [(2830, 2), (2831, 2), (2832, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum015 ∈ Elkies28.K28C014.rawData := by simp [Elkies28.K28C014.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum016 ∈ Elkies28.K28C014.rawData := by simp [Elkies28.K28C014.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum017 ∈ Elkies28.K28C014.rawData := by simp [Elkies28.K28C014.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R014.datum015 (mem014 Elkies28.K28R014.datum015 hm0) ⟨2830, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R014.datum016 (mem014 Elkies28.K28R014.datum016 hm1) ⟨2831, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R014.datum017 (mem014 Elkies28.K28R014.datum017 hm2) ⟨2832, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134112

namespace Row134113
local instance : Fact (Nat.Prime 25919) := ⟨Elkies28.K28R014.datum020.prime⟩
noncomputable def split : SplitData 25919 where
  t0 := Elkies28.K28R014.datum020.translatedRoot
  t1 := Elkies28.K28R014.datum021.translatedRoot
  t2 := Elkies28.K28R014.datum022.translatedRoot
  exponent := Elkies28.K28R014.datum020.exponent
  root0 := Elkies28.K28R014.datum020.root
  root1 := Elkies28.K28R014.datum021.root
  root2 := Elkies28.K28R014.datum022.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134113)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2835, by decide⟩ ⟨2836, by decide⟩ ⟨2837, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134113) = [(2835, 2), (2836, 2), (2837, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum020 ∈ Elkies28.K28C014.rawData := by simp [Elkies28.K28C014.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum021 ∈ Elkies28.K28C014.rawData := by simp [Elkies28.K28C014.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum022 ∈ Elkies28.K28C014.rawData := by simp [Elkies28.K28C014.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R014.datum020 (mem014 Elkies28.K28R014.datum020 hm0) ⟨2835, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R014.datum021 (mem014 Elkies28.K28R014.datum021 hm1) ⟨2836, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R014.datum022 (mem014 Elkies28.K28R014.datum022 hm2) ⟨2837, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134113

namespace Row134114
local instance : Fact (Nat.Prime 25933) := ⟨Elkies28.K28R014.datum023.prime⟩
noncomputable def split : SplitData 25933 where
  t0 := Elkies28.K28R014.datum023.translatedRoot
  t1 := Elkies28.K28R014.datum024.translatedRoot
  t2 := Elkies28.K28R014.datum025.translatedRoot
  exponent := Elkies28.K28R014.datum023.exponent
  root0 := Elkies28.K28R014.datum023.root
  root1 := Elkies28.K28R014.datum024.root
  root2 := Elkies28.K28R014.datum025.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134114)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2838, by decide⟩ ⟨2839, by decide⟩ ⟨2840, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134114) = [(2838, 2), (2839, 2), (2840, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum023 ∈ Elkies28.K28C014.rawData := by simp [Elkies28.K28C014.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum024 ∈ Elkies28.K28C014.rawData := by simp [Elkies28.K28C014.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum025 ∈ Elkies28.K28C014.rawData := by simp [Elkies28.K28C014.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R014.datum023 (mem014 Elkies28.K28R014.datum023 hm0) ⟨2838, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R014.datum024 (mem014 Elkies28.K28R014.datum024 hm1) ⟨2839, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R014.datum025 (mem014 Elkies28.K28R014.datum025 hm2) ⟨2840, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134114

namespace Row134115
local instance : Fact (Nat.Prime 26053) := ⟨Elkies28.K28R014.datum034.prime⟩
noncomputable def split : SplitData 26053 where
  t0 := Elkies28.K28R014.datum034.translatedRoot
  t1 := Elkies28.K28R014.datum035.translatedRoot
  t2 := Elkies28.K28R014.datum036.translatedRoot
  exponent := Elkies28.K28R014.datum034.exponent
  root0 := Elkies28.K28R014.datum034.root
  root1 := Elkies28.K28R014.datum035.root
  root2 := Elkies28.K28R014.datum036.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134115)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2849, by decide⟩ ⟨2850, by decide⟩ ⟨2851, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134115) = [(2849, 2), (2850, 2), (2851, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum034 ∈ Elkies28.K28C014.rawData := by simp [Elkies28.K28C014.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum035 ∈ Elkies28.K28C014.rawData := by simp [Elkies28.K28C014.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum036 ∈ Elkies28.K28C014.rawData := by simp [Elkies28.K28C014.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R014.datum034 (mem014 Elkies28.K28R014.datum034 hm0) ⟨2849, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R014.datum035 (mem014 Elkies28.K28R014.datum035 hm1) ⟨2850, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R014.datum036 (mem014 Elkies28.K28R014.datum036 hm2) ⟨2851, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134115

namespace Row134116
local instance : Fact (Nat.Prime 26113) := ⟨Elkies28.K28R014.datum039.prime⟩
noncomputable def split : SplitData 26113 where
  t0 := Elkies28.K28R014.datum039.translatedRoot
  t1 := Elkies28.K28R014.datum040.translatedRoot
  t2 := Elkies28.K28R014.datum041.translatedRoot
  exponent := Elkies28.K28R014.datum039.exponent
  root0 := Elkies28.K28R014.datum039.root
  root1 := Elkies28.K28R014.datum040.root
  root2 := Elkies28.K28R014.datum041.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134116)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2854, by decide⟩ ⟨2855, by decide⟩ ⟨2856, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134116) = [(2854, 2), (2855, 2), (2856, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum039 ∈ Elkies28.K28C014.rawData := by simp [Elkies28.K28C014.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum040 ∈ Elkies28.K28C014.rawData := by simp [Elkies28.K28C014.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum041 ∈ Elkies28.K28C014.rawData := by simp [Elkies28.K28C014.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R014.datum039 (mem014 Elkies28.K28R014.datum039 hm0) ⟨2854, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R014.datum040 (mem014 Elkies28.K28R014.datum040 hm1) ⟨2855, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R014.datum041 (mem014 Elkies28.K28R014.datum041 hm2) ⟨2856, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134116

namespace Row134117
local instance : Fact (Nat.Prime 26141) := ⟨Elkies28.K28R014.datum043.prime⟩
noncomputable def split : SplitData 26141 where
  t0 := Elkies28.K28R014.datum043.translatedRoot
  t1 := Elkies28.K28R014.datum044.translatedRoot
  t2 := Elkies28.K28R014.datum045.translatedRoot
  exponent := Elkies28.K28R014.datum043.exponent
  root0 := Elkies28.K28R014.datum043.root
  root1 := Elkies28.K28R014.datum044.root
  root2 := Elkies28.K28R014.datum045.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134117)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2858, by decide⟩ ⟨2859, by decide⟩ ⟨2860, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134117) = [(2858, 2), (2859, 2), (2860, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum043 ∈ Elkies28.K28C014.rawData := by simp [Elkies28.K28C014.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum044 ∈ Elkies28.K28C014.rawData := by simp [Elkies28.K28C014.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum045 ∈ Elkies28.K28C014.rawData := by simp [Elkies28.K28C014.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R014.datum043 (mem014 Elkies28.K28R014.datum043 hm0) ⟨2858, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R014.datum044 (mem014 Elkies28.K28R014.datum044 hm1) ⟨2859, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R014.datum045 (mem014 Elkies28.K28R014.datum045 hm2) ⟨2860, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134117

namespace Row134118
local instance : Fact (Nat.Prime 26183) := ⟨Elkies28.K28R014.datum048.prime⟩
noncomputable def split : SplitData 26183 where
  t0 := Elkies28.K28R014.datum048.translatedRoot
  t1 := Elkies28.K28R014.datum049.translatedRoot
  t2 := Elkies28.K28R014.datum050.translatedRoot
  exponent := Elkies28.K28R014.datum048.exponent
  root0 := Elkies28.K28R014.datum048.root
  root1 := Elkies28.K28R014.datum049.root
  root2 := Elkies28.K28R014.datum050.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134118)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2863, by decide⟩ ⟨2864, by decide⟩ ⟨2865, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134118) = [(2863, 2), (2864, 2), (2865, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum048 ∈ Elkies28.K28C014.rawData := by simp [Elkies28.K28C014.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum049 ∈ Elkies28.K28C014.rawData := by simp [Elkies28.K28C014.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum050 ∈ Elkies28.K28C014.rawData := by simp [Elkies28.K28C014.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R014.datum048 (mem014 Elkies28.K28R014.datum048 hm0) ⟨2863, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R014.datum049 (mem014 Elkies28.K28R014.datum049 hm1) ⟨2864, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R014.datum050 (mem014 Elkies28.K28R014.datum050 hm2) ⟨2865, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134118

namespace Row134119
local instance : Fact (Nat.Prime 26387) := ⟨Elkies28.K28R014.datum063.prime⟩
noncomputable def split : SplitData 26387 where
  t0 := Elkies28.K28R014.datum063.translatedRoot
  t1 := Elkies28.K28R014.datum064.translatedRoot
  t2 := Elkies28.K28R014.datum065.translatedRoot
  exponent := Elkies28.K28R014.datum063.exponent
  root0 := Elkies28.K28R014.datum063.root
  root1 := Elkies28.K28R014.datum064.root
  root2 := Elkies28.K28R014.datum065.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134119)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2878, by decide⟩ ⟨2879, by decide⟩ ⟨2880, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134119) = [(2878, 2), (2879, 2), (2880, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum063 ∈ Elkies28.K28C014.rawData := by simp [Elkies28.K28C014.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum064 ∈ Elkies28.K28C014.rawData := by simp [Elkies28.K28C014.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum065 ∈ Elkies28.K28C014.rawData := by simp [Elkies28.K28C014.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R014.datum063 (mem014 Elkies28.K28R014.datum063 hm0) ⟨2878, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R014.datum064 (mem014 Elkies28.K28R014.datum064 hm1) ⟨2879, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R014.datum065 (mem014 Elkies28.K28R014.datum065 hm2) ⟨2880, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134119

namespace Row134120
local instance : Fact (Nat.Prime 26501) := ⟨Elkies28.K28R014.datum072.prime⟩
noncomputable def split : SplitData 26501 where
  t0 := Elkies28.K28R014.datum072.translatedRoot
  t1 := Elkies28.K28R014.datum073.translatedRoot
  t2 := Elkies28.K28R014.datum074.translatedRoot
  exponent := Elkies28.K28R014.datum072.exponent
  root0 := Elkies28.K28R014.datum072.root
  root1 := Elkies28.K28R014.datum073.root
  root2 := Elkies28.K28R014.datum074.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134120)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2887, by decide⟩ ⟨2888, by decide⟩ ⟨2889, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134120) = [(2887, 2), (2888, 2), (2889, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum072 ∈ Elkies28.K28C014.rawData := by simp [Elkies28.K28C014.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum073 ∈ Elkies28.K28C014.rawData := by simp [Elkies28.K28C014.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum074 ∈ Elkies28.K28C014.rawData := by simp [Elkies28.K28C014.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R014.datum072 (mem014 Elkies28.K28R014.datum072 hm0) ⟨2887, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R014.datum073 (mem014 Elkies28.K28R014.datum073 hm1) ⟨2888, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R014.datum074 (mem014 Elkies28.K28R014.datum074 hm2) ⟨2889, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134120

namespace Row134121
local instance : Fact (Nat.Prime 26627) := ⟨Elkies28.K28R014.datum080.prime⟩
noncomputable def split : SplitData 26627 where
  t0 := Elkies28.K28R014.datum080.translatedRoot
  t1 := Elkies28.K28R014.datum081.translatedRoot
  t2 := Elkies28.K28R014.datum082.translatedRoot
  exponent := Elkies28.K28R014.datum080.exponent
  root0 := Elkies28.K28R014.datum080.root
  root1 := Elkies28.K28R014.datum081.root
  root2 := Elkies28.K28R014.datum082.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134121)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2895, by decide⟩ ⟨2896, by decide⟩ ⟨2897, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134121) = [(2895, 2), (2896, 2), (2897, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum080 ∈ Elkies28.K28C014.rawData := by simp [Elkies28.K28C014.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum081 ∈ Elkies28.K28C014.rawData := by simp [Elkies28.K28C014.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum082 ∈ Elkies28.K28C014.rawData := by simp [Elkies28.K28C014.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R014.datum080 (mem014 Elkies28.K28R014.datum080 hm0) ⟨2895, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R014.datum081 (mem014 Elkies28.K28R014.datum081 hm1) ⟨2896, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R014.datum082 (mem014 Elkies28.K28R014.datum082 hm2) ⟨2897, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134121

namespace Row134122
local instance : Fact (Nat.Prime 26681) := ⟨Elkies28.K28R014.datum084.prime⟩
noncomputable def split : SplitData 26681 where
  t0 := Elkies28.K28R014.datum084.translatedRoot
  t1 := Elkies28.K28R014.datum085.translatedRoot
  t2 := Elkies28.K28R014.datum086.translatedRoot
  exponent := Elkies28.K28R014.datum084.exponent
  root0 := Elkies28.K28R014.datum084.root
  root1 := Elkies28.K28R014.datum085.root
  root2 := Elkies28.K28R014.datum086.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134122)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2899, by decide⟩ ⟨2900, by decide⟩ ⟨2901, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134122) = [(2899, 2), (2900, 2), (2901, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum084 ∈ Elkies28.K28C014.rawData := by simp [Elkies28.K28C014.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum085 ∈ Elkies28.K28C014.rawData := by simp [Elkies28.K28C014.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum086 ∈ Elkies28.K28C014.rawData := by simp [Elkies28.K28C014.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R014.datum084 (mem014 Elkies28.K28R014.datum084 hm0) ⟨2899, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R014.datum085 (mem014 Elkies28.K28R014.datum085 hm1) ⟨2900, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R014.datum086 (mem014 Elkies28.K28R014.datum086 hm2) ⟨2901, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134122

namespace Row134123
local instance : Fact (Nat.Prime 26759) := ⟨Elkies28.K28R014.datum095.prime⟩
noncomputable def split : SplitData 26759 where
  t0 := Elkies28.K28R014.datum095.translatedRoot
  t1 := Elkies28.K28R014.datum096.translatedRoot
  t2 := Elkies28.K28R014.datum097.translatedRoot
  exponent := Elkies28.K28R014.datum095.exponent
  root0 := Elkies28.K28R014.datum095.root
  root1 := Elkies28.K28R014.datum096.root
  root2 := Elkies28.K28R014.datum097.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134123)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2910, by decide⟩ ⟨2911, by decide⟩ ⟨2912, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134123) = [(2910, 2), (2911, 2), (2912, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum095 ∈ Elkies28.K28C014.rawData := by simp [Elkies28.K28C014.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum096 ∈ Elkies28.K28C014.rawData := by simp [Elkies28.K28C014.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum097 ∈ Elkies28.K28C014.rawData := by simp [Elkies28.K28C014.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R014.datum095 (mem014 Elkies28.K28R014.datum095 hm0) ⟨2910, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R014.datum096 (mem014 Elkies28.K28R014.datum096 hm1) ⟨2911, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R014.datum097 (mem014 Elkies28.K28R014.datum097 hm2) ⟨2912, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134123

namespace Row134124
local instance : Fact (Nat.Prime 26981) := ⟨Elkies28.K28R014.datum108.prime⟩
noncomputable def split : SplitData 26981 where
  t0 := Elkies28.K28R014.datum108.translatedRoot
  t1 := Elkies28.K28R014.datum109.translatedRoot
  t2 := Elkies28.K28R014.datum110.translatedRoot
  exponent := Elkies28.K28R014.datum108.exponent
  root0 := Elkies28.K28R014.datum108.root
  root1 := Elkies28.K28R014.datum109.root
  root2 := Elkies28.K28R014.datum110.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134124)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2923, by decide⟩ ⟨2924, by decide⟩ ⟨2925, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134124) = [(2923, 2), (2924, 2), (2925, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum108 ∈ Elkies28.K28C014.rawData := by simp [Elkies28.K28C014.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum109 ∈ Elkies28.K28C014.rawData := by simp [Elkies28.K28C014.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum110 ∈ Elkies28.K28C014.rawData := by simp [Elkies28.K28C014.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R014.datum108 (mem014 Elkies28.K28R014.datum108 hm0) ⟨2923, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R014.datum109 (mem014 Elkies28.K28R014.datum109 hm1) ⟨2924, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R014.datum110 (mem014 Elkies28.K28R014.datum110 hm2) ⟨2925, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134124

namespace Row134125
local instance : Fact (Nat.Prime 26993) := ⟨Elkies28.K28R014.datum111.prime⟩
noncomputable def split : SplitData 26993 where
  t0 := Elkies28.K28R014.datum111.translatedRoot
  t1 := Elkies28.K28R014.datum112.translatedRoot
  t2 := Elkies28.K28R014.datum113.translatedRoot
  exponent := Elkies28.K28R014.datum111.exponent
  root0 := Elkies28.K28R014.datum111.root
  root1 := Elkies28.K28R014.datum112.root
  root2 := Elkies28.K28R014.datum113.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134125)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2926, by decide⟩ ⟨2927, by decide⟩ ⟨2928, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134125) = [(2926, 2), (2927, 2), (2928, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum111 ∈ Elkies28.K28C014.rawData := by simp [Elkies28.K28C014.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum112 ∈ Elkies28.K28C014.rawData := by simp [Elkies28.K28C014.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum113 ∈ Elkies28.K28C014.rawData := by simp [Elkies28.K28C014.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R014.datum111 (mem014 Elkies28.K28R014.datum111 hm0) ⟨2926, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R014.datum112 (mem014 Elkies28.K28R014.datum112 hm1) ⟨2927, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R014.datum113 (mem014 Elkies28.K28R014.datum113 hm2) ⟨2928, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134125

namespace Row134126
local instance : Fact (Nat.Prime 27059) := ⟨Elkies28.K28R014.datum116.prime⟩
noncomputable def split : SplitData 27059 where
  t0 := Elkies28.K28R014.datum116.translatedRoot
  t1 := Elkies28.K28R014.datum117.translatedRoot
  t2 := Elkies28.K28R014.datum118.translatedRoot
  exponent := Elkies28.K28R014.datum116.exponent
  root0 := Elkies28.K28R014.datum116.root
  root1 := Elkies28.K28R014.datum117.root
  root2 := Elkies28.K28R014.datum118.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134126)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2931, by decide⟩ ⟨2932, by decide⟩ ⟨2933, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134126) = [(2931, 2), (2932, 2), (2933, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum116 ∈ Elkies28.K28C014.rawData := by simp [Elkies28.K28C014.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum117 ∈ Elkies28.K28C014.rawData := by simp [Elkies28.K28C014.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum118 ∈ Elkies28.K28C014.rawData := by simp [Elkies28.K28C014.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R014.datum116 (mem014 Elkies28.K28R014.datum116 hm0) ⟨2931, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R014.datum117 (mem014 Elkies28.K28R014.datum117 hm1) ⟨2932, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R014.datum118 (mem014 Elkies28.K28R014.datum118 hm2) ⟨2933, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134126

namespace Row134127
local instance : Fact (Nat.Prime 27061) := ⟨Elkies28.K28R014.datum119.prime⟩
noncomputable def split : SplitData 27061 where
  t0 := Elkies28.K28R014.datum119.translatedRoot
  t1 := Elkies28.K28R014.datum120.translatedRoot
  t2 := Elkies28.K28R014.datum121.translatedRoot
  exponent := Elkies28.K28R014.datum119.exponent
  root0 := Elkies28.K28R014.datum119.root
  root1 := Elkies28.K28R014.datum120.root
  root2 := Elkies28.K28R014.datum121.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134127)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2934, by decide⟩ ⟨2935, by decide⟩ ⟨2936, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134127) = [(2934, 2), (2935, 2), (2936, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum119 ∈ Elkies28.K28C014.rawData := by simp [Elkies28.K28C014.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum120 ∈ Elkies28.K28C014.rawData := by simp [Elkies28.K28C014.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum121 ∈ Elkies28.K28C014.rawData := by simp [Elkies28.K28C014.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R014.datum119 (mem014 Elkies28.K28R014.datum119 hm0) ⟨2934, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R014.datum120 (mem014 Elkies28.K28R014.datum120 hm1) ⟨2935, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R014.datum121 (mem014 Elkies28.K28R014.datum121 hm2) ⟨2936, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134127

namespace Row134128
local instance : Fact (Nat.Prime 27103) := ⟨Elkies28.K28R014.datum126.prime⟩
noncomputable def split : SplitData 27103 where
  t0 := Elkies28.K28R014.datum126.translatedRoot
  t1 := Elkies28.K28R014.datum127.translatedRoot
  t2 := Elkies28.K28R014.datum128.translatedRoot
  exponent := Elkies28.K28R014.datum126.exponent
  root0 := Elkies28.K28R014.datum126.root
  root1 := Elkies28.K28R014.datum127.root
  root2 := Elkies28.K28R014.datum128.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134128)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2941, by decide⟩ ⟨2942, by decide⟩ ⟨2943, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134128) = [(2941, 2), (2942, 2), (2943, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum126 ∈ Elkies28.K28C014.rawData := by simp [Elkies28.K28C014.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum127 ∈ Elkies28.K28C014.rawData := by simp [Elkies28.K28C014.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum128 ∈ Elkies28.K28C014.rawData := by simp [Elkies28.K28C014.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R014.datum126 (mem014 Elkies28.K28R014.datum126 hm0) ⟨2941, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R014.datum127 (mem014 Elkies28.K28R014.datum127 hm1) ⟨2942, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R014.datum128 (mem014 Elkies28.K28R014.datum128 hm2) ⟨2943, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134128

namespace Row134129
local instance : Fact (Nat.Prime 27367) := ⟨Elkies28.K28R014.datum144.prime⟩
noncomputable def split : SplitData 27367 where
  t0 := Elkies28.K28R014.datum144.translatedRoot
  t1 := Elkies28.K28R014.datum145.translatedRoot
  t2 := Elkies28.K28R014.datum146.translatedRoot
  exponent := Elkies28.K28R014.datum144.exponent
  root0 := Elkies28.K28R014.datum144.root
  root1 := Elkies28.K28R014.datum145.root
  root2 := Elkies28.K28R014.datum146.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134129)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2959, by decide⟩ ⟨2960, by decide⟩ ⟨2961, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134129) = [(2959, 2), (2960, 2), (2961, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum144 ∈ Elkies28.K28C014.rawData := by simp [Elkies28.K28C014.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum145 ∈ Elkies28.K28C014.rawData := by simp [Elkies28.K28C014.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum146 ∈ Elkies28.K28C014.rawData := by simp [Elkies28.K28C014.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R014.datum144 (mem014 Elkies28.K28R014.datum144 hm0) ⟨2959, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R014.datum145 (mem014 Elkies28.K28R014.datum145 hm1) ⟨2960, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R014.datum146 (mem014 Elkies28.K28R014.datum146 hm2) ⟨2961, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134129

namespace Row134130
local instance : Fact (Nat.Prime 27409) := ⟨Elkies28.K28R014.datum148.prime⟩
noncomputable def split : SplitData 27409 where
  t0 := Elkies28.K28R014.datum148.translatedRoot
  t1 := Elkies28.K28R014.datum149.translatedRoot
  t2 := Elkies28.K28R014.datum150.translatedRoot
  exponent := Elkies28.K28R014.datum148.exponent
  root0 := Elkies28.K28R014.datum148.root
  root1 := Elkies28.K28R014.datum149.root
  root2 := Elkies28.K28R014.datum150.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134130)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2963, by decide⟩ ⟨2964, by decide⟩ ⟨2965, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134130) = [(2963, 2), (2964, 2), (2965, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum148 ∈ Elkies28.K28C014.rawData := by simp [Elkies28.K28C014.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum149 ∈ Elkies28.K28C014.rawData := by simp [Elkies28.K28C014.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum150 ∈ Elkies28.K28C014.rawData := by simp [Elkies28.K28C014.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R014.datum148 (mem014 Elkies28.K28R014.datum148 hm0) ⟨2963, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R014.datum149 (mem014 Elkies28.K28R014.datum149 hm1) ⟨2964, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R014.datum150 (mem014 Elkies28.K28R014.datum150 hm2) ⟨2965, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134130

namespace Row134131
local instance : Fact (Nat.Prime 27541) := ⟨Elkies28.K28R014.datum158.prime⟩
noncomputable def split : SplitData 27541 where
  t0 := Elkies28.K28R014.datum158.translatedRoot
  t1 := Elkies28.K28R014.datum159.translatedRoot
  t2 := Elkies28.K28R014.datum160.translatedRoot
  exponent := Elkies28.K28R014.datum158.exponent
  root0 := Elkies28.K28R014.datum158.root
  root1 := Elkies28.K28R014.datum159.root
  root2 := Elkies28.K28R014.datum160.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134131)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2973, by decide⟩ ⟨2974, by decide⟩ ⟨2975, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134131) = [(2973, 2), (2974, 2), (2975, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum158 ∈ Elkies28.K28C014.rawData := by simp [Elkies28.K28C014.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum159 ∈ Elkies28.K28C014.rawData := by simp [Elkies28.K28C014.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum160 ∈ Elkies28.K28C014.rawData := by simp [Elkies28.K28C014.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R014.datum158 (mem014 Elkies28.K28R014.datum158 hm0) ⟨2973, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R014.datum159 (mem014 Elkies28.K28R014.datum159 hm1) ⟨2974, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R014.datum160 (mem014 Elkies28.K28R014.datum160 hm2) ⟨2975, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134131

namespace Row134132
local instance : Fact (Nat.Prime 27581) := ⟨Elkies28.K28R014.datum162.prime⟩
noncomputable def split : SplitData 27581 where
  t0 := Elkies28.K28R014.datum162.translatedRoot
  t1 := Elkies28.K28R014.datum163.translatedRoot
  t2 := Elkies28.K28R014.datum164.translatedRoot
  exponent := Elkies28.K28R014.datum162.exponent
  root0 := Elkies28.K28R014.datum162.root
  root1 := Elkies28.K28R014.datum163.root
  root2 := Elkies28.K28R014.datum164.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134132)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2977, by decide⟩ ⟨2978, by decide⟩ ⟨2979, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134132) = [(2977, 2), (2978, 2), (2979, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum162 ∈ Elkies28.K28C014.rawData := by simp [Elkies28.K28C014.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum163 ∈ Elkies28.K28C014.rawData := by simp [Elkies28.K28C014.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum164 ∈ Elkies28.K28C014.rawData := by simp [Elkies28.K28C014.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R014.datum162 (mem014 Elkies28.K28R014.datum162 hm0) ⟨2977, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R014.datum163 (mem014 Elkies28.K28R014.datum163 hm1) ⟨2978, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R014.datum164 (mem014 Elkies28.K28R014.datum164 hm2) ⟨2979, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134132

namespace Row134133
local instance : Fact (Nat.Prime 27611) := ⟨Elkies28.K28R014.datum166.prime⟩
noncomputable def split : SplitData 27611 where
  t0 := Elkies28.K28R014.datum166.translatedRoot
  t1 := Elkies28.K28R014.datum167.translatedRoot
  t2 := Elkies28.K28R014.datum168.translatedRoot
  exponent := Elkies28.K28R014.datum166.exponent
  root0 := Elkies28.K28R014.datum166.root
  root1 := Elkies28.K28R014.datum167.root
  root2 := Elkies28.K28R014.datum168.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134133)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2981, by decide⟩ ⟨2982, by decide⟩ ⟨2983, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134133) = [(2981, 2), (2982, 2), (2983, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum166 ∈ Elkies28.K28C014.rawData := by simp [Elkies28.K28C014.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum167 ∈ Elkies28.K28C014.rawData := by simp [Elkies28.K28C014.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum168 ∈ Elkies28.K28C014.rawData := by simp [Elkies28.K28C014.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R014.datum166 (mem014 Elkies28.K28R014.datum166 hm0) ⟨2981, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R014.datum167 (mem014 Elkies28.K28R014.datum167 hm1) ⟨2982, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R014.datum168 (mem014 Elkies28.K28R014.datum168 hm2) ⟨2983, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134133

namespace Row134134
local instance : Fact (Nat.Prime 27749) := ⟨Elkies28.K28R014.datum177.prime⟩
noncomputable def split : SplitData 27749 where
  t0 := Elkies28.K28R014.datum177.translatedRoot
  t1 := Elkies28.K28R014.datum178.translatedRoot
  t2 := Elkies28.K28R014.datum179.translatedRoot
  exponent := Elkies28.K28R014.datum177.exponent
  root0 := Elkies28.K28R014.datum177.root
  root1 := Elkies28.K28R014.datum178.root
  root2 := Elkies28.K28R014.datum179.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134134)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2992, by decide⟩ ⟨2993, by decide⟩ ⟨2994, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134134) = [(2992, 2), (2993, 2), (2994, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum177 ∈ Elkies28.K28C014.rawData := by simp [Elkies28.K28C014.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum178 ∈ Elkies28.K28C014.rawData := by simp [Elkies28.K28C014.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum179 ∈ Elkies28.K28C014.rawData := by simp [Elkies28.K28C014.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R014.datum177 (mem014 Elkies28.K28R014.datum177 hm0) ⟨2992, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R014.datum178 (mem014 Elkies28.K28R014.datum178 hm1) ⟨2993, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R014.datum179 (mem014 Elkies28.K28R014.datum179 hm2) ⟨2994, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134134

namespace Row134135
local instance : Fact (Nat.Prime 27809) := ⟨Elkies28.K28R014.datum183.prime⟩
noncomputable def split : SplitData 27809 where
  t0 := Elkies28.K28R014.datum183.translatedRoot
  t1 := Elkies28.K28R014.datum184.translatedRoot
  t2 := Elkies28.K28R014.datum185.translatedRoot
  exponent := Elkies28.K28R014.datum183.exponent
  root0 := Elkies28.K28R014.datum183.root
  root1 := Elkies28.K28R014.datum184.root
  root2 := Elkies28.K28R014.datum185.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134135)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2998, by decide⟩ ⟨2999, by decide⟩ ⟨3000, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134135) = [(2998, 2), (2999, 2), (3000, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum183 ∈ Elkies28.K28C014.rawData := by simp [Elkies28.K28C014.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum184 ∈ Elkies28.K28C014.rawData := by simp [Elkies28.K28C014.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum185 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R014.datum183 (mem014 Elkies28.K28R014.datum183 hm0) ⟨2998, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R014.datum184 (mem014 Elkies28.K28R014.datum184 hm1) ⟨2999, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R014.datum185 (mem015 Elkies28.K28R014.datum185 hm2) ⟨3000, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134135

namespace Row134136
local instance : Fact (Nat.Prime 27893) := ⟨Elkies28.K28R014.datum190.prime⟩
noncomputable def split : SplitData 27893 where
  t0 := Elkies28.K28R014.datum190.translatedRoot
  t1 := Elkies28.K28R014.datum191.translatedRoot
  t2 := Elkies28.K28R014.datum192.translatedRoot
  exponent := Elkies28.K28R014.datum190.exponent
  root0 := Elkies28.K28R014.datum190.root
  root1 := Elkies28.K28R014.datum191.root
  root2 := Elkies28.K28R014.datum192.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134136)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3005, by decide⟩ ⟨3006, by decide⟩ ⟨3007, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134136) = [(3005, 2), (3006, 2), (3007, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum190 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum191 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum192 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R014.datum190 (mem015 Elkies28.K28R014.datum190 hm0) ⟨3005, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R014.datum191 (mem015 Elkies28.K28R014.datum191 hm1) ⟨3006, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R014.datum192 (mem015 Elkies28.K28R014.datum192 hm2) ⟨3007, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134136

namespace Row134137
local instance : Fact (Nat.Prime 28031) := ⟨Elkies28.K28R015.datum003.prime⟩
noncomputable def split : SplitData 28031 where
  t0 := Elkies28.K28R015.datum003.translatedRoot
  t1 := Elkies28.K28R015.datum004.translatedRoot
  t2 := Elkies28.K28R015.datum005.translatedRoot
  exponent := Elkies28.K28R015.datum003.exponent
  root0 := Elkies28.K28R015.datum003.root
  root1 := Elkies28.K28R015.datum004.root
  root2 := Elkies28.K28R015.datum005.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134137)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3018, by decide⟩ ⟨3019, by decide⟩ ⟨3020, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134137) = [(3018, 2), (3019, 2), (3020, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum003 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum004 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum005 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R015.datum003 (mem015 Elkies28.K28R015.datum003 hm0) ⟨3018, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R015.datum004 (mem015 Elkies28.K28R015.datum004 hm1) ⟨3019, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R015.datum005 (mem015 Elkies28.K28R015.datum005 hm2) ⟨3020, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134137

namespace Row134138
local instance : Fact (Nat.Prime 28081) := ⟨Elkies28.K28R015.datum008.prime⟩
noncomputable def split : SplitData 28081 where
  t0 := Elkies28.K28R015.datum008.translatedRoot
  t1 := Elkies28.K28R015.datum009.translatedRoot
  t2 := Elkies28.K28R015.datum010.translatedRoot
  exponent := Elkies28.K28R015.datum008.exponent
  root0 := Elkies28.K28R015.datum008.root
  root1 := Elkies28.K28R015.datum009.root
  root2 := Elkies28.K28R015.datum010.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134138)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3023, by decide⟩ ⟨3024, by decide⟩ ⟨3025, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134138) = [(3023, 2), (3024, 2), (3025, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum008 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum009 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum010 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R015.datum008 (mem015 Elkies28.K28R015.datum008 hm0) ⟨3023, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R015.datum009 (mem015 Elkies28.K28R015.datum009 hm1) ⟨3024, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R015.datum010 (mem015 Elkies28.K28R015.datum010 hm2) ⟨3025, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134138

namespace Row134139
local instance : Fact (Nat.Prime 28279) := ⟨Elkies28.K28R015.datum023.prime⟩
noncomputable def split : SplitData 28279 where
  t0 := Elkies28.K28R015.datum023.translatedRoot
  t1 := Elkies28.K28R015.datum024.translatedRoot
  t2 := Elkies28.K28R015.datum025.translatedRoot
  exponent := Elkies28.K28R015.datum023.exponent
  root0 := Elkies28.K28R015.datum023.root
  root1 := Elkies28.K28R015.datum024.root
  root2 := Elkies28.K28R015.datum025.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134139)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3038, by decide⟩ ⟨3039, by decide⟩ ⟨3040, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134139) = [(3038, 2), (3039, 2), (3040, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum023 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum024 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum025 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R015.datum023 (mem015 Elkies28.K28R015.datum023 hm0) ⟨3038, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R015.datum024 (mem015 Elkies28.K28R015.datum024 hm1) ⟨3039, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R015.datum025 (mem015 Elkies28.K28R015.datum025 hm2) ⟨3040, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134139

namespace Row134140
local instance : Fact (Nat.Prime 28309) := ⟨Elkies28.K28R015.datum030.prime⟩
noncomputable def split : SplitData 28309 where
  t0 := Elkies28.K28R015.datum030.translatedRoot
  t1 := Elkies28.K28R015.datum031.translatedRoot
  t2 := Elkies28.K28R015.datum032.translatedRoot
  exponent := Elkies28.K28R015.datum030.exponent
  root0 := Elkies28.K28R015.datum030.root
  root1 := Elkies28.K28R015.datum031.root
  root2 := Elkies28.K28R015.datum032.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134140)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3045, by decide⟩ ⟨3046, by decide⟩ ⟨3047, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134140) = [(3045, 2), (3046, 2), (3047, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum030 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum031 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum032 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R015.datum030 (mem015 Elkies28.K28R015.datum030 hm0) ⟨3045, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R015.datum031 (mem015 Elkies28.K28R015.datum031 hm1) ⟨3046, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R015.datum032 (mem015 Elkies28.K28R015.datum032 hm2) ⟨3047, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134140

namespace Row134141
local instance : Fact (Nat.Prime 28319) := ⟨Elkies28.K28R015.datum033.prime⟩
noncomputable def split : SplitData 28319 where
  t0 := Elkies28.K28R015.datum033.translatedRoot
  t1 := Elkies28.K28R015.datum034.translatedRoot
  t2 := Elkies28.K28R015.datum035.translatedRoot
  exponent := Elkies28.K28R015.datum033.exponent
  root0 := Elkies28.K28R015.datum033.root
  root1 := Elkies28.K28R015.datum034.root
  root2 := Elkies28.K28R015.datum035.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134141)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3048, by decide⟩ ⟨3049, by decide⟩ ⟨3050, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134141) = [(3048, 2), (3049, 2), (3050, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum033 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum034 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum035 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R015.datum033 (mem015 Elkies28.K28R015.datum033 hm0) ⟨3048, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R015.datum034 (mem015 Elkies28.K28R015.datum034 hm1) ⟨3049, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R015.datum035 (mem015 Elkies28.K28R015.datum035 hm2) ⟨3050, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134141

namespace Row134142
local instance : Fact (Nat.Prime 28493) := ⟨Elkies28.K28R015.datum044.prime⟩
noncomputable def split : SplitData 28493 where
  t0 := Elkies28.K28R015.datum044.translatedRoot
  t1 := Elkies28.K28R015.datum045.translatedRoot
  t2 := Elkies28.K28R015.datum046.translatedRoot
  exponent := Elkies28.K28R015.datum044.exponent
  root0 := Elkies28.K28R015.datum044.root
  root1 := Elkies28.K28R015.datum045.root
  root2 := Elkies28.K28R015.datum046.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134142)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3059, by decide⟩ ⟨3060, by decide⟩ ⟨3061, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134142) = [(3059, 2), (3060, 2), (3061, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum044 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum045 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum046 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R015.datum044 (mem015 Elkies28.K28R015.datum044 hm0) ⟨3059, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R015.datum045 (mem015 Elkies28.K28R015.datum045 hm1) ⟨3060, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R015.datum046 (mem015 Elkies28.K28R015.datum046 hm2) ⟨3061, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134142

namespace Row134143
local instance : Fact (Nat.Prime 28541) := ⟨Elkies28.K28R015.datum048.prime⟩
noncomputable def split : SplitData 28541 where
  t0 := Elkies28.K28R015.datum048.translatedRoot
  t1 := Elkies28.K28R015.datum049.translatedRoot
  t2 := Elkies28.K28R015.datum050.translatedRoot
  exponent := Elkies28.K28R015.datum048.exponent
  root0 := Elkies28.K28R015.datum048.root
  root1 := Elkies28.K28R015.datum049.root
  root2 := Elkies28.K28R015.datum050.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134143)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3063, by decide⟩ ⟨3064, by decide⟩ ⟨3065, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134143) = [(3063, 2), (3064, 2), (3065, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum048 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum049 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum050 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R015.datum048 (mem015 Elkies28.K28R015.datum048 hm0) ⟨3063, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R015.datum049 (mem015 Elkies28.K28R015.datum049 hm1) ⟨3064, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R015.datum050 (mem015 Elkies28.K28R015.datum050 hm2) ⟨3065, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134143

namespace Row134144
local instance : Fact (Nat.Prime 28547) := ⟨Elkies28.K28R015.datum051.prime⟩
noncomputable def split : SplitData 28547 where
  t0 := Elkies28.K28R015.datum051.translatedRoot
  t1 := Elkies28.K28R015.datum052.translatedRoot
  t2 := Elkies28.K28R015.datum053.translatedRoot
  exponent := Elkies28.K28R015.datum051.exponent
  root0 := Elkies28.K28R015.datum051.root
  root1 := Elkies28.K28R015.datum052.root
  root2 := Elkies28.K28R015.datum053.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134144)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨3066, by decide⟩ ⟨3067, by decide⟩ ⟨3068, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134144) = [(3066, 2), (3067, 2), (3068, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum051 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum052 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum053 ∈ Elkies28.K28C015.rawData := by simp [Elkies28.K28C015.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R015.datum051 (mem015 Elkies28.K28R015.datum051 hm0) ⟨3066, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R015.datum052 (mem015 Elkies28.K28R015.datum052 hm1) ⟨3067, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R015.datum053 (mem015 Elkies28.K28R015.datum053 hm2) ⟨3068, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134144

def part000 : List (Fin 149155) := [rowFin 134045, rowFin 134046, rowFin 134047, rowFin 134048, rowFin 134049, rowFin 134050, rowFin 134051, rowFin 134052, rowFin 134053, rowFin 134054]

def part001 : List (Fin 149155) := [rowFin 134055, rowFin 134056, rowFin 134057, rowFin 134058, rowFin 134059, rowFin 134060, rowFin 134061, rowFin 134062, rowFin 134063, rowFin 134064]

def part002 : List (Fin 149155) := [rowFin 134065, rowFin 134066, rowFin 134067, rowFin 134068, rowFin 134069, rowFin 134070, rowFin 134071, rowFin 134072, rowFin 134073, rowFin 134074]

def part003 : List (Fin 149155) := [rowFin 134075, rowFin 134076, rowFin 134077, rowFin 134078, rowFin 134079, rowFin 134080, rowFin 134081, rowFin 134082, rowFin 134083, rowFin 134084]

def part004 : List (Fin 149155) := [rowFin 134085, rowFin 134086, rowFin 134087, rowFin 134088, rowFin 134089, rowFin 134090, rowFin 134091, rowFin 134092, rowFin 134093, rowFin 134094]

def part005 : List (Fin 149155) := [rowFin 134095, rowFin 134096, rowFin 134097, rowFin 134098, rowFin 134099, rowFin 134100, rowFin 134101, rowFin 134102, rowFin 134103, rowFin 134104]

def part006 : List (Fin 149155) := [rowFin 134105, rowFin 134106, rowFin 134107, rowFin 134108, rowFin 134109, rowFin 134110, rowFin 134111, rowFin 134112, rowFin 134113, rowFin 134114]

def part007 : List (Fin 149155) := [rowFin 134115, rowFin 134116, rowFin 134117, rowFin 134118, rowFin 134119, rowFin 134120, rowFin 134121, rowFin 134122, rowFin 134123, rowFin 134124]

def part008 : List (Fin 149155) := [rowFin 134125, rowFin 134126, rowFin 134127, rowFin 134128, rowFin 134129, rowFin 134130, rowFin 134131, rowFin 134132, rowFin 134133, rowFin 134134]

def part009 : List (Fin 149155) := [rowFin 134135, rowFin 134136, rowFin 134137, rowFin 134138, rowFin 134139, rowFin 134140, rowFin 134141, rowFin 134142, rowFin 134143, rowFin 134144]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134045.done (And.intro Row134046.done (And.intro Row134047.done (And.intro Row134048.done (And.intro Row134049.done (And.intro Row134050.done (And.intro Row134051.done (And.intro Row134052.done (And.intro Row134053.done (Row134054.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134055.done (And.intro Row134056.done (And.intro Row134057.done (And.intro Row134058.done (And.intro Row134059.done (And.intro Row134060.done (And.intro Row134061.done (And.intro Row134062.done (And.intro Row134063.done (Row134064.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134065.done (And.intro Row134066.done (And.intro Row134067.done (And.intro Row134068.done (And.intro Row134069.done (And.intro Row134070.done (And.intro Row134071.done (And.intro Row134072.done (And.intro Row134073.done (Row134074.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134075.done (And.intro Row134076.done (And.intro Row134077.done (And.intro Row134078.done (And.intro Row134079.done (And.intro Row134080.done (And.intro Row134081.done (And.intro Row134082.done (And.intro Row134083.done (Row134084.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134085.done (And.intro Row134086.done (And.intro Row134087.done (And.intro Row134088.done (And.intro Row134089.done (And.intro Row134090.done (And.intro Row134091.done (And.intro Row134092.done (And.intro Row134093.done (Row134094.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134095.done (And.intro Row134096.done (And.intro Row134097.done (And.intro Row134098.done (And.intro Row134099.done (And.intro Row134100.done (And.intro Row134101.done (And.intro Row134102.done (And.intro Row134103.done (Row134104.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134105.done (And.intro Row134106.done (And.intro Row134107.done (And.intro Row134108.done (And.intro Row134109.done (And.intro Row134110.done (And.intro Row134111.done (And.intro Row134112.done (And.intro Row134113.done (Row134114.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134115.done (And.intro Row134116.done (And.intro Row134117.done (And.intro Row134118.done (And.intro Row134119.done (And.intro Row134120.done (And.intro Row134121.done (And.intro Row134122.done (And.intro Row134123.done (Row134124.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134125.done (And.intro Row134126.done (And.intro Row134127.done (And.intro Row134128.done (And.intro Row134129.done (And.intro Row134130.done (And.intro Row134131.done (And.intro Row134132.done (And.intro Row134133.done (Row134134.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134135.done (And.intro Row134136.done (And.intro Row134137.done (And.intro Row134138.done (And.intro Row134139.done (And.intro Row134140.done (And.intro Row134141.done (And.intro Row134142.done (And.intro Row134143.done (Row134144.done)))))))))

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
end Elkies28.ScalarShards.G004
