import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28R048
import roots.K28R049
import roots.K28R050
import roots.K28R051

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G017
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem048 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C048.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N006.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))))))))))))))))

private lemma mem049 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C049.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N006.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))

private lemma mem050 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C050.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N006.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))

private lemma mem051 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C051.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N006.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))

namespace Row135248
local instance : Fact (Nat.Prime 100937) := ⟨Elkies28.K28R048.datum028.prime⟩
noncomputable def split : SplitData 100937 where
  t0 := Elkies28.K28R048.datum028.translatedRoot
  t1 := Elkies28.K28R048.datum029.translatedRoot
  t2 := Elkies28.K28R048.datum030.translatedRoot
  exponent := Elkies28.K28R048.datum028.exponent
  root0 := Elkies28.K28R048.datum028.root
  root1 := Elkies28.K28R048.datum029.root
  root2 := Elkies28.K28R048.datum030.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135248)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9645, by decide⟩ ⟨9646, by decide⟩ ⟨9647, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135248) = [(9645, 2), (9646, 2), (9647, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum028 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum029 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum030 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R048.datum028 (mem048 Elkies28.K28R048.datum028 hm0) ⟨9645, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R048.datum029 (mem048 Elkies28.K28R048.datum029 hm1) ⟨9646, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R048.datum030 (mem048 Elkies28.K28R048.datum030 hm2) ⟨9647, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135248

namespace Row135249
local instance : Fact (Nat.Prime 100987) := ⟨Elkies28.K28R048.datum031.prime⟩
noncomputable def split : SplitData 100987 where
  t0 := Elkies28.K28R048.datum031.translatedRoot
  t1 := Elkies28.K28R048.datum032.translatedRoot
  t2 := Elkies28.K28R048.datum033.translatedRoot
  exponent := Elkies28.K28R048.datum031.exponent
  root0 := Elkies28.K28R048.datum031.root
  root1 := Elkies28.K28R048.datum032.root
  root2 := Elkies28.K28R048.datum033.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135249)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9648, by decide⟩ ⟨9649, by decide⟩ ⟨9650, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135249) = [(9648, 2), (9649, 2), (9650, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum031 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum032 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum033 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R048.datum031 (mem048 Elkies28.K28R048.datum031 hm0) ⟨9648, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R048.datum032 (mem048 Elkies28.K28R048.datum032 hm1) ⟨9649, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R048.datum033 (mem048 Elkies28.K28R048.datum033 hm2) ⟨9650, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135249

namespace Row135250
local instance : Fact (Nat.Prime 101021) := ⟨Elkies28.K28R048.datum035.prime⟩
noncomputable def split : SplitData 101021 where
  t0 := Elkies28.K28R048.datum035.translatedRoot
  t1 := Elkies28.K28R048.datum036.translatedRoot
  t2 := Elkies28.K28R048.datum037.translatedRoot
  exponent := Elkies28.K28R048.datum035.exponent
  root0 := Elkies28.K28R048.datum035.root
  root1 := Elkies28.K28R048.datum036.root
  root2 := Elkies28.K28R048.datum037.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135250)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9652, by decide⟩ ⟨9653, by decide⟩ ⟨9654, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135250) = [(9652, 2), (9653, 2), (9654, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum035 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum036 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum037 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R048.datum035 (mem048 Elkies28.K28R048.datum035 hm0) ⟨9652, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R048.datum036 (mem048 Elkies28.K28R048.datum036 hm1) ⟨9653, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R048.datum037 (mem048 Elkies28.K28R048.datum037 hm2) ⟨9654, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135250

namespace Row135251
local instance : Fact (Nat.Prime 101027) := ⟨Elkies28.K28R048.datum038.prime⟩
noncomputable def split : SplitData 101027 where
  t0 := Elkies28.K28R048.datum038.translatedRoot
  t1 := Elkies28.K28R048.datum039.translatedRoot
  t2 := Elkies28.K28R048.datum040.translatedRoot
  exponent := Elkies28.K28R048.datum038.exponent
  root0 := Elkies28.K28R048.datum038.root
  root1 := Elkies28.K28R048.datum039.root
  root2 := Elkies28.K28R048.datum040.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135251)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9655, by decide⟩ ⟨9656, by decide⟩ ⟨9657, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135251) = [(9655, 2), (9656, 2), (9657, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum038 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum039 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum040 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R048.datum038 (mem048 Elkies28.K28R048.datum038 hm0) ⟨9655, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R048.datum039 (mem048 Elkies28.K28R048.datum039 hm1) ⟨9656, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R048.datum040 (mem048 Elkies28.K28R048.datum040 hm2) ⟨9657, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135251

namespace Row135252
local instance : Fact (Nat.Prime 101051) := ⟨Elkies28.K28R048.datum041.prime⟩
noncomputable def split : SplitData 101051 where
  t0 := Elkies28.K28R048.datum041.translatedRoot
  t1 := Elkies28.K28R048.datum042.translatedRoot
  t2 := Elkies28.K28R048.datum043.translatedRoot
  exponent := Elkies28.K28R048.datum041.exponent
  root0 := Elkies28.K28R048.datum041.root
  root1 := Elkies28.K28R048.datum042.root
  root2 := Elkies28.K28R048.datum043.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135252)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9658, by decide⟩ ⟨9659, by decide⟩ ⟨9660, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135252) = [(9658, 2), (9659, 2), (9660, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum041 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum042 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum043 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R048.datum041 (mem048 Elkies28.K28R048.datum041 hm0) ⟨9658, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R048.datum042 (mem048 Elkies28.K28R048.datum042 hm1) ⟨9659, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R048.datum043 (mem048 Elkies28.K28R048.datum043 hm2) ⟨9660, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135252

namespace Row135253
local instance : Fact (Nat.Prime 101117) := ⟨Elkies28.K28R048.datum048.prime⟩
noncomputable def split : SplitData 101117 where
  t0 := Elkies28.K28R048.datum048.translatedRoot
  t1 := Elkies28.K28R048.datum049.translatedRoot
  t2 := Elkies28.K28R048.datum050.translatedRoot
  exponent := Elkies28.K28R048.datum048.exponent
  root0 := Elkies28.K28R048.datum048.root
  root1 := Elkies28.K28R048.datum049.root
  root2 := Elkies28.K28R048.datum050.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135253)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9665, by decide⟩ ⟨9666, by decide⟩ ⟨9667, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135253) = [(9665, 2), (9666, 2), (9667, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum048 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum049 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum050 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R048.datum048 (mem048 Elkies28.K28R048.datum048 hm0) ⟨9665, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R048.datum049 (mem048 Elkies28.K28R048.datum049 hm1) ⟨9666, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R048.datum050 (mem048 Elkies28.K28R048.datum050 hm2) ⟨9667, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135253

namespace Row135254
local instance : Fact (Nat.Prime 101159) := ⟨Elkies28.K28R048.datum052.prime⟩
noncomputable def split : SplitData 101159 where
  t0 := Elkies28.K28R048.datum052.translatedRoot
  t1 := Elkies28.K28R048.datum053.translatedRoot
  t2 := Elkies28.K28R048.datum054.translatedRoot
  exponent := Elkies28.K28R048.datum052.exponent
  root0 := Elkies28.K28R048.datum052.root
  root1 := Elkies28.K28R048.datum053.root
  root2 := Elkies28.K28R048.datum054.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135254)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9669, by decide⟩ ⟨9670, by decide⟩ ⟨9671, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135254) = [(9669, 2), (9670, 2), (9671, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum052 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum053 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum054 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R048.datum052 (mem048 Elkies28.K28R048.datum052 hm0) ⟨9669, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R048.datum053 (mem048 Elkies28.K28R048.datum053 hm1) ⟨9670, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R048.datum054 (mem048 Elkies28.K28R048.datum054 hm2) ⟨9671, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135254

namespace Row135255
local instance : Fact (Nat.Prime 101183) := ⟨Elkies28.K28R048.datum055.prime⟩
noncomputable def split : SplitData 101183 where
  t0 := Elkies28.K28R048.datum055.translatedRoot
  t1 := Elkies28.K28R048.datum056.translatedRoot
  t2 := Elkies28.K28R048.datum057.translatedRoot
  exponent := Elkies28.K28R048.datum055.exponent
  root0 := Elkies28.K28R048.datum055.root
  root1 := Elkies28.K28R048.datum056.root
  root2 := Elkies28.K28R048.datum057.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135255)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9672, by decide⟩ ⟨9673, by decide⟩ ⟨9674, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135255) = [(9672, 2), (9673, 2), (9674, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum055 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum056 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum057 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R048.datum055 (mem048 Elkies28.K28R048.datum055 hm0) ⟨9672, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R048.datum056 (mem048 Elkies28.K28R048.datum056 hm1) ⟨9673, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R048.datum057 (mem048 Elkies28.K28R048.datum057 hm2) ⟨9674, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135255

namespace Row135256
local instance : Fact (Nat.Prime 101267) := ⟨Elkies28.K28R048.datum062.prime⟩
noncomputable def split : SplitData 101267 where
  t0 := Elkies28.K28R048.datum062.translatedRoot
  t1 := Elkies28.K28R048.datum063.translatedRoot
  t2 := Elkies28.K28R048.datum064.translatedRoot
  exponent := Elkies28.K28R048.datum062.exponent
  root0 := Elkies28.K28R048.datum062.root
  root1 := Elkies28.K28R048.datum063.root
  root2 := Elkies28.K28R048.datum064.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135256)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9679, by decide⟩ ⟨9680, by decide⟩ ⟨9681, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135256) = [(9679, 2), (9680, 2), (9681, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum062 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum063 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum064 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R048.datum062 (mem048 Elkies28.K28R048.datum062 hm0) ⟨9679, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R048.datum063 (mem048 Elkies28.K28R048.datum063 hm1) ⟨9680, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R048.datum064 (mem048 Elkies28.K28R048.datum064 hm2) ⟨9681, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135256

namespace Row135257
local instance : Fact (Nat.Prime 101359) := ⟨Elkies28.K28R048.datum071.prime⟩
noncomputable def split : SplitData 101359 where
  t0 := Elkies28.K28R048.datum071.translatedRoot
  t1 := Elkies28.K28R048.datum072.translatedRoot
  t2 := Elkies28.K28R048.datum073.translatedRoot
  exponent := Elkies28.K28R048.datum071.exponent
  root0 := Elkies28.K28R048.datum071.root
  root1 := Elkies28.K28R048.datum072.root
  root2 := Elkies28.K28R048.datum073.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135257)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9688, by decide⟩ ⟨9689, by decide⟩ ⟨9690, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135257) = [(9688, 2), (9689, 2), (9690, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum071 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum072 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum073 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R048.datum071 (mem048 Elkies28.K28R048.datum071 hm0) ⟨9688, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R048.datum072 (mem048 Elkies28.K28R048.datum072 hm1) ⟨9689, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R048.datum073 (mem048 Elkies28.K28R048.datum073 hm2) ⟨9690, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135257

namespace Row135258
local instance : Fact (Nat.Prime 101501) := ⟨Elkies28.K28R048.datum079.prime⟩
noncomputable def split : SplitData 101501 where
  t0 := Elkies28.K28R048.datum079.translatedRoot
  t1 := Elkies28.K28R048.datum080.translatedRoot
  t2 := Elkies28.K28R048.datum081.translatedRoot
  exponent := Elkies28.K28R048.datum079.exponent
  root0 := Elkies28.K28R048.datum079.root
  root1 := Elkies28.K28R048.datum080.root
  root2 := Elkies28.K28R048.datum081.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135258)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9696, by decide⟩ ⟨9697, by decide⟩ ⟨9698, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135258) = [(9696, 2), (9697, 2), (9698, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum079 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum080 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum081 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R048.datum079 (mem048 Elkies28.K28R048.datum079 hm0) ⟨9696, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R048.datum080 (mem048 Elkies28.K28R048.datum080 hm1) ⟨9697, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R048.datum081 (mem048 Elkies28.K28R048.datum081 hm2) ⟨9698, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135258

namespace Row135259
local instance : Fact (Nat.Prime 101531) := ⟨Elkies28.K28R048.datum085.prime⟩
noncomputable def split : SplitData 101531 where
  t0 := Elkies28.K28R048.datum085.translatedRoot
  t1 := Elkies28.K28R048.datum086.translatedRoot
  t2 := Elkies28.K28R048.datum087.translatedRoot
  exponent := Elkies28.K28R048.datum085.exponent
  root0 := Elkies28.K28R048.datum085.root
  root1 := Elkies28.K28R048.datum086.root
  root2 := Elkies28.K28R048.datum087.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135259)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9702, by decide⟩ ⟨9703, by decide⟩ ⟨9704, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135259) = [(9702, 2), (9703, 2), (9704, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum085 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum086 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum087 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R048.datum085 (mem048 Elkies28.K28R048.datum085 hm0) ⟨9702, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R048.datum086 (mem048 Elkies28.K28R048.datum086 hm1) ⟨9703, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R048.datum087 (mem048 Elkies28.K28R048.datum087 hm2) ⟨9704, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135259

namespace Row135260
local instance : Fact (Nat.Prime 101537) := ⟨Elkies28.K28R048.datum089.prime⟩
noncomputable def split : SplitData 101537 where
  t0 := Elkies28.K28R048.datum089.translatedRoot
  t1 := Elkies28.K28R048.datum090.translatedRoot
  t2 := Elkies28.K28R048.datum091.translatedRoot
  exponent := Elkies28.K28R048.datum089.exponent
  root0 := Elkies28.K28R048.datum089.root
  root1 := Elkies28.K28R048.datum090.root
  root2 := Elkies28.K28R048.datum091.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135260)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9706, by decide⟩ ⟨9707, by decide⟩ ⟨9708, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135260) = [(9706, 2), (9707, 2), (9708, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum089 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum090 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum091 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R048.datum089 (mem048 Elkies28.K28R048.datum089 hm0) ⟨9706, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R048.datum090 (mem048 Elkies28.K28R048.datum090 hm1) ⟨9707, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R048.datum091 (mem048 Elkies28.K28R048.datum091 hm2) ⟨9708, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135260

namespace Row135261
local instance : Fact (Nat.Prime 101599) := ⟨Elkies28.K28R048.datum094.prime⟩
noncomputable def split : SplitData 101599 where
  t0 := Elkies28.K28R048.datum094.translatedRoot
  t1 := Elkies28.K28R048.datum095.translatedRoot
  t2 := Elkies28.K28R048.datum096.translatedRoot
  exponent := Elkies28.K28R048.datum094.exponent
  root0 := Elkies28.K28R048.datum094.root
  root1 := Elkies28.K28R048.datum095.root
  root2 := Elkies28.K28R048.datum096.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135261)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9711, by decide⟩ ⟨9712, by decide⟩ ⟨9713, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135261) = [(9711, 2), (9712, 2), (9713, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum094 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum095 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum096 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R048.datum094 (mem048 Elkies28.K28R048.datum094 hm0) ⟨9711, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R048.datum095 (mem048 Elkies28.K28R048.datum095 hm1) ⟨9712, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R048.datum096 (mem048 Elkies28.K28R048.datum096 hm2) ⟨9713, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135261

namespace Row135262
local instance : Fact (Nat.Prime 101681) := ⟨Elkies28.K28R048.datum100.prime⟩
noncomputable def split : SplitData 101681 where
  t0 := Elkies28.K28R048.datum100.translatedRoot
  t1 := Elkies28.K28R048.datum101.translatedRoot
  t2 := Elkies28.K28R048.datum102.translatedRoot
  exponent := Elkies28.K28R048.datum100.exponent
  root0 := Elkies28.K28R048.datum100.root
  root1 := Elkies28.K28R048.datum101.root
  root2 := Elkies28.K28R048.datum102.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135262)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9717, by decide⟩ ⟨9718, by decide⟩ ⟨9719, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135262) = [(9717, 2), (9718, 2), (9719, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum100 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum101 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum102 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R048.datum100 (mem048 Elkies28.K28R048.datum100 hm0) ⟨9717, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R048.datum101 (mem048 Elkies28.K28R048.datum101 hm1) ⟨9718, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R048.datum102 (mem048 Elkies28.K28R048.datum102 hm2) ⟨9719, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135262

namespace Row135263
local instance : Fact (Nat.Prime 101719) := ⟨Elkies28.K28R048.datum105.prime⟩
noncomputable def split : SplitData 101719 where
  t0 := Elkies28.K28R048.datum105.translatedRoot
  t1 := Elkies28.K28R048.datum106.translatedRoot
  t2 := Elkies28.K28R048.datum107.translatedRoot
  exponent := Elkies28.K28R048.datum105.exponent
  root0 := Elkies28.K28R048.datum105.root
  root1 := Elkies28.K28R048.datum106.root
  root2 := Elkies28.K28R048.datum107.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135263)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9722, by decide⟩ ⟨9723, by decide⟩ ⟨9724, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135263) = [(9722, 2), (9723, 2), (9724, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum105 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum106 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum107 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R048.datum105 (mem048 Elkies28.K28R048.datum105 hm0) ⟨9722, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R048.datum106 (mem048 Elkies28.K28R048.datum106 hm1) ⟨9723, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R048.datum107 (mem048 Elkies28.K28R048.datum107 hm2) ⟨9724, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135263

namespace Row135264
local instance : Fact (Nat.Prime 101723) := ⟨Elkies28.K28R048.datum108.prime⟩
noncomputable def split : SplitData 101723 where
  t0 := Elkies28.K28R048.datum108.translatedRoot
  t1 := Elkies28.K28R048.datum109.translatedRoot
  t2 := Elkies28.K28R048.datum110.translatedRoot
  exponent := Elkies28.K28R048.datum108.exponent
  root0 := Elkies28.K28R048.datum108.root
  root1 := Elkies28.K28R048.datum109.root
  root2 := Elkies28.K28R048.datum110.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135264)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9725, by decide⟩ ⟨9726, by decide⟩ ⟨9727, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135264) = [(9725, 2), (9726, 2), (9727, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum108 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum109 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum110 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R048.datum108 (mem048 Elkies28.K28R048.datum108 hm0) ⟨9725, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R048.datum109 (mem048 Elkies28.K28R048.datum109 hm1) ⟨9726, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R048.datum110 (mem048 Elkies28.K28R048.datum110 hm2) ⟨9727, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135264

namespace Row135265
local instance : Fact (Nat.Prime 101789) := ⟨Elkies28.K28R048.datum113.prime⟩
noncomputable def split : SplitData 101789 where
  t0 := Elkies28.K28R048.datum113.translatedRoot
  t1 := Elkies28.K28R048.datum114.translatedRoot
  t2 := Elkies28.K28R048.datum115.translatedRoot
  exponent := Elkies28.K28R048.datum113.exponent
  root0 := Elkies28.K28R048.datum113.root
  root1 := Elkies28.K28R048.datum114.root
  root2 := Elkies28.K28R048.datum115.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135265)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9730, by decide⟩ ⟨9731, by decide⟩ ⟨9732, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135265) = [(9730, 2), (9731, 2), (9732, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum113 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum114 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum115 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R048.datum113 (mem048 Elkies28.K28R048.datum113 hm0) ⟨9730, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R048.datum114 (mem048 Elkies28.K28R048.datum114 hm1) ⟨9731, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R048.datum115 (mem048 Elkies28.K28R048.datum115 hm2) ⟨9732, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135265

namespace Row135266
local instance : Fact (Nat.Prime 101833) := ⟨Elkies28.K28R048.datum118.prime⟩
noncomputable def split : SplitData 101833 where
  t0 := Elkies28.K28R048.datum118.translatedRoot
  t1 := Elkies28.K28R048.datum119.translatedRoot
  t2 := Elkies28.K28R048.datum120.translatedRoot
  exponent := Elkies28.K28R048.datum118.exponent
  root0 := Elkies28.K28R048.datum118.root
  root1 := Elkies28.K28R048.datum119.root
  root2 := Elkies28.K28R048.datum120.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135266)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9735, by decide⟩ ⟨9736, by decide⟩ ⟨9737, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135266) = [(9735, 2), (9736, 2), (9737, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum118 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum119 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum120 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R048.datum118 (mem048 Elkies28.K28R048.datum118 hm0) ⟨9735, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R048.datum119 (mem048 Elkies28.K28R048.datum119 hm1) ⟨9736, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R048.datum120 (mem048 Elkies28.K28R048.datum120 hm2) ⟨9737, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135266

namespace Row135267
local instance : Fact (Nat.Prime 101863) := ⟨Elkies28.K28R048.datum122.prime⟩
noncomputable def split : SplitData 101863 where
  t0 := Elkies28.K28R048.datum122.translatedRoot
  t1 := Elkies28.K28R048.datum123.translatedRoot
  t2 := Elkies28.K28R048.datum124.translatedRoot
  exponent := Elkies28.K28R048.datum122.exponent
  root0 := Elkies28.K28R048.datum122.root
  root1 := Elkies28.K28R048.datum123.root
  root2 := Elkies28.K28R048.datum124.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135267)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9739, by decide⟩ ⟨9740, by decide⟩ ⟨9741, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135267) = [(9739, 2), (9740, 2), (9741, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum122 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum123 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum124 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R048.datum122 (mem048 Elkies28.K28R048.datum122 hm0) ⟨9739, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R048.datum123 (mem048 Elkies28.K28R048.datum123 hm1) ⟨9740, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R048.datum124 (mem048 Elkies28.K28R048.datum124 hm2) ⟨9741, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135267

namespace Row135268
local instance : Fact (Nat.Prime 102071) := ⟨Elkies28.K28R048.datum138.prime⟩
noncomputable def split : SplitData 102071 where
  t0 := Elkies28.K28R048.datum138.translatedRoot
  t1 := Elkies28.K28R048.datum139.translatedRoot
  t2 := Elkies28.K28R048.datum140.translatedRoot
  exponent := Elkies28.K28R048.datum138.exponent
  root0 := Elkies28.K28R048.datum138.root
  root1 := Elkies28.K28R048.datum139.root
  root2 := Elkies28.K28R048.datum140.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135268)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9755, by decide⟩ ⟨9756, by decide⟩ ⟨9757, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135268) = [(9755, 2), (9756, 2), (9757, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum138 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum139 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum140 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R048.datum138 (mem048 Elkies28.K28R048.datum138 hm0) ⟨9755, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R048.datum139 (mem048 Elkies28.K28R048.datum139 hm1) ⟨9756, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R048.datum140 (mem048 Elkies28.K28R048.datum140 hm2) ⟨9757, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135268

namespace Row135269
local instance : Fact (Nat.Prime 102101) := ⟨Elkies28.K28R048.datum143.prime⟩
noncomputable def split : SplitData 102101 where
  t0 := Elkies28.K28R048.datum143.translatedRoot
  t1 := Elkies28.K28R048.datum144.translatedRoot
  t2 := Elkies28.K28R048.datum145.translatedRoot
  exponent := Elkies28.K28R048.datum143.exponent
  root0 := Elkies28.K28R048.datum143.root
  root1 := Elkies28.K28R048.datum144.root
  root2 := Elkies28.K28R048.datum145.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135269)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9760, by decide⟩ ⟨9761, by decide⟩ ⟨9762, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135269) = [(9760, 2), (9761, 2), (9762, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum143 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum144 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum145 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R048.datum143 (mem048 Elkies28.K28R048.datum143 hm0) ⟨9760, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R048.datum144 (mem048 Elkies28.K28R048.datum144 hm1) ⟨9761, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R048.datum145 (mem048 Elkies28.K28R048.datum145 hm2) ⟨9762, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135269

namespace Row135270
local instance : Fact (Nat.Prime 102107) := ⟨Elkies28.K28R048.datum146.prime⟩
noncomputable def split : SplitData 102107 where
  t0 := Elkies28.K28R048.datum146.translatedRoot
  t1 := Elkies28.K28R048.datum147.translatedRoot
  t2 := Elkies28.K28R048.datum148.translatedRoot
  exponent := Elkies28.K28R048.datum146.exponent
  root0 := Elkies28.K28R048.datum146.root
  root1 := Elkies28.K28R048.datum147.root
  root2 := Elkies28.K28R048.datum148.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135270)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9763, by decide⟩ ⟨9764, by decide⟩ ⟨9765, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135270) = [(9763, 2), (9764, 2), (9765, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum146 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum147 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum148 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R048.datum146 (mem048 Elkies28.K28R048.datum146 hm0) ⟨9763, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R048.datum147 (mem048 Elkies28.K28R048.datum147 hm1) ⟨9764, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R048.datum148 (mem048 Elkies28.K28R048.datum148 hm2) ⟨9765, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135270

namespace Row135271
local instance : Fact (Nat.Prime 102253) := ⟨Elkies28.K28R048.datum156.prime⟩
noncomputable def split : SplitData 102253 where
  t0 := Elkies28.K28R048.datum156.translatedRoot
  t1 := Elkies28.K28R048.datum157.translatedRoot
  t2 := Elkies28.K28R048.datum158.translatedRoot
  exponent := Elkies28.K28R048.datum156.exponent
  root0 := Elkies28.K28R048.datum156.root
  root1 := Elkies28.K28R048.datum157.root
  root2 := Elkies28.K28R048.datum158.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135271)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9773, by decide⟩ ⟨9774, by decide⟩ ⟨9775, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135271) = [(9773, 2), (9774, 2), (9775, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum156 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum157 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum158 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R048.datum156 (mem048 Elkies28.K28R048.datum156 hm0) ⟨9773, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R048.datum157 (mem048 Elkies28.K28R048.datum157 hm1) ⟨9774, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R048.datum158 (mem048 Elkies28.K28R048.datum158 hm2) ⟨9775, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135271

namespace Row135272
local instance : Fact (Nat.Prime 102299) := ⟨Elkies28.K28R048.datum161.prime⟩
noncomputable def split : SplitData 102299 where
  t0 := Elkies28.K28R048.datum161.translatedRoot
  t1 := Elkies28.K28R048.datum162.translatedRoot
  t2 := Elkies28.K28R048.datum163.translatedRoot
  exponent := Elkies28.K28R048.datum161.exponent
  root0 := Elkies28.K28R048.datum161.root
  root1 := Elkies28.K28R048.datum162.root
  root2 := Elkies28.K28R048.datum163.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135272)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9778, by decide⟩ ⟨9779, by decide⟩ ⟨9780, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135272) = [(9778, 2), (9779, 2), (9780, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum161 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum162 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum163 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R048.datum161 (mem048 Elkies28.K28R048.datum161 hm0) ⟨9778, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R048.datum162 (mem048 Elkies28.K28R048.datum162 hm1) ⟨9779, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R048.datum163 (mem048 Elkies28.K28R048.datum163 hm2) ⟨9780, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135272

namespace Row135273
local instance : Fact (Nat.Prime 102407) := ⟨Elkies28.K28R048.datum168.prime⟩
noncomputable def split : SplitData 102407 where
  t0 := Elkies28.K28R048.datum168.translatedRoot
  t1 := Elkies28.K28R048.datum169.translatedRoot
  t2 := Elkies28.K28R048.datum170.translatedRoot
  exponent := Elkies28.K28R048.datum168.exponent
  root0 := Elkies28.K28R048.datum168.root
  root1 := Elkies28.K28R048.datum169.root
  root2 := Elkies28.K28R048.datum170.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135273)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9785, by decide⟩ ⟨9786, by decide⟩ ⟨9787, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135273) = [(9785, 2), (9786, 2), (9787, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum168 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum169 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum170 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R048.datum168 (mem048 Elkies28.K28R048.datum168 hm0) ⟨9785, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R048.datum169 (mem048 Elkies28.K28R048.datum169 hm1) ⟨9786, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R048.datum170 (mem048 Elkies28.K28R048.datum170 hm2) ⟨9787, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135273

namespace Row135274
local instance : Fact (Nat.Prime 102481) := ⟨Elkies28.K28R048.datum174.prime⟩
noncomputable def split : SplitData 102481 where
  t0 := Elkies28.K28R048.datum174.translatedRoot
  t1 := Elkies28.K28R048.datum175.translatedRoot
  t2 := Elkies28.K28R048.datum176.translatedRoot
  exponent := Elkies28.K28R048.datum174.exponent
  root0 := Elkies28.K28R048.datum174.root
  root1 := Elkies28.K28R048.datum175.root
  root2 := Elkies28.K28R048.datum176.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135274)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9791, by decide⟩ ⟨9792, by decide⟩ ⟨9793, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135274) = [(9791, 2), (9792, 2), (9793, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum174 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum175 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum176 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R048.datum174 (mem048 Elkies28.K28R048.datum174 hm0) ⟨9791, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R048.datum175 (mem048 Elkies28.K28R048.datum175 hm1) ⟨9792, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R048.datum176 (mem048 Elkies28.K28R048.datum176 hm2) ⟨9793, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135274

namespace Row135275
local instance : Fact (Nat.Prime 102497) := ⟨Elkies28.K28R048.datum177.prime⟩
noncomputable def split : SplitData 102497 where
  t0 := Elkies28.K28R048.datum177.translatedRoot
  t1 := Elkies28.K28R048.datum178.translatedRoot
  t2 := Elkies28.K28R048.datum179.translatedRoot
  exponent := Elkies28.K28R048.datum177.exponent
  root0 := Elkies28.K28R048.datum177.root
  root1 := Elkies28.K28R048.datum178.root
  root2 := Elkies28.K28R048.datum179.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135275)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9794, by decide⟩ ⟨9795, by decide⟩ ⟨9796, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135275) = [(9794, 2), (9795, 2), (9796, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum177 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum178 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum179 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R048.datum177 (mem048 Elkies28.K28R048.datum177 hm0) ⟨9794, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R048.datum178 (mem048 Elkies28.K28R048.datum178 hm1) ⟨9795, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R048.datum179 (mem048 Elkies28.K28R048.datum179 hm2) ⟨9796, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135275

namespace Row135276
local instance : Fact (Nat.Prime 102523) := ⟨Elkies28.K28R048.datum181.prime⟩
noncomputable def split : SplitData 102523 where
  t0 := Elkies28.K28R048.datum181.translatedRoot
  t1 := Elkies28.K28R048.datum182.translatedRoot
  t2 := Elkies28.K28R048.datum183.translatedRoot
  exponent := Elkies28.K28R048.datum181.exponent
  root0 := Elkies28.K28R048.datum181.root
  root1 := Elkies28.K28R048.datum182.root
  root2 := Elkies28.K28R048.datum183.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135276)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9798, by decide⟩ ⟨9799, by decide⟩ ⟨9800, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135276) = [(9798, 2), (9799, 2), (9800, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum181 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum182 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum183 ∈ Elkies28.K28C049.rawData := by simp [Elkies28.K28C049.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R048.datum181 (mem048 Elkies28.K28R048.datum181 hm0) ⟨9798, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R048.datum182 (mem048 Elkies28.K28R048.datum182 hm1) ⟨9799, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R048.datum183 (mem049 Elkies28.K28R048.datum183 hm2) ⟨9800, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135276

namespace Row135277
local instance : Fact (Nat.Prime 102533) := ⟨Elkies28.K28R048.datum184.prime⟩
noncomputable def split : SplitData 102533 where
  t0 := Elkies28.K28R048.datum184.translatedRoot
  t1 := Elkies28.K28R048.datum185.translatedRoot
  t2 := Elkies28.K28R048.datum186.translatedRoot
  exponent := Elkies28.K28R048.datum184.exponent
  root0 := Elkies28.K28R048.datum184.root
  root1 := Elkies28.K28R048.datum185.root
  root2 := Elkies28.K28R048.datum186.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135277)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9801, by decide⟩ ⟨9802, by decide⟩ ⟨9803, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135277) = [(9801, 2), (9802, 2), (9803, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum184 ∈ Elkies28.K28C049.rawData := by simp [Elkies28.K28C049.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum185 ∈ Elkies28.K28C049.rawData := by simp [Elkies28.K28C049.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum186 ∈ Elkies28.K28C049.rawData := by simp [Elkies28.K28C049.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R048.datum184 (mem049 Elkies28.K28R048.datum184 hm0) ⟨9801, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R048.datum185 (mem049 Elkies28.K28R048.datum185 hm1) ⟨9802, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R048.datum186 (mem049 Elkies28.K28R048.datum186 hm2) ⟨9803, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135277

namespace Row135278
local instance : Fact (Nat.Prime 102607) := ⟨Elkies28.K28R048.datum193.prime⟩
noncomputable def split : SplitData 102607 where
  t0 := Elkies28.K28R048.datum193.translatedRoot
  t1 := Elkies28.K28R048.datum194.translatedRoot
  t2 := Elkies28.K28R048.datum195.translatedRoot
  exponent := Elkies28.K28R048.datum193.exponent
  root0 := Elkies28.K28R048.datum193.root
  root1 := Elkies28.K28R048.datum194.root
  root2 := Elkies28.K28R048.datum195.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135278)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9810, by decide⟩ ⟨9811, by decide⟩ ⟨9812, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135278) = [(9810, 2), (9811, 2), (9812, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum193 ∈ Elkies28.K28C049.rawData := by simp [Elkies28.K28C049.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum194 ∈ Elkies28.K28C049.rawData := by simp [Elkies28.K28C049.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum195 ∈ Elkies28.K28C049.rawData := by simp [Elkies28.K28C049.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R048.datum193 (mem049 Elkies28.K28R048.datum193 hm0) ⟨9810, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R048.datum194 (mem049 Elkies28.K28R048.datum194 hm1) ⟨9811, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R048.datum195 (mem049 Elkies28.K28R048.datum195 hm2) ⟨9812, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135278

namespace Row135279
local instance : Fact (Nat.Prime 102673) := ⟨Elkies28.K28R048.datum199.prime⟩
noncomputable def split : SplitData 102673 where
  t0 := Elkies28.K28R048.datum199.translatedRoot
  t1 := Elkies28.K28R049.datum000.translatedRoot
  t2 := Elkies28.K28R049.datum001.translatedRoot
  exponent := Elkies28.K28R048.datum199.exponent
  root0 := Elkies28.K28R048.datum199.root
  root1 := Elkies28.K28R049.datum000.root
  root2 := Elkies28.K28R049.datum001.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135279)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9816, by decide⟩ ⟨9817, by decide⟩ ⟨9818, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135279) = [(9816, 2), (9817, 2), (9818, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum199 ∈ Elkies28.K28C049.rawData := by simp [Elkies28.K28C049.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum000 ∈ Elkies28.K28C049.rawData := by simp [Elkies28.K28C049.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum001 ∈ Elkies28.K28C049.rawData := by simp [Elkies28.K28C049.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R048.datum199 (mem049 Elkies28.K28R048.datum199 hm0) ⟨9816, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R049.datum000 (mem049 Elkies28.K28R049.datum000 hm1) ⟨9817, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R049.datum001 (mem049 Elkies28.K28R049.datum001 hm2) ⟨9818, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135279

namespace Row135280
local instance : Fact (Nat.Prime 102797) := ⟨Elkies28.K28R049.datum008.prime⟩
noncomputable def split : SplitData 102797 where
  t0 := Elkies28.K28R049.datum008.translatedRoot
  t1 := Elkies28.K28R049.datum009.translatedRoot
  t2 := Elkies28.K28R049.datum010.translatedRoot
  exponent := Elkies28.K28R049.datum008.exponent
  root0 := Elkies28.K28R049.datum008.root
  root1 := Elkies28.K28R049.datum009.root
  root2 := Elkies28.K28R049.datum010.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135280)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9825, by decide⟩ ⟨9826, by decide⟩ ⟨9827, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135280) = [(9825, 2), (9826, 2), (9827, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum008 ∈ Elkies28.K28C049.rawData := by simp [Elkies28.K28C049.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum009 ∈ Elkies28.K28C049.rawData := by simp [Elkies28.K28C049.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum010 ∈ Elkies28.K28C049.rawData := by simp [Elkies28.K28C049.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R049.datum008 (mem049 Elkies28.K28R049.datum008 hm0) ⟨9825, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R049.datum009 (mem049 Elkies28.K28R049.datum009 hm1) ⟨9826, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R049.datum010 (mem049 Elkies28.K28R049.datum010 hm2) ⟨9827, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135280

namespace Row135281
local instance : Fact (Nat.Prime 102911) := ⟨Elkies28.K28R049.datum015.prime⟩
noncomputable def split : SplitData 102911 where
  t0 := Elkies28.K28R049.datum015.translatedRoot
  t1 := Elkies28.K28R049.datum016.translatedRoot
  t2 := Elkies28.K28R049.datum017.translatedRoot
  exponent := Elkies28.K28R049.datum015.exponent
  root0 := Elkies28.K28R049.datum015.root
  root1 := Elkies28.K28R049.datum016.root
  root2 := Elkies28.K28R049.datum017.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135281)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9832, by decide⟩ ⟨9833, by decide⟩ ⟨9834, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135281) = [(9832, 2), (9833, 2), (9834, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum015 ∈ Elkies28.K28C049.rawData := by simp [Elkies28.K28C049.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum016 ∈ Elkies28.K28C049.rawData := by simp [Elkies28.K28C049.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum017 ∈ Elkies28.K28C049.rawData := by simp [Elkies28.K28C049.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R049.datum015 (mem049 Elkies28.K28R049.datum015 hm0) ⟨9832, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R049.datum016 (mem049 Elkies28.K28R049.datum016 hm1) ⟨9833, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R049.datum017 (mem049 Elkies28.K28R049.datum017 hm2) ⟨9834, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135281

namespace Row135282
local instance : Fact (Nat.Prime 103007) := ⟨Elkies28.K28R049.datum023.prime⟩
noncomputable def split : SplitData 103007 where
  t0 := Elkies28.K28R049.datum023.translatedRoot
  t1 := Elkies28.K28R049.datum024.translatedRoot
  t2 := Elkies28.K28R049.datum025.translatedRoot
  exponent := Elkies28.K28R049.datum023.exponent
  root0 := Elkies28.K28R049.datum023.root
  root1 := Elkies28.K28R049.datum024.root
  root2 := Elkies28.K28R049.datum025.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135282)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9840, by decide⟩ ⟨9841, by decide⟩ ⟨9842, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135282) = [(9840, 2), (9841, 2), (9842, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum023 ∈ Elkies28.K28C049.rawData := by simp [Elkies28.K28C049.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum024 ∈ Elkies28.K28C049.rawData := by simp [Elkies28.K28C049.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum025 ∈ Elkies28.K28C049.rawData := by simp [Elkies28.K28C049.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R049.datum023 (mem049 Elkies28.K28R049.datum023 hm0) ⟨9840, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R049.datum024 (mem049 Elkies28.K28R049.datum024 hm1) ⟨9841, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R049.datum025 (mem049 Elkies28.K28R049.datum025 hm2) ⟨9842, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135282

namespace Row135283
local instance : Fact (Nat.Prime 103099) := ⟨Elkies28.K28R049.datum031.prime⟩
noncomputable def split : SplitData 103099 where
  t0 := Elkies28.K28R049.datum031.translatedRoot
  t1 := Elkies28.K28R049.datum032.translatedRoot
  t2 := Elkies28.K28R049.datum033.translatedRoot
  exponent := Elkies28.K28R049.datum031.exponent
  root0 := Elkies28.K28R049.datum031.root
  root1 := Elkies28.K28R049.datum032.root
  root2 := Elkies28.K28R049.datum033.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135283)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9848, by decide⟩ ⟨9849, by decide⟩ ⟨9850, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135283) = [(9848, 2), (9849, 2), (9850, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum031 ∈ Elkies28.K28C049.rawData := by simp [Elkies28.K28C049.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum032 ∈ Elkies28.K28C049.rawData := by simp [Elkies28.K28C049.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum033 ∈ Elkies28.K28C049.rawData := by simp [Elkies28.K28C049.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R049.datum031 (mem049 Elkies28.K28R049.datum031 hm0) ⟨9848, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R049.datum032 (mem049 Elkies28.K28R049.datum032 hm1) ⟨9849, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R049.datum033 (mem049 Elkies28.K28R049.datum033 hm2) ⟨9850, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135283

namespace Row135284
local instance : Fact (Nat.Prime 103289) := ⟨Elkies28.K28R049.datum039.prime⟩
noncomputable def split : SplitData 103289 where
  t0 := Elkies28.K28R049.datum039.translatedRoot
  t1 := Elkies28.K28R049.datum040.translatedRoot
  t2 := Elkies28.K28R049.datum041.translatedRoot
  exponent := Elkies28.K28R049.datum039.exponent
  root0 := Elkies28.K28R049.datum039.root
  root1 := Elkies28.K28R049.datum040.root
  root2 := Elkies28.K28R049.datum041.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135284)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9856, by decide⟩ ⟨9857, by decide⟩ ⟨9858, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135284) = [(9856, 2), (9857, 2), (9858, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum039 ∈ Elkies28.K28C049.rawData := by simp [Elkies28.K28C049.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum040 ∈ Elkies28.K28C049.rawData := by simp [Elkies28.K28C049.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum041 ∈ Elkies28.K28C049.rawData := by simp [Elkies28.K28C049.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R049.datum039 (mem049 Elkies28.K28R049.datum039 hm0) ⟨9856, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R049.datum040 (mem049 Elkies28.K28R049.datum040 hm1) ⟨9857, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R049.datum041 (mem049 Elkies28.K28R049.datum041 hm2) ⟨9858, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135284

namespace Row135285
local instance : Fact (Nat.Prime 103421) := ⟨Elkies28.K28R049.datum047.prime⟩
noncomputable def split : SplitData 103421 where
  t0 := Elkies28.K28R049.datum047.translatedRoot
  t1 := Elkies28.K28R049.datum048.translatedRoot
  t2 := Elkies28.K28R049.datum049.translatedRoot
  exponent := Elkies28.K28R049.datum047.exponent
  root0 := Elkies28.K28R049.datum047.root
  root1 := Elkies28.K28R049.datum048.root
  root2 := Elkies28.K28R049.datum049.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135285)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9864, by decide⟩ ⟨9865, by decide⟩ ⟨9866, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135285) = [(9864, 2), (9865, 2), (9866, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum047 ∈ Elkies28.K28C049.rawData := by simp [Elkies28.K28C049.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum048 ∈ Elkies28.K28C049.rawData := by simp [Elkies28.K28C049.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum049 ∈ Elkies28.K28C049.rawData := by simp [Elkies28.K28C049.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R049.datum047 (mem049 Elkies28.K28R049.datum047 hm0) ⟨9864, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R049.datum048 (mem049 Elkies28.K28R049.datum048 hm1) ⟨9865, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R049.datum049 (mem049 Elkies28.K28R049.datum049 hm2) ⟨9866, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135285

namespace Row135286
local instance : Fact (Nat.Prime 103529) := ⟨Elkies28.K28R049.datum054.prime⟩
noncomputable def split : SplitData 103529 where
  t0 := Elkies28.K28R049.datum054.translatedRoot
  t1 := Elkies28.K28R049.datum055.translatedRoot
  t2 := Elkies28.K28R049.datum056.translatedRoot
  exponent := Elkies28.K28R049.datum054.exponent
  root0 := Elkies28.K28R049.datum054.root
  root1 := Elkies28.K28R049.datum055.root
  root2 := Elkies28.K28R049.datum056.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135286)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9871, by decide⟩ ⟨9872, by decide⟩ ⟨9873, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135286) = [(9871, 2), (9872, 2), (9873, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum054 ∈ Elkies28.K28C049.rawData := by simp [Elkies28.K28C049.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum055 ∈ Elkies28.K28C049.rawData := by simp [Elkies28.K28C049.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum056 ∈ Elkies28.K28C049.rawData := by simp [Elkies28.K28C049.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R049.datum054 (mem049 Elkies28.K28R049.datum054 hm0) ⟨9871, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R049.datum055 (mem049 Elkies28.K28R049.datum055 hm1) ⟨9872, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R049.datum056 (mem049 Elkies28.K28R049.datum056 hm2) ⟨9873, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135286

namespace Row135287
local instance : Fact (Nat.Prime 103577) := ⟨Elkies28.K28R049.datum061.prime⟩
noncomputable def split : SplitData 103577 where
  t0 := Elkies28.K28R049.datum061.translatedRoot
  t1 := Elkies28.K28R049.datum062.translatedRoot
  t2 := Elkies28.K28R049.datum063.translatedRoot
  exponent := Elkies28.K28R049.datum061.exponent
  root0 := Elkies28.K28R049.datum061.root
  root1 := Elkies28.K28R049.datum062.root
  root2 := Elkies28.K28R049.datum063.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135287)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9878, by decide⟩ ⟨9879, by decide⟩ ⟨9880, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135287) = [(9878, 2), (9879, 2), (9880, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum061 ∈ Elkies28.K28C049.rawData := by simp [Elkies28.K28C049.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum062 ∈ Elkies28.K28C049.rawData := by simp [Elkies28.K28C049.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum063 ∈ Elkies28.K28C049.rawData := by simp [Elkies28.K28C049.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R049.datum061 (mem049 Elkies28.K28R049.datum061 hm0) ⟨9878, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R049.datum062 (mem049 Elkies28.K28R049.datum062 hm1) ⟨9879, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R049.datum063 (mem049 Elkies28.K28R049.datum063 hm2) ⟨9880, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135287

namespace Row135288
local instance : Fact (Nat.Prime 103619) := ⟨Elkies28.K28R049.datum065.prime⟩
noncomputable def split : SplitData 103619 where
  t0 := Elkies28.K28R049.datum065.translatedRoot
  t1 := Elkies28.K28R049.datum066.translatedRoot
  t2 := Elkies28.K28R049.datum067.translatedRoot
  exponent := Elkies28.K28R049.datum065.exponent
  root0 := Elkies28.K28R049.datum065.root
  root1 := Elkies28.K28R049.datum066.root
  root2 := Elkies28.K28R049.datum067.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135288)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9882, by decide⟩ ⟨9883, by decide⟩ ⟨9884, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135288) = [(9882, 2), (9883, 2), (9884, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum065 ∈ Elkies28.K28C049.rawData := by simp [Elkies28.K28C049.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum066 ∈ Elkies28.K28C049.rawData := by simp [Elkies28.K28C049.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum067 ∈ Elkies28.K28C049.rawData := by simp [Elkies28.K28C049.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R049.datum065 (mem049 Elkies28.K28R049.datum065 hm0) ⟨9882, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R049.datum066 (mem049 Elkies28.K28R049.datum066 hm1) ⟨9883, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R049.datum067 (mem049 Elkies28.K28R049.datum067 hm2) ⟨9884, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135288

namespace Row135289
local instance : Fact (Nat.Prime 103903) := ⟨Elkies28.K28R049.datum080.prime⟩
noncomputable def split : SplitData 103903 where
  t0 := Elkies28.K28R049.datum080.translatedRoot
  t1 := Elkies28.K28R049.datum081.translatedRoot
  t2 := Elkies28.K28R049.datum082.translatedRoot
  exponent := Elkies28.K28R049.datum080.exponent
  root0 := Elkies28.K28R049.datum080.root
  root1 := Elkies28.K28R049.datum081.root
  root2 := Elkies28.K28R049.datum082.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135289)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9897, by decide⟩ ⟨9898, by decide⟩ ⟨9899, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135289) = [(9897, 2), (9898, 2), (9899, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum080 ∈ Elkies28.K28C049.rawData := by simp [Elkies28.K28C049.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum081 ∈ Elkies28.K28C049.rawData := by simp [Elkies28.K28C049.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum082 ∈ Elkies28.K28C049.rawData := by simp [Elkies28.K28C049.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R049.datum080 (mem049 Elkies28.K28R049.datum080 hm0) ⟨9897, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R049.datum081 (mem049 Elkies28.K28R049.datum081 hm1) ⟨9898, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R049.datum082 (mem049 Elkies28.K28R049.datum082 hm2) ⟨9899, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135289

namespace Row135290
local instance : Fact (Nat.Prime 103919) := ⟨Elkies28.K28R049.datum084.prime⟩
noncomputable def split : SplitData 103919 where
  t0 := Elkies28.K28R049.datum084.translatedRoot
  t1 := Elkies28.K28R049.datum085.translatedRoot
  t2 := Elkies28.K28R049.datum086.translatedRoot
  exponent := Elkies28.K28R049.datum084.exponent
  root0 := Elkies28.K28R049.datum084.root
  root1 := Elkies28.K28R049.datum085.root
  root2 := Elkies28.K28R049.datum086.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135290)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9901, by decide⟩ ⟨9902, by decide⟩ ⟨9903, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135290) = [(9901, 2), (9902, 2), (9903, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum084 ∈ Elkies28.K28C049.rawData := by simp [Elkies28.K28C049.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum085 ∈ Elkies28.K28C049.rawData := by simp [Elkies28.K28C049.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum086 ∈ Elkies28.K28C049.rawData := by simp [Elkies28.K28C049.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R049.datum084 (mem049 Elkies28.K28R049.datum084 hm0) ⟨9901, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R049.datum085 (mem049 Elkies28.K28R049.datum085 hm1) ⟨9902, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R049.datum086 (mem049 Elkies28.K28R049.datum086 hm2) ⟨9903, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135290

namespace Row135291
local instance : Fact (Nat.Prime 104021) := ⟨Elkies28.K28R049.datum092.prime⟩
noncomputable def split : SplitData 104021 where
  t0 := Elkies28.K28R049.datum092.translatedRoot
  t1 := Elkies28.K28R049.datum093.translatedRoot
  t2 := Elkies28.K28R049.datum094.translatedRoot
  exponent := Elkies28.K28R049.datum092.exponent
  root0 := Elkies28.K28R049.datum092.root
  root1 := Elkies28.K28R049.datum093.root
  root2 := Elkies28.K28R049.datum094.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135291)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9909, by decide⟩ ⟨9910, by decide⟩ ⟨9911, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135291) = [(9909, 2), (9910, 2), (9911, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum092 ∈ Elkies28.K28C049.rawData := by simp [Elkies28.K28C049.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum093 ∈ Elkies28.K28C049.rawData := by simp [Elkies28.K28C049.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum094 ∈ Elkies28.K28C049.rawData := by simp [Elkies28.K28C049.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R049.datum092 (mem049 Elkies28.K28R049.datum092 hm0) ⟨9909, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R049.datum093 (mem049 Elkies28.K28R049.datum093 hm1) ⟨9910, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R049.datum094 (mem049 Elkies28.K28R049.datum094 hm2) ⟨9911, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135291

namespace Row135292
local instance : Fact (Nat.Prime 104119) := ⟨Elkies28.K28R049.datum101.prime⟩
noncomputable def split : SplitData 104119 where
  t0 := Elkies28.K28R049.datum101.translatedRoot
  t1 := Elkies28.K28R049.datum102.translatedRoot
  t2 := Elkies28.K28R049.datum103.translatedRoot
  exponent := Elkies28.K28R049.datum101.exponent
  root0 := Elkies28.K28R049.datum101.root
  root1 := Elkies28.K28R049.datum102.root
  root2 := Elkies28.K28R049.datum103.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135292)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9918, by decide⟩ ⟨9919, by decide⟩ ⟨9920, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135292) = [(9918, 2), (9919, 2), (9920, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum101 ∈ Elkies28.K28C049.rawData := by simp [Elkies28.K28C049.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum102 ∈ Elkies28.K28C049.rawData := by simp [Elkies28.K28C049.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum103 ∈ Elkies28.K28C049.rawData := by simp [Elkies28.K28C049.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R049.datum101 (mem049 Elkies28.K28R049.datum101 hm0) ⟨9918, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R049.datum102 (mem049 Elkies28.K28R049.datum102 hm1) ⟨9919, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R049.datum103 (mem049 Elkies28.K28R049.datum103 hm2) ⟨9920, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135292

namespace Row135293
local instance : Fact (Nat.Prime 104183) := ⟨Elkies28.K28R049.datum108.prime⟩
noncomputable def split : SplitData 104183 where
  t0 := Elkies28.K28R049.datum108.translatedRoot
  t1 := Elkies28.K28R049.datum109.translatedRoot
  t2 := Elkies28.K28R049.datum110.translatedRoot
  exponent := Elkies28.K28R049.datum108.exponent
  root0 := Elkies28.K28R049.datum108.root
  root1 := Elkies28.K28R049.datum109.root
  root2 := Elkies28.K28R049.datum110.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135293)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9925, by decide⟩ ⟨9926, by decide⟩ ⟨9927, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135293) = [(9925, 2), (9926, 2), (9927, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum108 ∈ Elkies28.K28C049.rawData := by simp [Elkies28.K28C049.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum109 ∈ Elkies28.K28C049.rawData := by simp [Elkies28.K28C049.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum110 ∈ Elkies28.K28C049.rawData := by simp [Elkies28.K28C049.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R049.datum108 (mem049 Elkies28.K28R049.datum108 hm0) ⟨9925, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R049.datum109 (mem049 Elkies28.K28R049.datum109 hm1) ⟨9926, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R049.datum110 (mem049 Elkies28.K28R049.datum110 hm2) ⟨9927, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135293

namespace Row135294
local instance : Fact (Nat.Prime 104239) := ⟨Elkies28.K28R049.datum112.prime⟩
noncomputable def split : SplitData 104239 where
  t0 := Elkies28.K28R049.datum112.translatedRoot
  t1 := Elkies28.K28R049.datum113.translatedRoot
  t2 := Elkies28.K28R049.datum114.translatedRoot
  exponent := Elkies28.K28R049.datum112.exponent
  root0 := Elkies28.K28R049.datum112.root
  root1 := Elkies28.K28R049.datum113.root
  root2 := Elkies28.K28R049.datum114.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135294)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9929, by decide⟩ ⟨9930, by decide⟩ ⟨9931, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135294) = [(9929, 2), (9930, 2), (9931, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum112 ∈ Elkies28.K28C049.rawData := by simp [Elkies28.K28C049.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum113 ∈ Elkies28.K28C049.rawData := by simp [Elkies28.K28C049.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum114 ∈ Elkies28.K28C049.rawData := by simp [Elkies28.K28C049.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R049.datum112 (mem049 Elkies28.K28R049.datum112 hm0) ⟨9929, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R049.datum113 (mem049 Elkies28.K28R049.datum113 hm1) ⟨9930, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R049.datum114 (mem049 Elkies28.K28R049.datum114 hm2) ⟨9931, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135294

namespace Row135295
local instance : Fact (Nat.Prime 104309) := ⟨Elkies28.K28R049.datum118.prime⟩
noncomputable def split : SplitData 104309 where
  t0 := Elkies28.K28R049.datum118.translatedRoot
  t1 := Elkies28.K28R049.datum119.translatedRoot
  t2 := Elkies28.K28R049.datum120.translatedRoot
  exponent := Elkies28.K28R049.datum118.exponent
  root0 := Elkies28.K28R049.datum118.root
  root1 := Elkies28.K28R049.datum119.root
  root2 := Elkies28.K28R049.datum120.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135295)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9935, by decide⟩ ⟨9936, by decide⟩ ⟨9937, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135295) = [(9935, 2), (9936, 2), (9937, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum118 ∈ Elkies28.K28C049.rawData := by simp [Elkies28.K28C049.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum119 ∈ Elkies28.K28C049.rawData := by simp [Elkies28.K28C049.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum120 ∈ Elkies28.K28C049.rawData := by simp [Elkies28.K28C049.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R049.datum118 (mem049 Elkies28.K28R049.datum118 hm0) ⟨9935, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R049.datum119 (mem049 Elkies28.K28R049.datum119 hm1) ⟨9936, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R049.datum120 (mem049 Elkies28.K28R049.datum120 hm2) ⟨9937, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135295

namespace Row135296
local instance : Fact (Nat.Prime 104651) := ⟨Elkies28.K28R049.datum139.prime⟩
noncomputable def split : SplitData 104651 where
  t0 := Elkies28.K28R049.datum139.translatedRoot
  t1 := Elkies28.K28R049.datum140.translatedRoot
  t2 := Elkies28.K28R049.datum141.translatedRoot
  exponent := Elkies28.K28R049.datum139.exponent
  root0 := Elkies28.K28R049.datum139.root
  root1 := Elkies28.K28R049.datum140.root
  root2 := Elkies28.K28R049.datum141.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135296)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9956, by decide⟩ ⟨9957, by decide⟩ ⟨9958, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135296) = [(9956, 2), (9957, 2), (9958, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum139 ∈ Elkies28.K28C049.rawData := by simp [Elkies28.K28C049.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum140 ∈ Elkies28.K28C049.rawData := by simp [Elkies28.K28C049.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum141 ∈ Elkies28.K28C049.rawData := by simp [Elkies28.K28C049.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R049.datum139 (mem049 Elkies28.K28R049.datum139 hm0) ⟨9956, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R049.datum140 (mem049 Elkies28.K28R049.datum140 hm1) ⟨9957, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R049.datum141 (mem049 Elkies28.K28R049.datum141 hm2) ⟨9958, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135296

namespace Row135297
local instance : Fact (Nat.Prime 104659) := ⟨Elkies28.K28R049.datum142.prime⟩
noncomputable def split : SplitData 104659 where
  t0 := Elkies28.K28R049.datum142.translatedRoot
  t1 := Elkies28.K28R049.datum143.translatedRoot
  t2 := Elkies28.K28R049.datum144.translatedRoot
  exponent := Elkies28.K28R049.datum142.exponent
  root0 := Elkies28.K28R049.datum142.root
  root1 := Elkies28.K28R049.datum143.root
  root2 := Elkies28.K28R049.datum144.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135297)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9959, by decide⟩ ⟨9960, by decide⟩ ⟨9961, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135297) = [(9959, 2), (9960, 2), (9961, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum142 ∈ Elkies28.K28C049.rawData := by simp [Elkies28.K28C049.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum143 ∈ Elkies28.K28C049.rawData := by simp [Elkies28.K28C049.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum144 ∈ Elkies28.K28C049.rawData := by simp [Elkies28.K28C049.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R049.datum142 (mem049 Elkies28.K28R049.datum142 hm0) ⟨9959, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R049.datum143 (mem049 Elkies28.K28R049.datum143 hm1) ⟨9960, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R049.datum144 (mem049 Elkies28.K28R049.datum144 hm2) ⟨9961, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135297

namespace Row135298
local instance : Fact (Nat.Prime 104683) := ⟨Elkies28.K28R049.datum146.prime⟩
noncomputable def split : SplitData 104683 where
  t0 := Elkies28.K28R049.datum146.translatedRoot
  t1 := Elkies28.K28R049.datum147.translatedRoot
  t2 := Elkies28.K28R049.datum148.translatedRoot
  exponent := Elkies28.K28R049.datum146.exponent
  root0 := Elkies28.K28R049.datum146.root
  root1 := Elkies28.K28R049.datum147.root
  root2 := Elkies28.K28R049.datum148.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135298)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9963, by decide⟩ ⟨9964, by decide⟩ ⟨9965, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135298) = [(9963, 2), (9964, 2), (9965, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum146 ∈ Elkies28.K28C049.rawData := by simp [Elkies28.K28C049.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum147 ∈ Elkies28.K28C049.rawData := by simp [Elkies28.K28C049.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum148 ∈ Elkies28.K28C049.rawData := by simp [Elkies28.K28C049.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R049.datum146 (mem049 Elkies28.K28R049.datum146 hm0) ⟨9963, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R049.datum147 (mem049 Elkies28.K28R049.datum147 hm1) ⟨9964, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R049.datum148 (mem049 Elkies28.K28R049.datum148 hm2) ⟨9965, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135298

namespace Row135299
local instance : Fact (Nat.Prime 104693) := ⟨Elkies28.K28R049.datum149.prime⟩
noncomputable def split : SplitData 104693 where
  t0 := Elkies28.K28R049.datum149.translatedRoot
  t1 := Elkies28.K28R049.datum150.translatedRoot
  t2 := Elkies28.K28R049.datum151.translatedRoot
  exponent := Elkies28.K28R049.datum149.exponent
  root0 := Elkies28.K28R049.datum149.root
  root1 := Elkies28.K28R049.datum150.root
  root2 := Elkies28.K28R049.datum151.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135299)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9966, by decide⟩ ⟨9967, by decide⟩ ⟨9968, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135299) = [(9966, 2), (9967, 2), (9968, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum149 ∈ Elkies28.K28C049.rawData := by simp [Elkies28.K28C049.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum150 ∈ Elkies28.K28C049.rawData := by simp [Elkies28.K28C049.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum151 ∈ Elkies28.K28C049.rawData := by simp [Elkies28.K28C049.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R049.datum149 (mem049 Elkies28.K28R049.datum149 hm0) ⟨9966, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R049.datum150 (mem049 Elkies28.K28R049.datum150 hm1) ⟨9967, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R049.datum151 (mem049 Elkies28.K28R049.datum151 hm2) ⟨9968, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135299

namespace Row135300
local instance : Fact (Nat.Prime 104729) := ⟨Elkies28.K28R049.datum154.prime⟩
noncomputable def split : SplitData 104729 where
  t0 := Elkies28.K28R049.datum154.translatedRoot
  t1 := Elkies28.K28R049.datum155.translatedRoot
  t2 := Elkies28.K28R049.datum156.translatedRoot
  exponent := Elkies28.K28R049.datum154.exponent
  root0 := Elkies28.K28R049.datum154.root
  root1 := Elkies28.K28R049.datum155.root
  root2 := Elkies28.K28R049.datum156.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135300)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9971, by decide⟩ ⟨9972, by decide⟩ ⟨9973, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135300) = [(9971, 2), (9972, 2), (9973, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum154 ∈ Elkies28.K28C049.rawData := by simp [Elkies28.K28C049.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum155 ∈ Elkies28.K28C049.rawData := by simp [Elkies28.K28C049.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum156 ∈ Elkies28.K28C049.rawData := by simp [Elkies28.K28C049.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R049.datum154 (mem049 Elkies28.K28R049.datum154 hm0) ⟨9971, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R049.datum155 (mem049 Elkies28.K28R049.datum155 hm1) ⟨9972, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R049.datum156 (mem049 Elkies28.K28R049.datum156 hm2) ⟨9973, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135300

namespace Row135301
local instance : Fact (Nat.Prime 104803) := ⟨Elkies28.K28R049.datum163.prime⟩
noncomputable def split : SplitData 104803 where
  t0 := Elkies28.K28R049.datum163.translatedRoot
  t1 := Elkies28.K28R049.datum164.translatedRoot
  t2 := Elkies28.K28R049.datum165.translatedRoot
  exponent := Elkies28.K28R049.datum163.exponent
  root0 := Elkies28.K28R049.datum163.root
  root1 := Elkies28.K28R049.datum164.root
  root2 := Elkies28.K28R049.datum165.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135301)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9980, by decide⟩ ⟨9981, by decide⟩ ⟨9982, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135301) = [(9980, 2), (9981, 2), (9982, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum163 ∈ Elkies28.K28C049.rawData := by simp [Elkies28.K28C049.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum164 ∈ Elkies28.K28C049.rawData := by simp [Elkies28.K28C049.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum165 ∈ Elkies28.K28C049.rawData := by simp [Elkies28.K28C049.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R049.datum163 (mem049 Elkies28.K28R049.datum163 hm0) ⟨9980, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R049.datum164 (mem049 Elkies28.K28R049.datum164 hm1) ⟨9981, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R049.datum165 (mem049 Elkies28.K28R049.datum165 hm2) ⟨9982, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135301

namespace Row135302
local instance : Fact (Nat.Prime 104849) := ⟨Elkies28.K28R049.datum167.prime⟩
noncomputable def split : SplitData 104849 where
  t0 := Elkies28.K28R049.datum167.translatedRoot
  t1 := Elkies28.K28R049.datum168.translatedRoot
  t2 := Elkies28.K28R049.datum169.translatedRoot
  exponent := Elkies28.K28R049.datum167.exponent
  root0 := Elkies28.K28R049.datum167.root
  root1 := Elkies28.K28R049.datum168.root
  root2 := Elkies28.K28R049.datum169.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135302)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9984, by decide⟩ ⟨9985, by decide⟩ ⟨9986, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135302) = [(9984, 2), (9985, 2), (9986, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum167 ∈ Elkies28.K28C049.rawData := by simp [Elkies28.K28C049.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum168 ∈ Elkies28.K28C049.rawData := by simp [Elkies28.K28C049.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum169 ∈ Elkies28.K28C049.rawData := by simp [Elkies28.K28C049.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R049.datum167 (mem049 Elkies28.K28R049.datum167 hm0) ⟨9984, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R049.datum168 (mem049 Elkies28.K28R049.datum168 hm1) ⟨9985, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R049.datum169 (mem049 Elkies28.K28R049.datum169 hm2) ⟨9986, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135302

namespace Row135303
local instance : Fact (Nat.Prime 104987) := ⟨Elkies28.K28R049.datum178.prime⟩
noncomputable def split : SplitData 104987 where
  t0 := Elkies28.K28R049.datum178.translatedRoot
  t1 := Elkies28.K28R049.datum179.translatedRoot
  t2 := Elkies28.K28R049.datum180.translatedRoot
  exponent := Elkies28.K28R049.datum178.exponent
  root0 := Elkies28.K28R049.datum178.root
  root1 := Elkies28.K28R049.datum179.root
  root2 := Elkies28.K28R049.datum180.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135303)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9995, by decide⟩ ⟨9996, by decide⟩ ⟨9997, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135303) = [(9995, 2), (9996, 2), (9997, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum178 ∈ Elkies28.K28C049.rawData := by simp [Elkies28.K28C049.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum179 ∈ Elkies28.K28C049.rawData := by simp [Elkies28.K28C049.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum180 ∈ Elkies28.K28C049.rawData := by simp [Elkies28.K28C049.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R049.datum178 (mem049 Elkies28.K28R049.datum178 hm0) ⟨9995, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R049.datum179 (mem049 Elkies28.K28R049.datum179 hm1) ⟨9996, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R049.datum180 (mem049 Elkies28.K28R049.datum180 hm2) ⟨9997, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135303

namespace Row135304
local instance : Fact (Nat.Prime 104999) := ⟨Elkies28.K28R049.datum181.prime⟩
noncomputable def split : SplitData 104999 where
  t0 := Elkies28.K28R049.datum181.translatedRoot
  t1 := Elkies28.K28R049.datum182.translatedRoot
  t2 := Elkies28.K28R049.datum183.translatedRoot
  exponent := Elkies28.K28R049.datum181.exponent
  root0 := Elkies28.K28R049.datum181.root
  root1 := Elkies28.K28R049.datum182.root
  root2 := Elkies28.K28R049.datum183.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135304)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9998, by decide⟩ ⟨9999, by decide⟩ ⟨10000, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135304) = [(9998, 2), (9999, 2), (10000, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum181 ∈ Elkies28.K28C049.rawData := by simp [Elkies28.K28C049.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum182 ∈ Elkies28.K28C049.rawData := by simp [Elkies28.K28C049.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum183 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R049.datum181 (mem049 Elkies28.K28R049.datum181 hm0) ⟨9998, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R049.datum182 (mem049 Elkies28.K28R049.datum182 hm1) ⟨9999, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R049.datum183 (mem050 Elkies28.K28R049.datum183 hm2) ⟨10000, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135304

namespace Row135305
local instance : Fact (Nat.Prime 105037) := ⟨Elkies28.K28R049.datum187.prime⟩
noncomputable def split : SplitData 105037 where
  t0 := Elkies28.K28R049.datum187.translatedRoot
  t1 := Elkies28.K28R049.datum188.translatedRoot
  t2 := Elkies28.K28R049.datum189.translatedRoot
  exponent := Elkies28.K28R049.datum187.exponent
  root0 := Elkies28.K28R049.datum187.root
  root1 := Elkies28.K28R049.datum188.root
  root2 := Elkies28.K28R049.datum189.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135305)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10004, by decide⟩ ⟨10005, by decide⟩ ⟨10006, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135305) = [(10004, 2), (10005, 2), (10006, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum187 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum188 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum189 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R049.datum187 (mem050 Elkies28.K28R049.datum187 hm0) ⟨10004, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R049.datum188 (mem050 Elkies28.K28R049.datum188 hm1) ⟨10005, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R049.datum189 (mem050 Elkies28.K28R049.datum189 hm2) ⟨10006, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135305

namespace Row135306
local instance : Fact (Nat.Prime 105167) := ⟨Elkies28.K28R049.datum194.prime⟩
noncomputable def split : SplitData 105167 where
  t0 := Elkies28.K28R049.datum194.translatedRoot
  t1 := Elkies28.K28R049.datum195.translatedRoot
  t2 := Elkies28.K28R049.datum196.translatedRoot
  exponent := Elkies28.K28R049.datum194.exponent
  root0 := Elkies28.K28R049.datum194.root
  root1 := Elkies28.K28R049.datum195.root
  root2 := Elkies28.K28R049.datum196.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135306)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10011, by decide⟩ ⟨10012, by decide⟩ ⟨10013, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135306) = [(10011, 2), (10012, 2), (10013, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum194 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum195 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R049.datum196 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R049.datum194 (mem050 Elkies28.K28R049.datum194 hm0) ⟨10011, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R049.datum195 (mem050 Elkies28.K28R049.datum195 hm1) ⟨10012, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R049.datum196 (mem050 Elkies28.K28R049.datum196 hm2) ⟨10013, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135306

namespace Row135307
local instance : Fact (Nat.Prime 105253) := ⟨Elkies28.K28R050.datum002.prime⟩
noncomputable def split : SplitData 105253 where
  t0 := Elkies28.K28R050.datum002.translatedRoot
  t1 := Elkies28.K28R050.datum003.translatedRoot
  t2 := Elkies28.K28R050.datum004.translatedRoot
  exponent := Elkies28.K28R050.datum002.exponent
  root0 := Elkies28.K28R050.datum002.root
  root1 := Elkies28.K28R050.datum003.root
  root2 := Elkies28.K28R050.datum004.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135307)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10019, by decide⟩ ⟨10020, by decide⟩ ⟨10021, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135307) = [(10019, 2), (10020, 2), (10021, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum002 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum003 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum004 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R050.datum002 (mem050 Elkies28.K28R050.datum002 hm0) ⟨10019, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R050.datum003 (mem050 Elkies28.K28R050.datum003 hm1) ⟨10020, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R050.datum004 (mem050 Elkies28.K28R050.datum004 hm2) ⟨10021, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135307

namespace Row135308
local instance : Fact (Nat.Prime 105263) := ⟨Elkies28.K28R050.datum005.prime⟩
noncomputable def split : SplitData 105263 where
  t0 := Elkies28.K28R050.datum005.translatedRoot
  t1 := Elkies28.K28R050.datum006.translatedRoot
  t2 := Elkies28.K28R050.datum007.translatedRoot
  exponent := Elkies28.K28R050.datum005.exponent
  root0 := Elkies28.K28R050.datum005.root
  root1 := Elkies28.K28R050.datum006.root
  root2 := Elkies28.K28R050.datum007.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135308)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10022, by decide⟩ ⟨10023, by decide⟩ ⟨10024, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135308) = [(10022, 2), (10023, 2), (10024, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum005 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum006 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum007 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R050.datum005 (mem050 Elkies28.K28R050.datum005 hm0) ⟨10022, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R050.datum006 (mem050 Elkies28.K28R050.datum006 hm1) ⟨10023, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R050.datum007 (mem050 Elkies28.K28R050.datum007 hm2) ⟨10024, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135308

namespace Row135309
local instance : Fact (Nat.Prime 105563) := ⟨Elkies28.K28R050.datum028.prime⟩
noncomputable def split : SplitData 105563 where
  t0 := Elkies28.K28R050.datum028.translatedRoot
  t1 := Elkies28.K28R050.datum029.translatedRoot
  t2 := Elkies28.K28R050.datum030.translatedRoot
  exponent := Elkies28.K28R050.datum028.exponent
  root0 := Elkies28.K28R050.datum028.root
  root1 := Elkies28.K28R050.datum029.root
  root2 := Elkies28.K28R050.datum030.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135309)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10045, by decide⟩ ⟨10046, by decide⟩ ⟨10047, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135309) = [(10045, 2), (10046, 2), (10047, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum028 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum029 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum030 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R050.datum028 (mem050 Elkies28.K28R050.datum028 hm0) ⟨10045, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R050.datum029 (mem050 Elkies28.K28R050.datum029 hm1) ⟨10046, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R050.datum030 (mem050 Elkies28.K28R050.datum030 hm2) ⟨10047, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135309

namespace Row135310
local instance : Fact (Nat.Prime 105613) := ⟨Elkies28.K28R050.datum033.prime⟩
noncomputable def split : SplitData 105613 where
  t0 := Elkies28.K28R050.datum033.translatedRoot
  t1 := Elkies28.K28R050.datum034.translatedRoot
  t2 := Elkies28.K28R050.datum035.translatedRoot
  exponent := Elkies28.K28R050.datum033.exponent
  root0 := Elkies28.K28R050.datum033.root
  root1 := Elkies28.K28R050.datum034.root
  root2 := Elkies28.K28R050.datum035.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135310)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10050, by decide⟩ ⟨10051, by decide⟩ ⟨10052, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135310) = [(10050, 2), (10051, 2), (10052, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum033 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum034 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum035 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R050.datum033 (mem050 Elkies28.K28R050.datum033 hm0) ⟨10050, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R050.datum034 (mem050 Elkies28.K28R050.datum034 hm1) ⟨10051, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R050.datum035 (mem050 Elkies28.K28R050.datum035 hm2) ⟨10052, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135310

namespace Row135311
local instance : Fact (Nat.Prime 105649) := ⟨Elkies28.K28R050.datum037.prime⟩
noncomputable def split : SplitData 105649 where
  t0 := Elkies28.K28R050.datum037.translatedRoot
  t1 := Elkies28.K28R050.datum038.translatedRoot
  t2 := Elkies28.K28R050.datum039.translatedRoot
  exponent := Elkies28.K28R050.datum037.exponent
  root0 := Elkies28.K28R050.datum037.root
  root1 := Elkies28.K28R050.datum038.root
  root2 := Elkies28.K28R050.datum039.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135311)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10054, by decide⟩ ⟨10055, by decide⟩ ⟨10056, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135311) = [(10054, 2), (10055, 2), (10056, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum037 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum038 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum039 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R050.datum037 (mem050 Elkies28.K28R050.datum037 hm0) ⟨10054, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R050.datum038 (mem050 Elkies28.K28R050.datum038 hm1) ⟨10055, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R050.datum039 (mem050 Elkies28.K28R050.datum039 hm2) ⟨10056, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135311

namespace Row135312
local instance : Fact (Nat.Prime 105667) := ⟨Elkies28.K28R050.datum040.prime⟩
noncomputable def split : SplitData 105667 where
  t0 := Elkies28.K28R050.datum040.translatedRoot
  t1 := Elkies28.K28R050.datum041.translatedRoot
  t2 := Elkies28.K28R050.datum042.translatedRoot
  exponent := Elkies28.K28R050.datum040.exponent
  root0 := Elkies28.K28R050.datum040.root
  root1 := Elkies28.K28R050.datum041.root
  root2 := Elkies28.K28R050.datum042.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135312)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10057, by decide⟩ ⟨10058, by decide⟩ ⟨10059, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135312) = [(10057, 2), (10058, 2), (10059, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum040 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum041 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum042 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R050.datum040 (mem050 Elkies28.K28R050.datum040 hm0) ⟨10057, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R050.datum041 (mem050 Elkies28.K28R050.datum041 hm1) ⟨10058, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R050.datum042 (mem050 Elkies28.K28R050.datum042 hm2) ⟨10059, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135312

namespace Row135313
local instance : Fact (Nat.Prime 105727) := ⟨Elkies28.K28R050.datum046.prime⟩
noncomputable def split : SplitData 105727 where
  t0 := Elkies28.K28R050.datum046.translatedRoot
  t1 := Elkies28.K28R050.datum047.translatedRoot
  t2 := Elkies28.K28R050.datum048.translatedRoot
  exponent := Elkies28.K28R050.datum046.exponent
  root0 := Elkies28.K28R050.datum046.root
  root1 := Elkies28.K28R050.datum047.root
  root2 := Elkies28.K28R050.datum048.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135313)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10063, by decide⟩ ⟨10064, by decide⟩ ⟨10065, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135313) = [(10063, 2), (10064, 2), (10065, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum046 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum047 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum048 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R050.datum046 (mem050 Elkies28.K28R050.datum046 hm0) ⟨10063, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R050.datum047 (mem050 Elkies28.K28R050.datum047 hm1) ⟨10064, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R050.datum048 (mem050 Elkies28.K28R050.datum048 hm2) ⟨10065, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135313

namespace Row135314
local instance : Fact (Nat.Prime 105751) := ⟨Elkies28.K28R050.datum050.prime⟩
noncomputable def split : SplitData 105751 where
  t0 := Elkies28.K28R050.datum050.translatedRoot
  t1 := Elkies28.K28R050.datum051.translatedRoot
  t2 := Elkies28.K28R050.datum052.translatedRoot
  exponent := Elkies28.K28R050.datum050.exponent
  root0 := Elkies28.K28R050.datum050.root
  root1 := Elkies28.K28R050.datum051.root
  root2 := Elkies28.K28R050.datum052.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135314)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10067, by decide⟩ ⟨10068, by decide⟩ ⟨10069, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135314) = [(10067, 2), (10068, 2), (10069, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum050 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum051 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum052 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R050.datum050 (mem050 Elkies28.K28R050.datum050 hm0) ⟨10067, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R050.datum051 (mem050 Elkies28.K28R050.datum051 hm1) ⟨10068, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R050.datum052 (mem050 Elkies28.K28R050.datum052 hm2) ⟨10069, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135314

namespace Row135315
local instance : Fact (Nat.Prime 105769) := ⟨Elkies28.K28R050.datum053.prime⟩
noncomputable def split : SplitData 105769 where
  t0 := Elkies28.K28R050.datum053.translatedRoot
  t1 := Elkies28.K28R050.datum054.translatedRoot
  t2 := Elkies28.K28R050.datum055.translatedRoot
  exponent := Elkies28.K28R050.datum053.exponent
  root0 := Elkies28.K28R050.datum053.root
  root1 := Elkies28.K28R050.datum054.root
  root2 := Elkies28.K28R050.datum055.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135315)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10070, by decide⟩ ⟨10071, by decide⟩ ⟨10072, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135315) = [(10070, 2), (10071, 2), (10072, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum053 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum054 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum055 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R050.datum053 (mem050 Elkies28.K28R050.datum053 hm0) ⟨10070, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R050.datum054 (mem050 Elkies28.K28R050.datum054 hm1) ⟨10071, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R050.datum055 (mem050 Elkies28.K28R050.datum055 hm2) ⟨10072, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135315

namespace Row135316
local instance : Fact (Nat.Prime 105817) := ⟨Elkies28.K28R050.datum056.prime⟩
noncomputable def split : SplitData 105817 where
  t0 := Elkies28.K28R050.datum056.translatedRoot
  t1 := Elkies28.K28R050.datum057.translatedRoot
  t2 := Elkies28.K28R050.datum058.translatedRoot
  exponent := Elkies28.K28R050.datum056.exponent
  root0 := Elkies28.K28R050.datum056.root
  root1 := Elkies28.K28R050.datum057.root
  root2 := Elkies28.K28R050.datum058.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135316)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10073, by decide⟩ ⟨10074, by decide⟩ ⟨10075, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135316) = [(10073, 2), (10074, 2), (10075, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum056 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum057 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum058 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R050.datum056 (mem050 Elkies28.K28R050.datum056 hm0) ⟨10073, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R050.datum057 (mem050 Elkies28.K28R050.datum057 hm1) ⟨10074, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R050.datum058 (mem050 Elkies28.K28R050.datum058 hm2) ⟨10075, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135316

namespace Row135317
local instance : Fact (Nat.Prime 105907) := ⟨Elkies28.K28R050.datum063.prime⟩
noncomputable def split : SplitData 105907 where
  t0 := Elkies28.K28R050.datum063.translatedRoot
  t1 := Elkies28.K28R050.datum064.translatedRoot
  t2 := Elkies28.K28R050.datum065.translatedRoot
  exponent := Elkies28.K28R050.datum063.exponent
  root0 := Elkies28.K28R050.datum063.root
  root1 := Elkies28.K28R050.datum064.root
  root2 := Elkies28.K28R050.datum065.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135317)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10080, by decide⟩ ⟨10081, by decide⟩ ⟨10082, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135317) = [(10080, 2), (10081, 2), (10082, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum063 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum064 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum065 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R050.datum063 (mem050 Elkies28.K28R050.datum063 hm0) ⟨10080, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R050.datum064 (mem050 Elkies28.K28R050.datum064 hm1) ⟨10081, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R050.datum065 (mem050 Elkies28.K28R050.datum065 hm2) ⟨10082, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135317

namespace Row135318
local instance : Fact (Nat.Prime 105953) := ⟨Elkies28.K28R050.datum069.prime⟩
noncomputable def split : SplitData 105953 where
  t0 := Elkies28.K28R050.datum069.translatedRoot
  t1 := Elkies28.K28R050.datum070.translatedRoot
  t2 := Elkies28.K28R050.datum071.translatedRoot
  exponent := Elkies28.K28R050.datum069.exponent
  root0 := Elkies28.K28R050.datum069.root
  root1 := Elkies28.K28R050.datum070.root
  root2 := Elkies28.K28R050.datum071.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135318)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10086, by decide⟩ ⟨10087, by decide⟩ ⟨10088, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135318) = [(10086, 2), (10087, 2), (10088, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum069 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum070 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum071 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R050.datum069 (mem050 Elkies28.K28R050.datum069 hm0) ⟨10086, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R050.datum070 (mem050 Elkies28.K28R050.datum070 hm1) ⟨10087, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R050.datum071 (mem050 Elkies28.K28R050.datum071 hm2) ⟨10088, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135318

namespace Row135319
local instance : Fact (Nat.Prime 105983) := ⟨Elkies28.K28R050.datum074.prime⟩
noncomputable def split : SplitData 105983 where
  t0 := Elkies28.K28R050.datum074.translatedRoot
  t1 := Elkies28.K28R050.datum075.translatedRoot
  t2 := Elkies28.K28R050.datum076.translatedRoot
  exponent := Elkies28.K28R050.datum074.exponent
  root0 := Elkies28.K28R050.datum074.root
  root1 := Elkies28.K28R050.datum075.root
  root2 := Elkies28.K28R050.datum076.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135319)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10091, by decide⟩ ⟨10092, by decide⟩ ⟨10093, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135319) = [(10091, 2), (10092, 2), (10093, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum074 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum075 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum076 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R050.datum074 (mem050 Elkies28.K28R050.datum074 hm0) ⟨10091, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R050.datum075 (mem050 Elkies28.K28R050.datum075 hm1) ⟨10092, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R050.datum076 (mem050 Elkies28.K28R050.datum076 hm2) ⟨10093, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135319

namespace Row135320
local instance : Fact (Nat.Prime 106013) := ⟨Elkies28.K28R050.datum077.prime⟩
noncomputable def split : SplitData 106013 where
  t0 := Elkies28.K28R050.datum077.translatedRoot
  t1 := Elkies28.K28R050.datum078.translatedRoot
  t2 := Elkies28.K28R050.datum079.translatedRoot
  exponent := Elkies28.K28R050.datum077.exponent
  root0 := Elkies28.K28R050.datum077.root
  root1 := Elkies28.K28R050.datum078.root
  root2 := Elkies28.K28R050.datum079.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135320)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10094, by decide⟩ ⟨10095, by decide⟩ ⟨10096, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135320) = [(10094, 2), (10095, 2), (10096, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum077 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum078 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum079 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R050.datum077 (mem050 Elkies28.K28R050.datum077 hm0) ⟨10094, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R050.datum078 (mem050 Elkies28.K28R050.datum078 hm1) ⟨10095, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R050.datum079 (mem050 Elkies28.K28R050.datum079 hm2) ⟨10096, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135320

namespace Row135321
local instance : Fact (Nat.Prime 106279) := ⟨Elkies28.K28R050.datum091.prime⟩
noncomputable def split : SplitData 106279 where
  t0 := Elkies28.K28R050.datum091.translatedRoot
  t1 := Elkies28.K28R050.datum092.translatedRoot
  t2 := Elkies28.K28R050.datum093.translatedRoot
  exponent := Elkies28.K28R050.datum091.exponent
  root0 := Elkies28.K28R050.datum091.root
  root1 := Elkies28.K28R050.datum092.root
  root2 := Elkies28.K28R050.datum093.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135321)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10108, by decide⟩ ⟨10109, by decide⟩ ⟨10110, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135321) = [(10108, 2), (10109, 2), (10110, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum091 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum092 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum093 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R050.datum091 (mem050 Elkies28.K28R050.datum091 hm0) ⟨10108, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R050.datum092 (mem050 Elkies28.K28R050.datum092 hm1) ⟨10109, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R050.datum093 (mem050 Elkies28.K28R050.datum093 hm2) ⟨10110, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135321

namespace Row135322
local instance : Fact (Nat.Prime 106297) := ⟨Elkies28.K28R050.datum095.prime⟩
noncomputable def split : SplitData 106297 where
  t0 := Elkies28.K28R050.datum095.translatedRoot
  t1 := Elkies28.K28R050.datum096.translatedRoot
  t2 := Elkies28.K28R050.datum097.translatedRoot
  exponent := Elkies28.K28R050.datum095.exponent
  root0 := Elkies28.K28R050.datum095.root
  root1 := Elkies28.K28R050.datum096.root
  root2 := Elkies28.K28R050.datum097.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135322)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10112, by decide⟩ ⟨10113, by decide⟩ ⟨10114, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135322) = [(10112, 2), (10113, 2), (10114, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum095 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum096 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum097 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R050.datum095 (mem050 Elkies28.K28R050.datum095 hm0) ⟨10112, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R050.datum096 (mem050 Elkies28.K28R050.datum096 hm1) ⟨10113, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R050.datum097 (mem050 Elkies28.K28R050.datum097 hm2) ⟨10114, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135322

namespace Row135323
local instance : Fact (Nat.Prime 106363) := ⟨Elkies28.K28R050.datum101.prime⟩
noncomputable def split : SplitData 106363 where
  t0 := Elkies28.K28R050.datum101.translatedRoot
  t1 := Elkies28.K28R050.datum102.translatedRoot
  t2 := Elkies28.K28R050.datum103.translatedRoot
  exponent := Elkies28.K28R050.datum101.exponent
  root0 := Elkies28.K28R050.datum101.root
  root1 := Elkies28.K28R050.datum102.root
  root2 := Elkies28.K28R050.datum103.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135323)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10118, by decide⟩ ⟨10119, by decide⟩ ⟨10120, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135323) = [(10118, 2), (10119, 2), (10120, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum101 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum102 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum103 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R050.datum101 (mem050 Elkies28.K28R050.datum101 hm0) ⟨10118, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R050.datum102 (mem050 Elkies28.K28R050.datum102 hm1) ⟨10119, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R050.datum103 (mem050 Elkies28.K28R050.datum103 hm2) ⟨10120, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135323

namespace Row135324
local instance : Fact (Nat.Prime 106411) := ⟨Elkies28.K28R050.datum105.prime⟩
noncomputable def split : SplitData 106411 where
  t0 := Elkies28.K28R050.datum105.translatedRoot
  t1 := Elkies28.K28R050.datum106.translatedRoot
  t2 := Elkies28.K28R050.datum107.translatedRoot
  exponent := Elkies28.K28R050.datum105.exponent
  root0 := Elkies28.K28R050.datum105.root
  root1 := Elkies28.K28R050.datum106.root
  root2 := Elkies28.K28R050.datum107.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135324)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10122, by decide⟩ ⟨10123, by decide⟩ ⟨10124, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135324) = [(10122, 2), (10123, 2), (10124, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum105 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum106 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum107 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R050.datum105 (mem050 Elkies28.K28R050.datum105 hm0) ⟨10122, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R050.datum106 (mem050 Elkies28.K28R050.datum106 hm1) ⟨10123, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R050.datum107 (mem050 Elkies28.K28R050.datum107 hm2) ⟨10124, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135324

namespace Row135325
local instance : Fact (Nat.Prime 106591) := ⟨Elkies28.K28R050.datum117.prime⟩
noncomputable def split : SplitData 106591 where
  t0 := Elkies28.K28R050.datum117.translatedRoot
  t1 := Elkies28.K28R050.datum118.translatedRoot
  t2 := Elkies28.K28R050.datum119.translatedRoot
  exponent := Elkies28.K28R050.datum117.exponent
  root0 := Elkies28.K28R050.datum117.root
  root1 := Elkies28.K28R050.datum118.root
  root2 := Elkies28.K28R050.datum119.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135325)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10134, by decide⟩ ⟨10135, by decide⟩ ⟨10136, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135325) = [(10134, 2), (10135, 2), (10136, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum117 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum118 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum119 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R050.datum117 (mem050 Elkies28.K28R050.datum117 hm0) ⟨10134, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R050.datum118 (mem050 Elkies28.K28R050.datum118 hm1) ⟨10135, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R050.datum119 (mem050 Elkies28.K28R050.datum119 hm2) ⟨10136, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135325

namespace Row135326
local instance : Fact (Nat.Prime 106693) := ⟨Elkies28.K28R050.datum126.prime⟩
noncomputable def split : SplitData 106693 where
  t0 := Elkies28.K28R050.datum126.translatedRoot
  t1 := Elkies28.K28R050.datum127.translatedRoot
  t2 := Elkies28.K28R050.datum128.translatedRoot
  exponent := Elkies28.K28R050.datum126.exponent
  root0 := Elkies28.K28R050.datum126.root
  root1 := Elkies28.K28R050.datum127.root
  root2 := Elkies28.K28R050.datum128.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135326)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10143, by decide⟩ ⟨10144, by decide⟩ ⟨10145, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135326) = [(10143, 2), (10144, 2), (10145, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum126 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum127 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum128 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R050.datum126 (mem050 Elkies28.K28R050.datum126 hm0) ⟨10143, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R050.datum127 (mem050 Elkies28.K28R050.datum127 hm1) ⟨10144, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R050.datum128 (mem050 Elkies28.K28R050.datum128 hm2) ⟨10145, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135326

namespace Row135327
local instance : Fact (Nat.Prime 106787) := ⟨Elkies28.K28R050.datum134.prime⟩
noncomputable def split : SplitData 106787 where
  t0 := Elkies28.K28R050.datum134.translatedRoot
  t1 := Elkies28.K28R050.datum135.translatedRoot
  t2 := Elkies28.K28R050.datum136.translatedRoot
  exponent := Elkies28.K28R050.datum134.exponent
  root0 := Elkies28.K28R050.datum134.root
  root1 := Elkies28.K28R050.datum135.root
  root2 := Elkies28.K28R050.datum136.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135327)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10151, by decide⟩ ⟨10152, by decide⟩ ⟨10153, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135327) = [(10151, 2), (10152, 2), (10153, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum134 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum135 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum136 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R050.datum134 (mem050 Elkies28.K28R050.datum134 hm0) ⟨10151, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R050.datum135 (mem050 Elkies28.K28R050.datum135 hm1) ⟨10152, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R050.datum136 (mem050 Elkies28.K28R050.datum136 hm2) ⟨10153, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135327

namespace Row135328
local instance : Fact (Nat.Prime 106801) := ⟨Elkies28.K28R050.datum137.prime⟩
noncomputable def split : SplitData 106801 where
  t0 := Elkies28.K28R050.datum137.translatedRoot
  t1 := Elkies28.K28R050.datum138.translatedRoot
  t2 := Elkies28.K28R050.datum139.translatedRoot
  exponent := Elkies28.K28R050.datum137.exponent
  root0 := Elkies28.K28R050.datum137.root
  root1 := Elkies28.K28R050.datum138.root
  root2 := Elkies28.K28R050.datum139.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135328)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10154, by decide⟩ ⟨10155, by decide⟩ ⟨10156, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135328) = [(10154, 2), (10155, 2), (10156, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum137 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum138 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum139 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R050.datum137 (mem050 Elkies28.K28R050.datum137 hm0) ⟨10154, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R050.datum138 (mem050 Elkies28.K28R050.datum138 hm1) ⟨10155, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R050.datum139 (mem050 Elkies28.K28R050.datum139 hm2) ⟨10156, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135328

namespace Row135329
local instance : Fact (Nat.Prime 106823) := ⟨Elkies28.K28R050.datum140.prime⟩
noncomputable def split : SplitData 106823 where
  t0 := Elkies28.K28R050.datum140.translatedRoot
  t1 := Elkies28.K28R050.datum141.translatedRoot
  t2 := Elkies28.K28R050.datum142.translatedRoot
  exponent := Elkies28.K28R050.datum140.exponent
  root0 := Elkies28.K28R050.datum140.root
  root1 := Elkies28.K28R050.datum141.root
  root2 := Elkies28.K28R050.datum142.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135329)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10157, by decide⟩ ⟨10158, by decide⟩ ⟨10159, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135329) = [(10157, 2), (10158, 2), (10159, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum140 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum141 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum142 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R050.datum140 (mem050 Elkies28.K28R050.datum140 hm0) ⟨10157, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R050.datum141 (mem050 Elkies28.K28R050.datum141 hm1) ⟨10158, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R050.datum142 (mem050 Elkies28.K28R050.datum142 hm2) ⟨10159, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135329

namespace Row135330
local instance : Fact (Nat.Prime 106937) := ⟨Elkies28.K28R050.datum151.prime⟩
noncomputable def split : SplitData 106937 where
  t0 := Elkies28.K28R050.datum151.translatedRoot
  t1 := Elkies28.K28R050.datum152.translatedRoot
  t2 := Elkies28.K28R050.datum153.translatedRoot
  exponent := Elkies28.K28R050.datum151.exponent
  root0 := Elkies28.K28R050.datum151.root
  root1 := Elkies28.K28R050.datum152.root
  root2 := Elkies28.K28R050.datum153.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135330)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10168, by decide⟩ ⟨10169, by decide⟩ ⟨10170, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135330) = [(10168, 2), (10169, 2), (10170, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum151 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum152 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum153 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R050.datum151 (mem050 Elkies28.K28R050.datum151 hm0) ⟨10168, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R050.datum152 (mem050 Elkies28.K28R050.datum152 hm1) ⟨10169, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R050.datum153 (mem050 Elkies28.K28R050.datum153 hm2) ⟨10170, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135330

namespace Row135331
local instance : Fact (Nat.Prime 106961) := ⟨Elkies28.K28R050.datum154.prime⟩
noncomputable def split : SplitData 106961 where
  t0 := Elkies28.K28R050.datum154.translatedRoot
  t1 := Elkies28.K28R050.datum155.translatedRoot
  t2 := Elkies28.K28R050.datum156.translatedRoot
  exponent := Elkies28.K28R050.datum154.exponent
  root0 := Elkies28.K28R050.datum154.root
  root1 := Elkies28.K28R050.datum155.root
  root2 := Elkies28.K28R050.datum156.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135331)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10171, by decide⟩ ⟨10172, by decide⟩ ⟨10173, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135331) = [(10171, 2), (10172, 2), (10173, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum154 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum155 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum156 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R050.datum154 (mem050 Elkies28.K28R050.datum154 hm0) ⟨10171, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R050.datum155 (mem050 Elkies28.K28R050.datum155 hm1) ⟨10172, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R050.datum156 (mem050 Elkies28.K28R050.datum156 hm2) ⟨10173, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135331

namespace Row135332
local instance : Fact (Nat.Prime 106979) := ⟨Elkies28.K28R050.datum158.prime⟩
noncomputable def split : SplitData 106979 where
  t0 := Elkies28.K28R050.datum158.translatedRoot
  t1 := Elkies28.K28R050.datum159.translatedRoot
  t2 := Elkies28.K28R050.datum160.translatedRoot
  exponent := Elkies28.K28R050.datum158.exponent
  root0 := Elkies28.K28R050.datum158.root
  root1 := Elkies28.K28R050.datum159.root
  root2 := Elkies28.K28R050.datum160.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135332)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10175, by decide⟩ ⟨10176, by decide⟩ ⟨10177, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135332) = [(10175, 2), (10176, 2), (10177, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum158 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum159 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum160 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R050.datum158 (mem050 Elkies28.K28R050.datum158 hm0) ⟨10175, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R050.datum159 (mem050 Elkies28.K28R050.datum159 hm1) ⟨10176, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R050.datum160 (mem050 Elkies28.K28R050.datum160 hm2) ⟨10177, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135332

namespace Row135333
local instance : Fact (Nat.Prime 107071) := ⟨Elkies28.K28R050.datum164.prime⟩
noncomputable def split : SplitData 107071 where
  t0 := Elkies28.K28R050.datum164.translatedRoot
  t1 := Elkies28.K28R050.datum165.translatedRoot
  t2 := Elkies28.K28R050.datum166.translatedRoot
  exponent := Elkies28.K28R050.datum164.exponent
  root0 := Elkies28.K28R050.datum164.root
  root1 := Elkies28.K28R050.datum165.root
  root2 := Elkies28.K28R050.datum166.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135333)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10181, by decide⟩ ⟨10182, by decide⟩ ⟨10183, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135333) = [(10181, 2), (10182, 2), (10183, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum164 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum165 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum166 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R050.datum164 (mem050 Elkies28.K28R050.datum164 hm0) ⟨10181, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R050.datum165 (mem050 Elkies28.K28R050.datum165 hm1) ⟨10182, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R050.datum166 (mem050 Elkies28.K28R050.datum166 hm2) ⟨10183, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135333

namespace Row135334
local instance : Fact (Nat.Prime 107251) := ⟨Elkies28.K28R050.datum175.prime⟩
noncomputable def split : SplitData 107251 where
  t0 := Elkies28.K28R050.datum175.translatedRoot
  t1 := Elkies28.K28R050.datum176.translatedRoot
  t2 := Elkies28.K28R050.datum177.translatedRoot
  exponent := Elkies28.K28R050.datum175.exponent
  root0 := Elkies28.K28R050.datum175.root
  root1 := Elkies28.K28R050.datum176.root
  root2 := Elkies28.K28R050.datum177.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135334)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10192, by decide⟩ ⟨10193, by decide⟩ ⟨10194, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135334) = [(10192, 2), (10193, 2), (10194, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum175 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum176 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum177 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R050.datum175 (mem050 Elkies28.K28R050.datum175 hm0) ⟨10192, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R050.datum176 (mem050 Elkies28.K28R050.datum176 hm1) ⟨10193, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R050.datum177 (mem050 Elkies28.K28R050.datum177 hm2) ⟨10194, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135334

namespace Row135335
local instance : Fact (Nat.Prime 107279) := ⟨Elkies28.K28R050.datum179.prime⟩
noncomputable def split : SplitData 107279 where
  t0 := Elkies28.K28R050.datum179.translatedRoot
  t1 := Elkies28.K28R050.datum180.translatedRoot
  t2 := Elkies28.K28R050.datum181.translatedRoot
  exponent := Elkies28.K28R050.datum179.exponent
  root0 := Elkies28.K28R050.datum179.root
  root1 := Elkies28.K28R050.datum180.root
  root2 := Elkies28.K28R050.datum181.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135335)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10196, by decide⟩ ⟨10197, by decide⟩ ⟨10198, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135335) = [(10196, 2), (10197, 2), (10198, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum179 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum180 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum181 ∈ Elkies28.K28C050.rawData := by simp [Elkies28.K28C050.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R050.datum179 (mem050 Elkies28.K28R050.datum179 hm0) ⟨10196, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R050.datum180 (mem050 Elkies28.K28R050.datum180 hm1) ⟨10197, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R050.datum181 (mem050 Elkies28.K28R050.datum181 hm2) ⟨10198, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135335

namespace Row135336
local instance : Fact (Nat.Prime 107621) := ⟨Elkies28.K28R050.datum193.prime⟩
noncomputable def split : SplitData 107621 where
  t0 := Elkies28.K28R050.datum193.translatedRoot
  t1 := Elkies28.K28R050.datum194.translatedRoot
  t2 := Elkies28.K28R050.datum195.translatedRoot
  exponent := Elkies28.K28R050.datum193.exponent
  root0 := Elkies28.K28R050.datum193.root
  root1 := Elkies28.K28R050.datum194.root
  root2 := Elkies28.K28R050.datum195.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135336)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10210, by decide⟩ ⟨10211, by decide⟩ ⟨10212, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135336) = [(10210, 2), (10211, 2), (10212, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum193 ∈ Elkies28.K28C051.rawData := by simp [Elkies28.K28C051.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum194 ∈ Elkies28.K28C051.rawData := by simp [Elkies28.K28C051.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum195 ∈ Elkies28.K28C051.rawData := by simp [Elkies28.K28C051.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R050.datum193 (mem051 Elkies28.K28R050.datum193 hm0) ⟨10210, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R050.datum194 (mem051 Elkies28.K28R050.datum194 hm1) ⟨10211, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R050.datum195 (mem051 Elkies28.K28R050.datum195 hm2) ⟨10212, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135336

namespace Row135337
local instance : Fact (Nat.Prime 107699) := ⟨Elkies28.K28R051.datum000.prime⟩
noncomputable def split : SplitData 107699 where
  t0 := Elkies28.K28R051.datum000.translatedRoot
  t1 := Elkies28.K28R051.datum001.translatedRoot
  t2 := Elkies28.K28R051.datum002.translatedRoot
  exponent := Elkies28.K28R051.datum000.exponent
  root0 := Elkies28.K28R051.datum000.root
  root1 := Elkies28.K28R051.datum001.root
  root2 := Elkies28.K28R051.datum002.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135337)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10217, by decide⟩ ⟨10218, by decide⟩ ⟨10219, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135337) = [(10217, 2), (10218, 2), (10219, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum000 ∈ Elkies28.K28C051.rawData := by simp [Elkies28.K28C051.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum001 ∈ Elkies28.K28C051.rawData := by simp [Elkies28.K28C051.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum002 ∈ Elkies28.K28C051.rawData := by simp [Elkies28.K28C051.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R051.datum000 (mem051 Elkies28.K28R051.datum000 hm0) ⟨10217, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R051.datum001 (mem051 Elkies28.K28R051.datum001 hm1) ⟨10218, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R051.datum002 (mem051 Elkies28.K28R051.datum002 hm2) ⟨10219, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135337

namespace Row135338
local instance : Fact (Nat.Prime 107741) := ⟨Elkies28.K28R051.datum005.prime⟩
noncomputable def split : SplitData 107741 where
  t0 := Elkies28.K28R051.datum005.translatedRoot
  t1 := Elkies28.K28R051.datum006.translatedRoot
  t2 := Elkies28.K28R051.datum007.translatedRoot
  exponent := Elkies28.K28R051.datum005.exponent
  root0 := Elkies28.K28R051.datum005.root
  root1 := Elkies28.K28R051.datum006.root
  root2 := Elkies28.K28R051.datum007.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135338)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10222, by decide⟩ ⟨10223, by decide⟩ ⟨10224, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135338) = [(10222, 2), (10223, 2), (10224, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum005 ∈ Elkies28.K28C051.rawData := by simp [Elkies28.K28C051.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum006 ∈ Elkies28.K28C051.rawData := by simp [Elkies28.K28C051.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum007 ∈ Elkies28.K28C051.rawData := by simp [Elkies28.K28C051.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R051.datum005 (mem051 Elkies28.K28R051.datum005 hm0) ⟨10222, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R051.datum006 (mem051 Elkies28.K28R051.datum006 hm1) ⟨10223, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R051.datum007 (mem051 Elkies28.K28R051.datum007 hm2) ⟨10224, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135338

namespace Row135339
local instance : Fact (Nat.Prime 107777) := ⟨Elkies28.K28R051.datum010.prime⟩
noncomputable def split : SplitData 107777 where
  t0 := Elkies28.K28R051.datum010.translatedRoot
  t1 := Elkies28.K28R051.datum011.translatedRoot
  t2 := Elkies28.K28R051.datum012.translatedRoot
  exponent := Elkies28.K28R051.datum010.exponent
  root0 := Elkies28.K28R051.datum010.root
  root1 := Elkies28.K28R051.datum011.root
  root2 := Elkies28.K28R051.datum012.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135339)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10227, by decide⟩ ⟨10228, by decide⟩ ⟨10229, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135339) = [(10227, 2), (10228, 2), (10229, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum010 ∈ Elkies28.K28C051.rawData := by simp [Elkies28.K28C051.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum011 ∈ Elkies28.K28C051.rawData := by simp [Elkies28.K28C051.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum012 ∈ Elkies28.K28C051.rawData := by simp [Elkies28.K28C051.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R051.datum010 (mem051 Elkies28.K28R051.datum010 hm0) ⟨10227, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R051.datum011 (mem051 Elkies28.K28R051.datum011 hm1) ⟨10228, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R051.datum012 (mem051 Elkies28.K28R051.datum012 hm2) ⟨10229, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135339

namespace Row135340
local instance : Fact (Nat.Prime 107827) := ⟨Elkies28.K28R051.datum014.prime⟩
noncomputable def split : SplitData 107827 where
  t0 := Elkies28.K28R051.datum014.translatedRoot
  t1 := Elkies28.K28R051.datum015.translatedRoot
  t2 := Elkies28.K28R051.datum016.translatedRoot
  exponent := Elkies28.K28R051.datum014.exponent
  root0 := Elkies28.K28R051.datum014.root
  root1 := Elkies28.K28R051.datum015.root
  root2 := Elkies28.K28R051.datum016.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135340)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10231, by decide⟩ ⟨10232, by decide⟩ ⟨10233, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135340) = [(10231, 2), (10232, 2), (10233, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum014 ∈ Elkies28.K28C051.rawData := by simp [Elkies28.K28C051.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum015 ∈ Elkies28.K28C051.rawData := by simp [Elkies28.K28C051.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum016 ∈ Elkies28.K28C051.rawData := by simp [Elkies28.K28C051.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R051.datum014 (mem051 Elkies28.K28R051.datum014 hm0) ⟨10231, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R051.datum015 (mem051 Elkies28.K28R051.datum015 hm1) ⟨10232, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R051.datum016 (mem051 Elkies28.K28R051.datum016 hm2) ⟨10233, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135340

namespace Row135341
local instance : Fact (Nat.Prime 108107) := ⟨Elkies28.K28R051.datum032.prime⟩
noncomputable def split : SplitData 108107 where
  t0 := Elkies28.K28R051.datum032.translatedRoot
  t1 := Elkies28.K28R051.datum033.translatedRoot
  t2 := Elkies28.K28R051.datum034.translatedRoot
  exponent := Elkies28.K28R051.datum032.exponent
  root0 := Elkies28.K28R051.datum032.root
  root1 := Elkies28.K28R051.datum033.root
  root2 := Elkies28.K28R051.datum034.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135341)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10249, by decide⟩ ⟨10250, by decide⟩ ⟨10251, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135341) = [(10249, 2), (10250, 2), (10251, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum032 ∈ Elkies28.K28C051.rawData := by simp [Elkies28.K28C051.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum033 ∈ Elkies28.K28C051.rawData := by simp [Elkies28.K28C051.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum034 ∈ Elkies28.K28C051.rawData := by simp [Elkies28.K28C051.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R051.datum032 (mem051 Elkies28.K28R051.datum032 hm0) ⟨10249, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R051.datum033 (mem051 Elkies28.K28R051.datum033 hm1) ⟨10250, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R051.datum034 (mem051 Elkies28.K28R051.datum034 hm2) ⟨10251, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135341

namespace Row135342
local instance : Fact (Nat.Prime 108131) := ⟨Elkies28.K28R051.datum037.prime⟩
noncomputable def split : SplitData 108131 where
  t0 := Elkies28.K28R051.datum037.translatedRoot
  t1 := Elkies28.K28R051.datum038.translatedRoot
  t2 := Elkies28.K28R051.datum039.translatedRoot
  exponent := Elkies28.K28R051.datum037.exponent
  root0 := Elkies28.K28R051.datum037.root
  root1 := Elkies28.K28R051.datum038.root
  root2 := Elkies28.K28R051.datum039.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135342)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10254, by decide⟩ ⟨10255, by decide⟩ ⟨10256, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135342) = [(10254, 2), (10255, 2), (10256, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum037 ∈ Elkies28.K28C051.rawData := by simp [Elkies28.K28C051.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum038 ∈ Elkies28.K28C051.rawData := by simp [Elkies28.K28C051.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum039 ∈ Elkies28.K28C051.rawData := by simp [Elkies28.K28C051.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R051.datum037 (mem051 Elkies28.K28R051.datum037 hm0) ⟨10254, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R051.datum038 (mem051 Elkies28.K28R051.datum038 hm1) ⟨10255, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R051.datum039 (mem051 Elkies28.K28R051.datum039 hm2) ⟨10256, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135342

namespace Row135343
local instance : Fact (Nat.Prime 108203) := ⟨Elkies28.K28R051.datum046.prime⟩
noncomputable def split : SplitData 108203 where
  t0 := Elkies28.K28R051.datum046.translatedRoot
  t1 := Elkies28.K28R051.datum047.translatedRoot
  t2 := Elkies28.K28R051.datum048.translatedRoot
  exponent := Elkies28.K28R051.datum046.exponent
  root0 := Elkies28.K28R051.datum046.root
  root1 := Elkies28.K28R051.datum047.root
  root2 := Elkies28.K28R051.datum048.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135343)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10263, by decide⟩ ⟨10264, by decide⟩ ⟨10265, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135343) = [(10263, 2), (10264, 2), (10265, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum046 ∈ Elkies28.K28C051.rawData := by simp [Elkies28.K28C051.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum047 ∈ Elkies28.K28C051.rawData := by simp [Elkies28.K28C051.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum048 ∈ Elkies28.K28C051.rawData := by simp [Elkies28.K28C051.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R051.datum046 (mem051 Elkies28.K28R051.datum046 hm0) ⟨10263, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R051.datum047 (mem051 Elkies28.K28R051.datum047 hm1) ⟨10264, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R051.datum048 (mem051 Elkies28.K28R051.datum048 hm2) ⟨10265, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135343

namespace Row135344
local instance : Fact (Nat.Prime 108401) := ⟨Elkies28.K28R051.datum059.prime⟩
noncomputable def split : SplitData 108401 where
  t0 := Elkies28.K28R051.datum059.translatedRoot
  t1 := Elkies28.K28R051.datum060.translatedRoot
  t2 := Elkies28.K28R051.datum061.translatedRoot
  exponent := Elkies28.K28R051.datum059.exponent
  root0 := Elkies28.K28R051.datum059.root
  root1 := Elkies28.K28R051.datum060.root
  root2 := Elkies28.K28R051.datum061.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135344)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10276, by decide⟩ ⟨10277, by decide⟩ ⟨10278, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135344) = [(10276, 2), (10277, 2), (10278, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum059 ∈ Elkies28.K28C051.rawData := by simp [Elkies28.K28C051.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum060 ∈ Elkies28.K28C051.rawData := by simp [Elkies28.K28C051.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum061 ∈ Elkies28.K28C051.rawData := by simp [Elkies28.K28C051.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R051.datum059 (mem051 Elkies28.K28R051.datum059 hm0) ⟨10276, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R051.datum060 (mem051 Elkies28.K28R051.datum060 hm1) ⟨10277, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R051.datum061 (mem051 Elkies28.K28R051.datum061 hm2) ⟨10278, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135344

namespace Row135345
local instance : Fact (Nat.Prime 108413) := ⟨Elkies28.K28R051.datum062.prime⟩
noncomputable def split : SplitData 108413 where
  t0 := Elkies28.K28R051.datum062.translatedRoot
  t1 := Elkies28.K28R051.datum063.translatedRoot
  t2 := Elkies28.K28R051.datum064.translatedRoot
  exponent := Elkies28.K28R051.datum062.exponent
  root0 := Elkies28.K28R051.datum062.root
  root1 := Elkies28.K28R051.datum063.root
  root2 := Elkies28.K28R051.datum064.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135345)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10279, by decide⟩ ⟨10280, by decide⟩ ⟨10281, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135345) = [(10279, 2), (10280, 2), (10281, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum062 ∈ Elkies28.K28C051.rawData := by simp [Elkies28.K28C051.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum063 ∈ Elkies28.K28C051.rawData := by simp [Elkies28.K28C051.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum064 ∈ Elkies28.K28C051.rawData := by simp [Elkies28.K28C051.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R051.datum062 (mem051 Elkies28.K28R051.datum062 hm0) ⟨10279, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R051.datum063 (mem051 Elkies28.K28R051.datum063 hm1) ⟨10280, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R051.datum064 (mem051 Elkies28.K28R051.datum064 hm2) ⟨10281, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135345

namespace Row135346
local instance : Fact (Nat.Prime 108421) := ⟨Elkies28.K28R051.datum065.prime⟩
noncomputable def split : SplitData 108421 where
  t0 := Elkies28.K28R051.datum065.translatedRoot
  t1 := Elkies28.K28R051.datum066.translatedRoot
  t2 := Elkies28.K28R051.datum067.translatedRoot
  exponent := Elkies28.K28R051.datum065.exponent
  root0 := Elkies28.K28R051.datum065.root
  root1 := Elkies28.K28R051.datum066.root
  root2 := Elkies28.K28R051.datum067.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135346)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10282, by decide⟩ ⟨10283, by decide⟩ ⟨10284, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135346) = [(10282, 2), (10283, 2), (10284, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum065 ∈ Elkies28.K28C051.rawData := by simp [Elkies28.K28C051.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum066 ∈ Elkies28.K28C051.rawData := by simp [Elkies28.K28C051.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum067 ∈ Elkies28.K28C051.rawData := by simp [Elkies28.K28C051.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R051.datum065 (mem051 Elkies28.K28R051.datum065 hm0) ⟨10282, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R051.datum066 (mem051 Elkies28.K28R051.datum066 hm1) ⟨10283, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R051.datum067 (mem051 Elkies28.K28R051.datum067 hm2) ⟨10284, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135346

namespace Row135347
local instance : Fact (Nat.Prime 108457) := ⟨Elkies28.K28R051.datum069.prime⟩
noncomputable def split : SplitData 108457 where
  t0 := Elkies28.K28R051.datum069.translatedRoot
  t1 := Elkies28.K28R051.datum070.translatedRoot
  t2 := Elkies28.K28R051.datum071.translatedRoot
  exponent := Elkies28.K28R051.datum069.exponent
  root0 := Elkies28.K28R051.datum069.root
  root1 := Elkies28.K28R051.datum070.root
  root2 := Elkies28.K28R051.datum071.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135347)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨10286, by decide⟩ ⟨10287, by decide⟩ ⟨10288, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135347) = [(10286, 2), (10287, 2), (10288, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum069 ∈ Elkies28.K28C051.rawData := by simp [Elkies28.K28C051.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum070 ∈ Elkies28.K28C051.rawData := by simp [Elkies28.K28C051.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum071 ∈ Elkies28.K28C051.rawData := by simp [Elkies28.K28C051.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R051.datum069 (mem051 Elkies28.K28R051.datum069 hm0) ⟨10286, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R051.datum070 (mem051 Elkies28.K28R051.datum070 hm1) ⟨10287, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R051.datum071 (mem051 Elkies28.K28R051.datum071 hm2) ⟨10288, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135347

def part000 : List (Fin 149155) := [rowFin 135248, rowFin 135249, rowFin 135250, rowFin 135251, rowFin 135252, rowFin 135253, rowFin 135254, rowFin 135255, rowFin 135256, rowFin 135257]

def part001 : List (Fin 149155) := [rowFin 135258, rowFin 135259, rowFin 135260, rowFin 135261, rowFin 135262, rowFin 135263, rowFin 135264, rowFin 135265, rowFin 135266, rowFin 135267]

def part002 : List (Fin 149155) := [rowFin 135268, rowFin 135269, rowFin 135270, rowFin 135271, rowFin 135272, rowFin 135273, rowFin 135274, rowFin 135275, rowFin 135276, rowFin 135277]

def part003 : List (Fin 149155) := [rowFin 135278, rowFin 135279, rowFin 135280, rowFin 135281, rowFin 135282, rowFin 135283, rowFin 135284, rowFin 135285, rowFin 135286, rowFin 135287]

def part004 : List (Fin 149155) := [rowFin 135288, rowFin 135289, rowFin 135290, rowFin 135291, rowFin 135292, rowFin 135293, rowFin 135294, rowFin 135295, rowFin 135296, rowFin 135297]

def part005 : List (Fin 149155) := [rowFin 135298, rowFin 135299, rowFin 135300, rowFin 135301, rowFin 135302, rowFin 135303, rowFin 135304, rowFin 135305, rowFin 135306, rowFin 135307]

def part006 : List (Fin 149155) := [rowFin 135308, rowFin 135309, rowFin 135310, rowFin 135311, rowFin 135312, rowFin 135313, rowFin 135314, rowFin 135315, rowFin 135316, rowFin 135317]

def part007 : List (Fin 149155) := [rowFin 135318, rowFin 135319, rowFin 135320, rowFin 135321, rowFin 135322, rowFin 135323, rowFin 135324, rowFin 135325, rowFin 135326, rowFin 135327]

def part008 : List (Fin 149155) := [rowFin 135328, rowFin 135329, rowFin 135330, rowFin 135331, rowFin 135332, rowFin 135333, rowFin 135334, rowFin 135335, rowFin 135336, rowFin 135337]

def part009 : List (Fin 149155) := [rowFin 135338, rowFin 135339, rowFin 135340, rowFin 135341, rowFin 135342, rowFin 135343, rowFin 135344, rowFin 135345, rowFin 135346, rowFin 135347]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135248.done (And.intro Row135249.done (And.intro Row135250.done (And.intro Row135251.done (And.intro Row135252.done (And.intro Row135253.done (And.intro Row135254.done (And.intro Row135255.done (And.intro Row135256.done (Row135257.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135258.done (And.intro Row135259.done (And.intro Row135260.done (And.intro Row135261.done (And.intro Row135262.done (And.intro Row135263.done (And.intro Row135264.done (And.intro Row135265.done (And.intro Row135266.done (Row135267.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135268.done (And.intro Row135269.done (And.intro Row135270.done (And.intro Row135271.done (And.intro Row135272.done (And.intro Row135273.done (And.intro Row135274.done (And.intro Row135275.done (And.intro Row135276.done (Row135277.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135278.done (And.intro Row135279.done (And.intro Row135280.done (And.intro Row135281.done (And.intro Row135282.done (And.intro Row135283.done (And.intro Row135284.done (And.intro Row135285.done (And.intro Row135286.done (Row135287.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135288.done (And.intro Row135289.done (And.intro Row135290.done (And.intro Row135291.done (And.intro Row135292.done (And.intro Row135293.done (And.intro Row135294.done (And.intro Row135295.done (And.intro Row135296.done (Row135297.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135298.done (And.intro Row135299.done (And.intro Row135300.done (And.intro Row135301.done (And.intro Row135302.done (And.intro Row135303.done (And.intro Row135304.done (And.intro Row135305.done (And.intro Row135306.done (Row135307.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135308.done (And.intro Row135309.done (And.intro Row135310.done (And.intro Row135311.done (And.intro Row135312.done (And.intro Row135313.done (And.intro Row135314.done (And.intro Row135315.done (And.intro Row135316.done (Row135317.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135318.done (And.intro Row135319.done (And.intro Row135320.done (And.intro Row135321.done (And.intro Row135322.done (And.intro Row135323.done (And.intro Row135324.done (And.intro Row135325.done (And.intro Row135326.done (Row135327.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135328.done (And.intro Row135329.done (And.intro Row135330.done (And.intro Row135331.done (And.intro Row135332.done (And.intro Row135333.done (And.intro Row135334.done (And.intro Row135335.done (And.intro Row135336.done (Row135337.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135338.done (And.intro Row135339.done (And.intro Row135340.done (And.intro Row135341.done (And.intro Row135342.done (And.intro Row135343.done (And.intro Row135344.done (And.intro Row135345.done (And.intro Row135346.done (Row135347.done)))))))))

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
end Elkies28.ScalarShards.G017
