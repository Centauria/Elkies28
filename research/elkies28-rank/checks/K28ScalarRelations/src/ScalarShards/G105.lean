import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Z015

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G105
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem312 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C312.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N004.rawData,
    Elkies28.K28T00N039.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))))))))))))

private lemma mem313 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C313.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N004.rawData,
    Elkies28.K28T00N039.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))

private lemma mem314 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C314.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N004.rawData,
    Elkies28.K28T00N039.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))

private lemma mem315 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C315.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N004.rawData,
    Elkies28.K28T00N039.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))

namespace Row144048
local instance : Fact (Nat.Prime 782501) := ⟨Elkies28.K28Z015.datum043.prime⟩
noncomputable def split : SplitData 782501 where
  t0 := Elkies28.K28Z015.datum043.translatedRoot
  t1 := Elkies28.K28Z015.datum044.translatedRoot
  t2 := Elkies28.K28Z015.datum045.translatedRoot
  exponent := Elkies28.K28Z015.datum043.exponent
  root0 := Elkies28.K28Z015.datum043.root
  root1 := Elkies28.K28Z015.datum044.root
  root2 := Elkies28.K28Z015.datum045.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144048)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62460, by decide⟩ ⟨62461, by decide⟩ ⟨62462, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144048) = [(62460, 2), (62461, 2), (62462, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum043 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum044 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum045 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum043 (mem312 Elkies28.K28Z015.datum043 hm0) ⟨62460, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum044 (mem312 Elkies28.K28Z015.datum044 hm1) ⟨62461, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum045 (mem312 Elkies28.K28Z015.datum045 hm2) ⟨62462, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144048

namespace Row144049
local instance : Fact (Nat.Prime 782641) := ⟨Elkies28.K28Z015.datum048.prime⟩
noncomputable def split : SplitData 782641 where
  t0 := Elkies28.K28Z015.datum048.translatedRoot
  t1 := Elkies28.K28Z015.datum049.translatedRoot
  t2 := Elkies28.K28Z015.datum050.translatedRoot
  exponent := Elkies28.K28Z015.datum048.exponent
  root0 := Elkies28.K28Z015.datum048.root
  root1 := Elkies28.K28Z015.datum049.root
  root2 := Elkies28.K28Z015.datum050.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144049)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62465, by decide⟩ ⟨62466, by decide⟩ ⟨62467, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144049) = [(62465, 2), (62466, 2), (62467, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum048 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum049 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum050 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum048 (mem312 Elkies28.K28Z015.datum048 hm0) ⟨62465, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum049 (mem312 Elkies28.K28Z015.datum049 hm1) ⟨62466, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum050 (mem312 Elkies28.K28Z015.datum050 hm2) ⟨62467, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144049

namespace Row144050
local instance : Fact (Nat.Prime 782711) := ⟨Elkies28.K28Z015.datum056.prime⟩
noncomputable def split : SplitData 782711 where
  t0 := Elkies28.K28Z015.datum056.translatedRoot
  t1 := Elkies28.K28Z015.datum057.translatedRoot
  t2 := Elkies28.K28Z015.datum058.translatedRoot
  exponent := Elkies28.K28Z015.datum056.exponent
  root0 := Elkies28.K28Z015.datum056.root
  root1 := Elkies28.K28Z015.datum057.root
  root2 := Elkies28.K28Z015.datum058.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144050)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62473, by decide⟩ ⟨62474, by decide⟩ ⟨62475, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144050) = [(62473, 2), (62474, 2), (62475, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum056 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum057 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum058 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum056 (mem312 Elkies28.K28Z015.datum056 hm0) ⟨62473, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum057 (mem312 Elkies28.K28Z015.datum057 hm1) ⟨62474, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum058 (mem312 Elkies28.K28Z015.datum058 hm2) ⟨62475, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144050

namespace Row144051
local instance : Fact (Nat.Prime 783131) := ⟨Elkies28.K28Z015.datum074.prime⟩
noncomputable def split : SplitData 783131 where
  t0 := Elkies28.K28Z015.datum074.translatedRoot
  t1 := Elkies28.K28Z015.datum075.translatedRoot
  t2 := Elkies28.K28Z015.datum076.translatedRoot
  exponent := Elkies28.K28Z015.datum074.exponent
  root0 := Elkies28.K28Z015.datum074.root
  root1 := Elkies28.K28Z015.datum075.root
  root2 := Elkies28.K28Z015.datum076.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144051)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62491, by decide⟩ ⟨62492, by decide⟩ ⟨62493, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144051) = [(62491, 2), (62492, 2), (62493, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum074 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum075 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum076 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum074 (mem312 Elkies28.K28Z015.datum074 hm0) ⟨62491, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum075 (mem312 Elkies28.K28Z015.datum075 hm1) ⟨62492, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum076 (mem312 Elkies28.K28Z015.datum076 hm2) ⟨62493, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144051

namespace Row144052
local instance : Fact (Nat.Prime 783193) := ⟨Elkies28.K28Z015.datum080.prime⟩
noncomputable def split : SplitData 783193 where
  t0 := Elkies28.K28Z015.datum080.translatedRoot
  t1 := Elkies28.K28Z015.datum081.translatedRoot
  t2 := Elkies28.K28Z015.datum082.translatedRoot
  exponent := Elkies28.K28Z015.datum080.exponent
  root0 := Elkies28.K28Z015.datum080.root
  root1 := Elkies28.K28Z015.datum081.root
  root2 := Elkies28.K28Z015.datum082.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144052)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62497, by decide⟩ ⟨62498, by decide⟩ ⟨62499, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144052) = [(62497, 2), (62498, 2), (62499, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum080 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum081 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum082 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum080 (mem312 Elkies28.K28Z015.datum080 hm0) ⟨62497, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum081 (mem312 Elkies28.K28Z015.datum081 hm1) ⟨62498, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum082 (mem312 Elkies28.K28Z015.datum082 hm2) ⟨62499, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144052

namespace Row144053
local instance : Fact (Nat.Prime 783257) := ⟨Elkies28.K28Z015.datum085.prime⟩
noncomputable def split : SplitData 783257 where
  t0 := Elkies28.K28Z015.datum085.translatedRoot
  t1 := Elkies28.K28Z015.datum086.translatedRoot
  t2 := Elkies28.K28Z015.datum087.translatedRoot
  exponent := Elkies28.K28Z015.datum085.exponent
  root0 := Elkies28.K28Z015.datum085.root
  root1 := Elkies28.K28Z015.datum086.root
  root2 := Elkies28.K28Z015.datum087.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144053)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62502, by decide⟩ ⟨62503, by decide⟩ ⟨62504, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144053) = [(62502, 2), (62503, 2), (62504, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum085 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum086 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum087 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum085 (mem312 Elkies28.K28Z015.datum085 hm0) ⟨62502, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum086 (mem312 Elkies28.K28Z015.datum086 hm1) ⟨62503, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum087 (mem312 Elkies28.K28Z015.datum087 hm2) ⟨62504, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144053

namespace Row144054
local instance : Fact (Nat.Prime 783269) := ⟨Elkies28.K28Z015.datum089.prime⟩
noncomputable def split : SplitData 783269 where
  t0 := Elkies28.K28Z015.datum089.translatedRoot
  t1 := Elkies28.K28Z015.datum090.translatedRoot
  t2 := Elkies28.K28Z015.datum091.translatedRoot
  exponent := Elkies28.K28Z015.datum089.exponent
  root0 := Elkies28.K28Z015.datum089.root
  root1 := Elkies28.K28Z015.datum090.root
  root2 := Elkies28.K28Z015.datum091.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144054)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62506, by decide⟩ ⟨62507, by decide⟩ ⟨62508, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144054) = [(62506, 2), (62507, 2), (62508, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum089 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum090 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum091 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum089 (mem312 Elkies28.K28Z015.datum089 hm0) ⟨62506, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum090 (mem312 Elkies28.K28Z015.datum090 hm1) ⟨62507, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum091 (mem312 Elkies28.K28Z015.datum091 hm2) ⟨62508, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144054

namespace Row144055
local instance : Fact (Nat.Prime 783373) := ⟨Elkies28.K28Z015.datum096.prime⟩
noncomputable def split : SplitData 783373 where
  t0 := Elkies28.K28Z015.datum096.translatedRoot
  t1 := Elkies28.K28Z015.datum097.translatedRoot
  t2 := Elkies28.K28Z015.datum098.translatedRoot
  exponent := Elkies28.K28Z015.datum096.exponent
  root0 := Elkies28.K28Z015.datum096.root
  root1 := Elkies28.K28Z015.datum097.root
  root2 := Elkies28.K28Z015.datum098.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144055)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62513, by decide⟩ ⟨62514, by decide⟩ ⟨62515, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144055) = [(62513, 2), (62514, 2), (62515, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum096 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum097 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum098 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum096 (mem312 Elkies28.K28Z015.datum096 hm0) ⟨62513, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum097 (mem312 Elkies28.K28Z015.datum097 hm1) ⟨62514, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum098 (mem312 Elkies28.K28Z015.datum098 hm2) ⟨62515, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144055

namespace Row144056
local instance : Fact (Nat.Prime 783379) := ⟨Elkies28.K28Z015.datum099.prime⟩
noncomputable def split : SplitData 783379 where
  t0 := Elkies28.K28Z015.datum099.translatedRoot
  t1 := Elkies28.K28Z015.datum100.translatedRoot
  t2 := Elkies28.K28Z015.datum101.translatedRoot
  exponent := Elkies28.K28Z015.datum099.exponent
  root0 := Elkies28.K28Z015.datum099.root
  root1 := Elkies28.K28Z015.datum100.root
  root2 := Elkies28.K28Z015.datum101.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144056)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62516, by decide⟩ ⟨62517, by decide⟩ ⟨62518, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144056) = [(62516, 2), (62517, 2), (62518, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum099 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum100 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum101 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum099 (mem312 Elkies28.K28Z015.datum099 hm0) ⟨62516, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum100 (mem312 Elkies28.K28Z015.datum100 hm1) ⟨62517, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum101 (mem312 Elkies28.K28Z015.datum101 hm2) ⟨62518, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144056

namespace Row144057
local instance : Fact (Nat.Prime 783737) := ⟨Elkies28.K28Z015.datum117.prime⟩
noncomputable def split : SplitData 783737 where
  t0 := Elkies28.K28Z015.datum117.translatedRoot
  t1 := Elkies28.K28Z015.datum118.translatedRoot
  t2 := Elkies28.K28Z015.datum119.translatedRoot
  exponent := Elkies28.K28Z015.datum117.exponent
  root0 := Elkies28.K28Z015.datum117.root
  root1 := Elkies28.K28Z015.datum118.root
  root2 := Elkies28.K28Z015.datum119.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144057)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62534, by decide⟩ ⟨62535, by decide⟩ ⟨62536, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144057) = [(62534, 2), (62535, 2), (62536, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum117 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum118 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum119 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum117 (mem312 Elkies28.K28Z015.datum117 hm0) ⟨62534, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum118 (mem312 Elkies28.K28Z015.datum118 hm1) ⟨62535, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum119 (mem312 Elkies28.K28Z015.datum119 hm2) ⟨62536, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144057

namespace Row144058
local instance : Fact (Nat.Prime 783743) := ⟨Elkies28.K28Z015.datum120.prime⟩
noncomputable def split : SplitData 783743 where
  t0 := Elkies28.K28Z015.datum120.translatedRoot
  t1 := Elkies28.K28Z015.datum121.translatedRoot
  t2 := Elkies28.K28Z015.datum122.translatedRoot
  exponent := Elkies28.K28Z015.datum120.exponent
  root0 := Elkies28.K28Z015.datum120.root
  root1 := Elkies28.K28Z015.datum121.root
  root2 := Elkies28.K28Z015.datum122.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144058)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62537, by decide⟩ ⟨62538, by decide⟩ ⟨62539, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144058) = [(62537, 2), (62538, 2), (62539, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum120 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum121 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum122 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum120 (mem312 Elkies28.K28Z015.datum120 hm0) ⟨62537, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum121 (mem312 Elkies28.K28Z015.datum121 hm1) ⟨62538, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum122 (mem312 Elkies28.K28Z015.datum122 hm2) ⟨62539, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144058

namespace Row144059
local instance : Fact (Nat.Prime 783787) := ⟨Elkies28.K28Z015.datum125.prime⟩
noncomputable def split : SplitData 783787 where
  t0 := Elkies28.K28Z015.datum125.translatedRoot
  t1 := Elkies28.K28Z015.datum126.translatedRoot
  t2 := Elkies28.K28Z015.datum127.translatedRoot
  exponent := Elkies28.K28Z015.datum125.exponent
  root0 := Elkies28.K28Z015.datum125.root
  root1 := Elkies28.K28Z015.datum126.root
  root2 := Elkies28.K28Z015.datum127.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144059)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62542, by decide⟩ ⟨62543, by decide⟩ ⟨62544, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144059) = [(62542, 2), (62543, 2), (62544, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum125 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum126 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum127 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum125 (mem312 Elkies28.K28Z015.datum125 hm0) ⟨62542, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum126 (mem312 Elkies28.K28Z015.datum126 hm1) ⟨62543, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum127 (mem312 Elkies28.K28Z015.datum127 hm2) ⟨62544, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144059

namespace Row144060
local instance : Fact (Nat.Prime 783799) := ⟨Elkies28.K28Z015.datum130.prime⟩
noncomputable def split : SplitData 783799 where
  t0 := Elkies28.K28Z015.datum130.translatedRoot
  t1 := Elkies28.K28Z015.datum131.translatedRoot
  t2 := Elkies28.K28Z015.datum132.translatedRoot
  exponent := Elkies28.K28Z015.datum130.exponent
  root0 := Elkies28.K28Z015.datum130.root
  root1 := Elkies28.K28Z015.datum131.root
  root2 := Elkies28.K28Z015.datum132.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144060)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62547, by decide⟩ ⟨62548, by decide⟩ ⟨62549, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144060) = [(62547, 2), (62548, 2), (62549, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum130 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum131 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum132 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum130 (mem312 Elkies28.K28Z015.datum130 hm0) ⟨62547, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum131 (mem312 Elkies28.K28Z015.datum131 hm1) ⟨62548, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum132 (mem312 Elkies28.K28Z015.datum132 hm2) ⟨62549, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144060

namespace Row144061
local instance : Fact (Nat.Prime 784009) := ⟨Elkies28.K28Z015.datum138.prime⟩
noncomputable def split : SplitData 784009 where
  t0 := Elkies28.K28Z015.datum138.translatedRoot
  t1 := Elkies28.K28Z015.datum139.translatedRoot
  t2 := Elkies28.K28Z015.datum140.translatedRoot
  exponent := Elkies28.K28Z015.datum138.exponent
  root0 := Elkies28.K28Z015.datum138.root
  root1 := Elkies28.K28Z015.datum139.root
  root2 := Elkies28.K28Z015.datum140.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144061)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62555, by decide⟩ ⟨62556, by decide⟩ ⟨62557, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144061) = [(62555, 2), (62556, 2), (62557, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum138 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum139 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum140 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum138 (mem312 Elkies28.K28Z015.datum138 hm0) ⟨62555, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum139 (mem312 Elkies28.K28Z015.datum139 hm1) ⟨62556, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum140 (mem312 Elkies28.K28Z015.datum140 hm2) ⟨62557, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144061

namespace Row144062
local instance : Fact (Nat.Prime 784061) := ⟨Elkies28.K28Z015.datum141.prime⟩
noncomputable def split : SplitData 784061 where
  t0 := Elkies28.K28Z015.datum141.translatedRoot
  t1 := Elkies28.K28Z015.datum142.translatedRoot
  t2 := Elkies28.K28Z015.datum143.translatedRoot
  exponent := Elkies28.K28Z015.datum141.exponent
  root0 := Elkies28.K28Z015.datum141.root
  root1 := Elkies28.K28Z015.datum142.root
  root2 := Elkies28.K28Z015.datum143.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144062)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62558, by decide⟩ ⟨62559, by decide⟩ ⟨62560, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144062) = [(62558, 2), (62559, 2), (62560, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum141 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum142 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum143 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum141 (mem312 Elkies28.K28Z015.datum141 hm0) ⟨62558, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum142 (mem312 Elkies28.K28Z015.datum142 hm1) ⟨62559, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum143 (mem312 Elkies28.K28Z015.datum143 hm2) ⟨62560, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144062

namespace Row144063
local instance : Fact (Nat.Prime 784129) := ⟨Elkies28.K28Z015.datum148.prime⟩
noncomputable def split : SplitData 784129 where
  t0 := Elkies28.K28Z015.datum148.translatedRoot
  t1 := Elkies28.K28Z015.datum149.translatedRoot
  t2 := Elkies28.K28Z015.datum150.translatedRoot
  exponent := Elkies28.K28Z015.datum148.exponent
  root0 := Elkies28.K28Z015.datum148.root
  root1 := Elkies28.K28Z015.datum149.root
  root2 := Elkies28.K28Z015.datum150.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144063)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62565, by decide⟩ ⟨62566, by decide⟩ ⟨62567, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144063) = [(62565, 2), (62566, 2), (62567, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum148 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum149 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum150 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum148 (mem312 Elkies28.K28Z015.datum148 hm0) ⟨62565, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum149 (mem312 Elkies28.K28Z015.datum149 hm1) ⟨62566, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum150 (mem312 Elkies28.K28Z015.datum150 hm2) ⟨62567, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144063

namespace Row144064
local instance : Fact (Nat.Prime 784249) := ⟨Elkies28.K28Z015.datum154.prime⟩
noncomputable def split : SplitData 784249 where
  t0 := Elkies28.K28Z015.datum154.translatedRoot
  t1 := Elkies28.K28Z015.datum155.translatedRoot
  t2 := Elkies28.K28Z015.datum156.translatedRoot
  exponent := Elkies28.K28Z015.datum154.exponent
  root0 := Elkies28.K28Z015.datum154.root
  root1 := Elkies28.K28Z015.datum155.root
  root2 := Elkies28.K28Z015.datum156.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144064)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62571, by decide⟩ ⟨62572, by decide⟩ ⟨62573, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144064) = [(62571, 2), (62572, 2), (62573, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum154 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum155 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum156 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum154 (mem312 Elkies28.K28Z015.datum154 hm0) ⟨62571, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum155 (mem312 Elkies28.K28Z015.datum155 hm1) ⟨62572, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum156 (mem312 Elkies28.K28Z015.datum156 hm2) ⟨62573, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144064

namespace Row144065
local instance : Fact (Nat.Prime 784283) := ⟨Elkies28.K28Z015.datum157.prime⟩
noncomputable def split : SplitData 784283 where
  t0 := Elkies28.K28Z015.datum157.translatedRoot
  t1 := Elkies28.K28Z015.datum158.translatedRoot
  t2 := Elkies28.K28Z015.datum159.translatedRoot
  exponent := Elkies28.K28Z015.datum157.exponent
  root0 := Elkies28.K28Z015.datum157.root
  root1 := Elkies28.K28Z015.datum158.root
  root2 := Elkies28.K28Z015.datum159.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144065)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62574, by decide⟩ ⟨62575, by decide⟩ ⟨62576, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144065) = [(62574, 2), (62575, 2), (62576, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum157 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum158 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum159 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum157 (mem312 Elkies28.K28Z015.datum157 hm0) ⟨62574, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum158 (mem312 Elkies28.K28Z015.datum158 hm1) ⟨62575, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum159 (mem312 Elkies28.K28Z015.datum159 hm2) ⟨62576, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144065

namespace Row144066
local instance : Fact (Nat.Prime 784321) := ⟨Elkies28.K28Z015.datum162.prime⟩
noncomputable def split : SplitData 784321 where
  t0 := Elkies28.K28Z015.datum162.translatedRoot
  t1 := Elkies28.K28Z015.datum163.translatedRoot
  t2 := Elkies28.K28Z015.datum164.translatedRoot
  exponent := Elkies28.K28Z015.datum162.exponent
  root0 := Elkies28.K28Z015.datum162.root
  root1 := Elkies28.K28Z015.datum163.root
  root2 := Elkies28.K28Z015.datum164.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144066)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62579, by decide⟩ ⟨62580, by decide⟩ ⟨62581, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144066) = [(62579, 2), (62580, 2), (62581, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum162 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum163 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum164 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum162 (mem312 Elkies28.K28Z015.datum162 hm0) ⟨62579, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum163 (mem312 Elkies28.K28Z015.datum163 hm1) ⟨62580, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum164 (mem312 Elkies28.K28Z015.datum164 hm2) ⟨62581, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144066

namespace Row144067
local instance : Fact (Nat.Prime 784351) := ⟨Elkies28.K28Z015.datum165.prime⟩
noncomputable def split : SplitData 784351 where
  t0 := Elkies28.K28Z015.datum165.translatedRoot
  t1 := Elkies28.K28Z015.datum166.translatedRoot
  t2 := Elkies28.K28Z015.datum167.translatedRoot
  exponent := Elkies28.K28Z015.datum165.exponent
  root0 := Elkies28.K28Z015.datum165.root
  root1 := Elkies28.K28Z015.datum166.root
  root2 := Elkies28.K28Z015.datum167.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144067)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62582, by decide⟩ ⟨62583, by decide⟩ ⟨62584, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144067) = [(62582, 2), (62583, 2), (62584, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum165 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum166 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum167 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum165 (mem312 Elkies28.K28Z015.datum165 hm0) ⟨62582, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum166 (mem312 Elkies28.K28Z015.datum166 hm1) ⟨62583, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum167 (mem312 Elkies28.K28Z015.datum167 hm2) ⟨62584, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144067

namespace Row144068
local instance : Fact (Nat.Prime 784411) := ⟨Elkies28.K28Z015.datum170.prime⟩
noncomputable def split : SplitData 784411 where
  t0 := Elkies28.K28Z015.datum170.translatedRoot
  t1 := Elkies28.K28Z015.datum171.translatedRoot
  t2 := Elkies28.K28Z015.datum172.translatedRoot
  exponent := Elkies28.K28Z015.datum170.exponent
  root0 := Elkies28.K28Z015.datum170.root
  root1 := Elkies28.K28Z015.datum171.root
  root2 := Elkies28.K28Z015.datum172.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144068)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62587, by decide⟩ ⟨62588, by decide⟩ ⟨62589, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144068) = [(62587, 2), (62588, 2), (62589, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum170 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum171 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum172 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum170 (mem312 Elkies28.K28Z015.datum170 hm0) ⟨62587, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum171 (mem312 Elkies28.K28Z015.datum171 hm1) ⟨62588, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum172 (mem312 Elkies28.K28Z015.datum172 hm2) ⟨62589, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144068

namespace Row144069
local instance : Fact (Nat.Prime 784447) := ⟨Elkies28.K28Z015.datum173.prime⟩
noncomputable def split : SplitData 784447 where
  t0 := Elkies28.K28Z015.datum173.translatedRoot
  t1 := Elkies28.K28Z015.datum174.translatedRoot
  t2 := Elkies28.K28Z015.datum175.translatedRoot
  exponent := Elkies28.K28Z015.datum173.exponent
  root0 := Elkies28.K28Z015.datum173.root
  root1 := Elkies28.K28Z015.datum174.root
  root2 := Elkies28.K28Z015.datum175.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144069)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62590, by decide⟩ ⟨62591, by decide⟩ ⟨62592, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144069) = [(62590, 2), (62591, 2), (62592, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum173 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum174 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum175 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum173 (mem312 Elkies28.K28Z015.datum173 hm0) ⟨62590, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum174 (mem312 Elkies28.K28Z015.datum174 hm1) ⟨62591, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum175 (mem312 Elkies28.K28Z015.datum175 hm2) ⟨62592, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144069

namespace Row144070
local instance : Fact (Nat.Prime 784457) := ⟨Elkies28.K28Z015.datum177.prime⟩
noncomputable def split : SplitData 784457 where
  t0 := Elkies28.K28Z015.datum177.translatedRoot
  t1 := Elkies28.K28Z015.datum178.translatedRoot
  t2 := Elkies28.K28Z015.datum179.translatedRoot
  exponent := Elkies28.K28Z015.datum177.exponent
  root0 := Elkies28.K28Z015.datum177.root
  root1 := Elkies28.K28Z015.datum178.root
  root2 := Elkies28.K28Z015.datum179.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144070)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62594, by decide⟩ ⟨62595, by decide⟩ ⟨62596, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144070) = [(62594, 2), (62595, 2), (62596, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum177 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum178 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum179 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum177 (mem312 Elkies28.K28Z015.datum177 hm0) ⟨62594, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum178 (mem312 Elkies28.K28Z015.datum178 hm1) ⟨62595, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum179 (mem312 Elkies28.K28Z015.datum179 hm2) ⟨62596, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144070

namespace Row144071
local instance : Fact (Nat.Prime 784471) := ⟨Elkies28.K28Z015.datum181.prime⟩
noncomputable def split : SplitData 784471 where
  t0 := Elkies28.K28Z015.datum181.translatedRoot
  t1 := Elkies28.K28Z015.datum182.translatedRoot
  t2 := Elkies28.K28Z015.datum183.translatedRoot
  exponent := Elkies28.K28Z015.datum181.exponent
  root0 := Elkies28.K28Z015.datum181.root
  root1 := Elkies28.K28Z015.datum182.root
  root2 := Elkies28.K28Z015.datum183.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144071)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62598, by decide⟩ ⟨62599, by decide⟩ ⟨62600, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144071) = [(62598, 2), (62599, 2), (62600, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum181 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum182 ∈ Elkies28.K28C312.rawData := by simp [Elkies28.K28C312.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum183 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum181 (mem312 Elkies28.K28Z015.datum181 hm0) ⟨62598, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum182 (mem312 Elkies28.K28Z015.datum182 hm1) ⟨62599, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum183 (mem313 Elkies28.K28Z015.datum183 hm2) ⟨62600, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144071

namespace Row144072
local instance : Fact (Nat.Prime 784513) := ⟨Elkies28.K28Z015.datum185.prime⟩
noncomputable def split : SplitData 784513 where
  t0 := Elkies28.K28Z015.datum185.translatedRoot
  t1 := Elkies28.K28Z015.datum186.translatedRoot
  t2 := Elkies28.K28Z015.datum187.translatedRoot
  exponent := Elkies28.K28Z015.datum185.exponent
  root0 := Elkies28.K28Z015.datum185.root
  root1 := Elkies28.K28Z015.datum186.root
  root2 := Elkies28.K28Z015.datum187.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144072)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62602, by decide⟩ ⟨62603, by decide⟩ ⟨62604, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144072) = [(62602, 2), (62603, 2), (62604, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum185 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum186 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum187 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum185 (mem313 Elkies28.K28Z015.datum185 hm0) ⟨62602, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum186 (mem313 Elkies28.K28Z015.datum186 hm1) ⟨62603, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum187 (mem313 Elkies28.K28Z015.datum187 hm2) ⟨62604, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144072

namespace Row144073
local instance : Fact (Nat.Prime 784543) := ⟨Elkies28.K28Z015.datum189.prime⟩
noncomputable def split : SplitData 784543 where
  t0 := Elkies28.K28Z015.datum189.translatedRoot
  t1 := Elkies28.K28Z015.datum190.translatedRoot
  t2 := Elkies28.K28Z015.datum191.translatedRoot
  exponent := Elkies28.K28Z015.datum189.exponent
  root0 := Elkies28.K28Z015.datum189.root
  root1 := Elkies28.K28Z015.datum190.root
  root2 := Elkies28.K28Z015.datum191.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144073)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62606, by decide⟩ ⟨62607, by decide⟩ ⟨62608, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144073) = [(62606, 2), (62607, 2), (62608, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum189 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum190 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum191 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum189 (mem313 Elkies28.K28Z015.datum189 hm0) ⟨62606, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum190 (mem313 Elkies28.K28Z015.datum190 hm1) ⟨62607, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum191 (mem313 Elkies28.K28Z015.datum191 hm2) ⟨62608, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144073

namespace Row144074
local instance : Fact (Nat.Prime 784627) := ⟨Elkies28.K28Z015.datum195.prime⟩
noncomputable def split : SplitData 784627 where
  t0 := Elkies28.K28Z015.datum195.translatedRoot
  t1 := Elkies28.K28Z015.datum196.translatedRoot
  t2 := Elkies28.K28Z015.datum197.translatedRoot
  exponent := Elkies28.K28Z015.datum195.exponent
  root0 := Elkies28.K28Z015.datum195.root
  root1 := Elkies28.K28Z015.datum196.root
  root2 := Elkies28.K28Z015.datum197.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144074)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62612, by decide⟩ ⟨62613, by decide⟩ ⟨62614, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144074) = [(62612, 2), (62613, 2), (62614, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum195 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum196 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum197 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum195 (mem313 Elkies28.K28Z015.datum195 hm0) ⟨62612, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum196 (mem313 Elkies28.K28Z015.datum196 hm1) ⟨62613, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum197 (mem313 Elkies28.K28Z015.datum197 hm2) ⟨62614, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144074

namespace Row144075
local instance : Fact (Nat.Prime 784661) := ⟨Elkies28.K28Z015.datum199.prime⟩
noncomputable def split : SplitData 784661 where
  t0 := Elkies28.K28Z015.datum199.translatedRoot
  t1 := Elkies28.K28Z015.datum200.translatedRoot
  t2 := Elkies28.K28Z015.datum201.translatedRoot
  exponent := Elkies28.K28Z015.datum199.exponent
  root0 := Elkies28.K28Z015.datum199.root
  root1 := Elkies28.K28Z015.datum200.root
  root2 := Elkies28.K28Z015.datum201.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144075)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62616, by decide⟩ ⟨62617, by decide⟩ ⟨62618, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144075) = [(62616, 2), (62617, 2), (62618, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum199 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum200 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum201 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum199 (mem313 Elkies28.K28Z015.datum199 hm0) ⟨62616, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum200 (mem313 Elkies28.K28Z015.datum200 hm1) ⟨62617, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum201 (mem313 Elkies28.K28Z015.datum201 hm2) ⟨62618, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144075

namespace Row144076
local instance : Fact (Nat.Prime 784753) := ⟨Elkies28.K28Z015.datum203.prime⟩
noncomputable def split : SplitData 784753 where
  t0 := Elkies28.K28Z015.datum203.translatedRoot
  t1 := Elkies28.K28Z015.datum204.translatedRoot
  t2 := Elkies28.K28Z015.datum205.translatedRoot
  exponent := Elkies28.K28Z015.datum203.exponent
  root0 := Elkies28.K28Z015.datum203.root
  root1 := Elkies28.K28Z015.datum204.root
  root2 := Elkies28.K28Z015.datum205.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144076)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62620, by decide⟩ ⟨62621, by decide⟩ ⟨62622, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144076) = [(62620, 2), (62621, 2), (62622, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum203 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum204 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum205 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum203 (mem313 Elkies28.K28Z015.datum203 hm0) ⟨62620, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum204 (mem313 Elkies28.K28Z015.datum204 hm1) ⟨62621, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum205 (mem313 Elkies28.K28Z015.datum205 hm2) ⟨62622, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144076

namespace Row144077
local instance : Fact (Nat.Prime 784831) := ⟨Elkies28.K28Z015.datum207.prime⟩
noncomputable def split : SplitData 784831 where
  t0 := Elkies28.K28Z015.datum207.translatedRoot
  t1 := Elkies28.K28Z015.datum208.translatedRoot
  t2 := Elkies28.K28Z015.datum209.translatedRoot
  exponent := Elkies28.K28Z015.datum207.exponent
  root0 := Elkies28.K28Z015.datum207.root
  root1 := Elkies28.K28Z015.datum208.root
  root2 := Elkies28.K28Z015.datum209.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144077)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62624, by decide⟩ ⟨62625, by decide⟩ ⟨62626, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144077) = [(62624, 2), (62625, 2), (62626, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum207 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum208 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum209 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum207 (mem313 Elkies28.K28Z015.datum207 hm0) ⟨62624, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum208 (mem313 Elkies28.K28Z015.datum208 hm1) ⟨62625, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum209 (mem313 Elkies28.K28Z015.datum209 hm2) ⟨62626, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144077

namespace Row144078
local instance : Fact (Nat.Prime 784841) := ⟨Elkies28.K28Z015.datum211.prime⟩
noncomputable def split : SplitData 784841 where
  t0 := Elkies28.K28Z015.datum211.translatedRoot
  t1 := Elkies28.K28Z015.datum212.translatedRoot
  t2 := Elkies28.K28Z015.datum213.translatedRoot
  exponent := Elkies28.K28Z015.datum211.exponent
  root0 := Elkies28.K28Z015.datum211.root
  root1 := Elkies28.K28Z015.datum212.root
  root2 := Elkies28.K28Z015.datum213.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144078)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62628, by decide⟩ ⟨62629, by decide⟩ ⟨62630, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144078) = [(62628, 2), (62629, 2), (62630, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum211 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum212 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum213 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum211 (mem313 Elkies28.K28Z015.datum211 hm0) ⟨62628, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum212 (mem313 Elkies28.K28Z015.datum212 hm1) ⟨62629, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum213 (mem313 Elkies28.K28Z015.datum213 hm2) ⟨62630, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144078

namespace Row144079
local instance : Fact (Nat.Prime 784897) := ⟨Elkies28.K28Z015.datum215.prime⟩
noncomputable def split : SplitData 784897 where
  t0 := Elkies28.K28Z015.datum215.translatedRoot
  t1 := Elkies28.K28Z015.datum216.translatedRoot
  t2 := Elkies28.K28Z015.datum217.translatedRoot
  exponent := Elkies28.K28Z015.datum215.exponent
  root0 := Elkies28.K28Z015.datum215.root
  root1 := Elkies28.K28Z015.datum216.root
  root2 := Elkies28.K28Z015.datum217.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144079)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62632, by decide⟩ ⟨62633, by decide⟩ ⟨62634, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144079) = [(62632, 2), (62633, 2), (62634, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum215 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum216 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum217 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum215 (mem313 Elkies28.K28Z015.datum215 hm0) ⟨62632, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum216 (mem313 Elkies28.K28Z015.datum216 hm1) ⟨62633, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum217 (mem313 Elkies28.K28Z015.datum217 hm2) ⟨62634, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144079

namespace Row144080
local instance : Fact (Nat.Prime 785033) := ⟨Elkies28.K28Z015.datum221.prime⟩
noncomputable def split : SplitData 785033 where
  t0 := Elkies28.K28Z015.datum221.translatedRoot
  t1 := Elkies28.K28Z015.datum222.translatedRoot
  t2 := Elkies28.K28Z015.datum223.translatedRoot
  exponent := Elkies28.K28Z015.datum221.exponent
  root0 := Elkies28.K28Z015.datum221.root
  root1 := Elkies28.K28Z015.datum222.root
  root2 := Elkies28.K28Z015.datum223.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144080)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62638, by decide⟩ ⟨62639, by decide⟩ ⟨62640, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144080) = [(62638, 2), (62639, 2), (62640, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum221 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum222 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum223 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum221 (mem313 Elkies28.K28Z015.datum221 hm0) ⟨62638, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum222 (mem313 Elkies28.K28Z015.datum222 hm1) ⟨62639, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum223 (mem313 Elkies28.K28Z015.datum223 hm2) ⟨62640, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144080

namespace Row144081
local instance : Fact (Nat.Prime 785119) := ⟨Elkies28.K28Z015.datum227.prime⟩
noncomputable def split : SplitData 785119 where
  t0 := Elkies28.K28Z015.datum227.translatedRoot
  t1 := Elkies28.K28Z015.datum228.translatedRoot
  t2 := Elkies28.K28Z015.datum229.translatedRoot
  exponent := Elkies28.K28Z015.datum227.exponent
  root0 := Elkies28.K28Z015.datum227.root
  root1 := Elkies28.K28Z015.datum228.root
  root2 := Elkies28.K28Z015.datum229.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144081)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62644, by decide⟩ ⟨62645, by decide⟩ ⟨62646, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144081) = [(62644, 2), (62645, 2), (62646, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum227 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum228 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum229 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum227 (mem313 Elkies28.K28Z015.datum227 hm0) ⟨62644, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum228 (mem313 Elkies28.K28Z015.datum228 hm1) ⟨62645, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum229 (mem313 Elkies28.K28Z015.datum229 hm2) ⟨62646, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144081

namespace Row144082
local instance : Fact (Nat.Prime 785123) := ⟨Elkies28.K28Z015.datum230.prime⟩
noncomputable def split : SplitData 785123 where
  t0 := Elkies28.K28Z015.datum230.translatedRoot
  t1 := Elkies28.K28Z015.datum231.translatedRoot
  t2 := Elkies28.K28Z015.datum232.translatedRoot
  exponent := Elkies28.K28Z015.datum230.exponent
  root0 := Elkies28.K28Z015.datum230.root
  root1 := Elkies28.K28Z015.datum231.root
  root2 := Elkies28.K28Z015.datum232.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144082)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62647, by decide⟩ ⟨62648, by decide⟩ ⟨62649, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144082) = [(62647, 2), (62648, 2), (62649, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum230 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum231 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum232 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum230 (mem313 Elkies28.K28Z015.datum230 hm0) ⟨62647, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum231 (mem313 Elkies28.K28Z015.datum231 hm1) ⟨62648, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum232 (mem313 Elkies28.K28Z015.datum232 hm2) ⟨62649, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144082

namespace Row144083
local instance : Fact (Nat.Prime 785207) := ⟨Elkies28.K28Z015.datum239.prime⟩
noncomputable def split : SplitData 785207 where
  t0 := Elkies28.K28Z015.datum239.translatedRoot
  t1 := Elkies28.K28Z015.datum240.translatedRoot
  t2 := Elkies28.K28Z015.datum241.translatedRoot
  exponent := Elkies28.K28Z015.datum239.exponent
  root0 := Elkies28.K28Z015.datum239.root
  root1 := Elkies28.K28Z015.datum240.root
  root2 := Elkies28.K28Z015.datum241.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144083)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62656, by decide⟩ ⟨62657, by decide⟩ ⟨62658, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144083) = [(62656, 2), (62657, 2), (62658, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum239 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum240 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum241 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum239 (mem313 Elkies28.K28Z015.datum239 hm0) ⟨62656, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum240 (mem313 Elkies28.K28Z015.datum240 hm1) ⟨62657, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum241 (mem313 Elkies28.K28Z015.datum241 hm2) ⟨62658, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144083

namespace Row144084
local instance : Fact (Nat.Prime 785221) := ⟨Elkies28.K28Z015.datum243.prime⟩
noncomputable def split : SplitData 785221 where
  t0 := Elkies28.K28Z015.datum243.translatedRoot
  t1 := Elkies28.K28Z015.datum244.translatedRoot
  t2 := Elkies28.K28Z015.datum245.translatedRoot
  exponent := Elkies28.K28Z015.datum243.exponent
  root0 := Elkies28.K28Z015.datum243.root
  root1 := Elkies28.K28Z015.datum244.root
  root2 := Elkies28.K28Z015.datum245.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144084)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62660, by decide⟩ ⟨62661, by decide⟩ ⟨62662, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144084) = [(62660, 2), (62661, 2), (62662, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum243 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum244 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum245 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum243 (mem313 Elkies28.K28Z015.datum243 hm0) ⟨62660, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum244 (mem313 Elkies28.K28Z015.datum244 hm1) ⟨62661, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum245 (mem313 Elkies28.K28Z015.datum245 hm2) ⟨62662, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144084

namespace Row144085
local instance : Fact (Nat.Prime 785287) := ⟨Elkies28.K28Z015.datum246.prime⟩
noncomputable def split : SplitData 785287 where
  t0 := Elkies28.K28Z015.datum246.translatedRoot
  t1 := Elkies28.K28Z015.datum247.translatedRoot
  t2 := Elkies28.K28Z015.datum248.translatedRoot
  exponent := Elkies28.K28Z015.datum246.exponent
  root0 := Elkies28.K28Z015.datum246.root
  root1 := Elkies28.K28Z015.datum247.root
  root2 := Elkies28.K28Z015.datum248.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144085)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62663, by decide⟩ ⟨62664, by decide⟩ ⟨62665, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144085) = [(62663, 2), (62664, 2), (62665, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum246 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum247 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum248 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum246 (mem313 Elkies28.K28Z015.datum246 hm0) ⟨62663, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum247 (mem313 Elkies28.K28Z015.datum247 hm1) ⟨62664, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum248 (mem313 Elkies28.K28Z015.datum248 hm2) ⟨62665, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144085

namespace Row144086
local instance : Fact (Nat.Prime 785293) := ⟨Elkies28.K28Z015.datum249.prime⟩
noncomputable def split : SplitData 785293 where
  t0 := Elkies28.K28Z015.datum249.translatedRoot
  t1 := Elkies28.K28Z015.datum250.translatedRoot
  t2 := Elkies28.K28Z015.datum251.translatedRoot
  exponent := Elkies28.K28Z015.datum249.exponent
  root0 := Elkies28.K28Z015.datum249.root
  root1 := Elkies28.K28Z015.datum250.root
  root2 := Elkies28.K28Z015.datum251.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144086)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62666, by decide⟩ ⟨62667, by decide⟩ ⟨62668, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144086) = [(62666, 2), (62667, 2), (62668, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum249 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum250 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum251 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum249 (mem313 Elkies28.K28Z015.datum249 hm0) ⟨62666, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum250 (mem313 Elkies28.K28Z015.datum250 hm1) ⟨62667, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum251 (mem313 Elkies28.K28Z015.datum251 hm2) ⟨62668, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144086

namespace Row144087
local instance : Fact (Nat.Prime 785333) := ⟨Elkies28.K28Z015.datum253.prime⟩
noncomputable def split : SplitData 785333 where
  t0 := Elkies28.K28Z015.datum253.translatedRoot
  t1 := Elkies28.K28Z015.datum254.translatedRoot
  t2 := Elkies28.K28Z015.datum255.translatedRoot
  exponent := Elkies28.K28Z015.datum253.exponent
  root0 := Elkies28.K28Z015.datum253.root
  root1 := Elkies28.K28Z015.datum254.root
  root2 := Elkies28.K28Z015.datum255.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144087)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62670, by decide⟩ ⟨62671, by decide⟩ ⟨62672, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144087) = [(62670, 2), (62671, 2), (62672, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum253 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum254 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum255 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum253 (mem313 Elkies28.K28Z015.datum253 hm0) ⟨62670, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum254 (mem313 Elkies28.K28Z015.datum254 hm1) ⟨62671, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum255 (mem313 Elkies28.K28Z015.datum255 hm2) ⟨62672, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144087

namespace Row144088
local instance : Fact (Nat.Prime 785357) := ⟨Elkies28.K28Z015.datum259.prime⟩
noncomputable def split : SplitData 785357 where
  t0 := Elkies28.K28Z015.datum259.translatedRoot
  t1 := Elkies28.K28Z015.datum260.translatedRoot
  t2 := Elkies28.K28Z015.datum261.translatedRoot
  exponent := Elkies28.K28Z015.datum259.exponent
  root0 := Elkies28.K28Z015.datum259.root
  root1 := Elkies28.K28Z015.datum260.root
  root2 := Elkies28.K28Z015.datum261.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144088)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62676, by decide⟩ ⟨62677, by decide⟩ ⟨62678, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144088) = [(62676, 2), (62677, 2), (62678, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum259 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum260 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum261 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum259 (mem313 Elkies28.K28Z015.datum259 hm0) ⟨62676, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum260 (mem313 Elkies28.K28Z015.datum260 hm1) ⟨62677, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum261 (mem313 Elkies28.K28Z015.datum261 hm2) ⟨62678, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144088

namespace Row144089
local instance : Fact (Nat.Prime 785431) := ⟨Elkies28.K28Z015.datum264.prime⟩
noncomputable def split : SplitData 785431 where
  t0 := Elkies28.K28Z015.datum264.translatedRoot
  t1 := Elkies28.K28Z015.datum265.translatedRoot
  t2 := Elkies28.K28Z015.datum266.translatedRoot
  exponent := Elkies28.K28Z015.datum264.exponent
  root0 := Elkies28.K28Z015.datum264.root
  root1 := Elkies28.K28Z015.datum265.root
  root2 := Elkies28.K28Z015.datum266.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144089)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62681, by decide⟩ ⟨62682, by decide⟩ ⟨62683, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144089) = [(62681, 2), (62682, 2), (62683, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum264 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum265 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum266 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum264 (mem313 Elkies28.K28Z015.datum264 hm0) ⟨62681, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum265 (mem313 Elkies28.K28Z015.datum265 hm1) ⟨62682, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum266 (mem313 Elkies28.K28Z015.datum266 hm2) ⟨62683, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144089

namespace Row144090
local instance : Fact (Nat.Prime 785461) := ⟨Elkies28.K28Z015.datum268.prime⟩
noncomputable def split : SplitData 785461 where
  t0 := Elkies28.K28Z015.datum268.translatedRoot
  t1 := Elkies28.K28Z015.datum269.translatedRoot
  t2 := Elkies28.K28Z015.datum270.translatedRoot
  exponent := Elkies28.K28Z015.datum268.exponent
  root0 := Elkies28.K28Z015.datum268.root
  root1 := Elkies28.K28Z015.datum269.root
  root2 := Elkies28.K28Z015.datum270.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144090)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62685, by decide⟩ ⟨62686, by decide⟩ ⟨62687, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144090) = [(62685, 2), (62686, 2), (62687, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum268 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum269 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum270 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum268 (mem313 Elkies28.K28Z015.datum268 hm0) ⟨62685, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum269 (mem313 Elkies28.K28Z015.datum269 hm1) ⟨62686, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum270 (mem313 Elkies28.K28Z015.datum270 hm2) ⟨62687, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144090

namespace Row144091
local instance : Fact (Nat.Prime 785623) := ⟨Elkies28.K28Z015.datum278.prime⟩
noncomputable def split : SplitData 785623 where
  t0 := Elkies28.K28Z015.datum278.translatedRoot
  t1 := Elkies28.K28Z015.datum279.translatedRoot
  t2 := Elkies28.K28Z015.datum280.translatedRoot
  exponent := Elkies28.K28Z015.datum278.exponent
  root0 := Elkies28.K28Z015.datum278.root
  root1 := Elkies28.K28Z015.datum279.root
  root2 := Elkies28.K28Z015.datum280.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144091)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62695, by decide⟩ ⟨62696, by decide⟩ ⟨62697, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144091) = [(62695, 2), (62696, 2), (62697, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum278 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum279 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum280 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum278 (mem313 Elkies28.K28Z015.datum278 hm0) ⟨62695, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum279 (mem313 Elkies28.K28Z015.datum279 hm1) ⟨62696, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum280 (mem313 Elkies28.K28Z015.datum280 hm2) ⟨62697, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144091

namespace Row144092
local instance : Fact (Nat.Prime 785671) := ⟨Elkies28.K28Z015.datum282.prime⟩
noncomputable def split : SplitData 785671 where
  t0 := Elkies28.K28Z015.datum282.translatedRoot
  t1 := Elkies28.K28Z015.datum283.translatedRoot
  t2 := Elkies28.K28Z015.datum284.translatedRoot
  exponent := Elkies28.K28Z015.datum282.exponent
  root0 := Elkies28.K28Z015.datum282.root
  root1 := Elkies28.K28Z015.datum283.root
  root2 := Elkies28.K28Z015.datum284.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144092)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62699, by decide⟩ ⟨62700, by decide⟩ ⟨62701, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144092) = [(62699, 2), (62700, 2), (62701, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum282 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum283 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum284 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum282 (mem313 Elkies28.K28Z015.datum282 hm0) ⟨62699, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum283 (mem313 Elkies28.K28Z015.datum283 hm1) ⟨62700, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum284 (mem313 Elkies28.K28Z015.datum284 hm2) ⟨62701, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144092

namespace Row144093
local instance : Fact (Nat.Prime 785717) := ⟨Elkies28.K28Z015.datum285.prime⟩
noncomputable def split : SplitData 785717 where
  t0 := Elkies28.K28Z015.datum285.translatedRoot
  t1 := Elkies28.K28Z015.datum286.translatedRoot
  t2 := Elkies28.K28Z015.datum287.translatedRoot
  exponent := Elkies28.K28Z015.datum285.exponent
  root0 := Elkies28.K28Z015.datum285.root
  root1 := Elkies28.K28Z015.datum286.root
  root2 := Elkies28.K28Z015.datum287.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144093)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62702, by decide⟩ ⟨62703, by decide⟩ ⟨62704, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144093) = [(62702, 2), (62703, 2), (62704, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum285 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum286 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum287 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum285 (mem313 Elkies28.K28Z015.datum285 hm0) ⟨62702, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum286 (mem313 Elkies28.K28Z015.datum286 hm1) ⟨62703, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum287 (mem313 Elkies28.K28Z015.datum287 hm2) ⟨62704, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144093

namespace Row144094
local instance : Fact (Nat.Prime 785737) := ⟨Elkies28.K28Z015.datum289.prime⟩
noncomputable def split : SplitData 785737 where
  t0 := Elkies28.K28Z015.datum289.translatedRoot
  t1 := Elkies28.K28Z015.datum290.translatedRoot
  t2 := Elkies28.K28Z015.datum291.translatedRoot
  exponent := Elkies28.K28Z015.datum289.exponent
  root0 := Elkies28.K28Z015.datum289.root
  root1 := Elkies28.K28Z015.datum290.root
  root2 := Elkies28.K28Z015.datum291.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144094)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62706, by decide⟩ ⟨62707, by decide⟩ ⟨62708, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144094) = [(62706, 2), (62707, 2), (62708, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum289 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum290 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum291 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum289 (mem313 Elkies28.K28Z015.datum289 hm0) ⟨62706, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum290 (mem313 Elkies28.K28Z015.datum290 hm1) ⟨62707, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum291 (mem313 Elkies28.K28Z015.datum291 hm2) ⟨62708, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144094

namespace Row144095
local instance : Fact (Nat.Prime 785773) := ⟨Elkies28.K28Z015.datum292.prime⟩
noncomputable def split : SplitData 785773 where
  t0 := Elkies28.K28Z015.datum292.translatedRoot
  t1 := Elkies28.K28Z015.datum293.translatedRoot
  t2 := Elkies28.K28Z015.datum294.translatedRoot
  exponent := Elkies28.K28Z015.datum292.exponent
  root0 := Elkies28.K28Z015.datum292.root
  root1 := Elkies28.K28Z015.datum293.root
  root2 := Elkies28.K28Z015.datum294.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144095)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62709, by decide⟩ ⟨62710, by decide⟩ ⟨62711, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144095) = [(62709, 2), (62710, 2), (62711, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum292 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum293 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum294 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum292 (mem313 Elkies28.K28Z015.datum292 hm0) ⟨62709, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum293 (mem313 Elkies28.K28Z015.datum293 hm1) ⟨62710, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum294 (mem313 Elkies28.K28Z015.datum294 hm2) ⟨62711, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144095

namespace Row144096
local instance : Fact (Nat.Prime 785777) := ⟨Elkies28.K28Z015.datum295.prime⟩
noncomputable def split : SplitData 785777 where
  t0 := Elkies28.K28Z015.datum295.translatedRoot
  t1 := Elkies28.K28Z015.datum296.translatedRoot
  t2 := Elkies28.K28Z015.datum297.translatedRoot
  exponent := Elkies28.K28Z015.datum295.exponent
  root0 := Elkies28.K28Z015.datum295.root
  root1 := Elkies28.K28Z015.datum296.root
  root2 := Elkies28.K28Z015.datum297.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144096)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62712, by decide⟩ ⟨62713, by decide⟩ ⟨62714, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144096) = [(62712, 2), (62713, 2), (62714, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum295 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum296 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum297 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum295 (mem313 Elkies28.K28Z015.datum295 hm0) ⟨62712, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum296 (mem313 Elkies28.K28Z015.datum296 hm1) ⟨62713, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum297 (mem313 Elkies28.K28Z015.datum297 hm2) ⟨62714, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144096

namespace Row144097
local instance : Fact (Nat.Prime 785779) := ⟨Elkies28.K28Z015.datum298.prime⟩
noncomputable def split : SplitData 785779 where
  t0 := Elkies28.K28Z015.datum298.translatedRoot
  t1 := Elkies28.K28Z015.datum299.translatedRoot
  t2 := Elkies28.K28Z015.datum300.translatedRoot
  exponent := Elkies28.K28Z015.datum298.exponent
  root0 := Elkies28.K28Z015.datum298.root
  root1 := Elkies28.K28Z015.datum299.root
  root2 := Elkies28.K28Z015.datum300.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144097)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62715, by decide⟩ ⟨62716, by decide⟩ ⟨62717, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144097) = [(62715, 2), (62716, 2), (62717, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum298 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum299 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum300 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum298 (mem313 Elkies28.K28Z015.datum298 hm0) ⟨62715, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum299 (mem313 Elkies28.K28Z015.datum299 hm1) ⟨62716, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum300 (mem313 Elkies28.K28Z015.datum300 hm2) ⟨62717, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144097

namespace Row144098
local instance : Fact (Nat.Prime 785803) := ⟨Elkies28.K28Z015.datum302.prime⟩
noncomputable def split : SplitData 785803 where
  t0 := Elkies28.K28Z015.datum302.translatedRoot
  t1 := Elkies28.K28Z015.datum303.translatedRoot
  t2 := Elkies28.K28Z015.datum304.translatedRoot
  exponent := Elkies28.K28Z015.datum302.exponent
  root0 := Elkies28.K28Z015.datum302.root
  root1 := Elkies28.K28Z015.datum303.root
  root2 := Elkies28.K28Z015.datum304.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144098)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62719, by decide⟩ ⟨62720, by decide⟩ ⟨62721, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144098) = [(62719, 2), (62720, 2), (62721, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum302 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum303 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum304 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum302 (mem313 Elkies28.K28Z015.datum302 hm0) ⟨62719, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum303 (mem313 Elkies28.K28Z015.datum303 hm1) ⟨62720, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum304 (mem313 Elkies28.K28Z015.datum304 hm2) ⟨62721, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144098

namespace Row144099
local instance : Fact (Nat.Prime 785857) := ⟨Elkies28.K28Z015.datum306.prime⟩
noncomputable def split : SplitData 785857 where
  t0 := Elkies28.K28Z015.datum306.translatedRoot
  t1 := Elkies28.K28Z015.datum307.translatedRoot
  t2 := Elkies28.K28Z015.datum308.translatedRoot
  exponent := Elkies28.K28Z015.datum306.exponent
  root0 := Elkies28.K28Z015.datum306.root
  root1 := Elkies28.K28Z015.datum307.root
  root2 := Elkies28.K28Z015.datum308.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144099)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62723, by decide⟩ ⟨62724, by decide⟩ ⟨62725, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144099) = [(62723, 2), (62724, 2), (62725, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum306 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum307 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum308 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum306 (mem313 Elkies28.K28Z015.datum306 hm0) ⟨62723, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum307 (mem313 Elkies28.K28Z015.datum307 hm1) ⟨62724, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum308 (mem313 Elkies28.K28Z015.datum308 hm2) ⟨62725, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144099

namespace Row144100
local instance : Fact (Nat.Prime 785921) := ⟨Elkies28.K28Z015.datum311.prime⟩
noncomputable def split : SplitData 785921 where
  t0 := Elkies28.K28Z015.datum311.translatedRoot
  t1 := Elkies28.K28Z015.datum312.translatedRoot
  t2 := Elkies28.K28Z015.datum313.translatedRoot
  exponent := Elkies28.K28Z015.datum311.exponent
  root0 := Elkies28.K28Z015.datum311.root
  root1 := Elkies28.K28Z015.datum312.root
  root2 := Elkies28.K28Z015.datum313.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144100)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62728, by decide⟩ ⟨62729, by decide⟩ ⟨62730, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144100) = [(62728, 2), (62729, 2), (62730, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum311 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum312 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum313 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum311 (mem313 Elkies28.K28Z015.datum311 hm0) ⟨62728, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum312 (mem313 Elkies28.K28Z015.datum312 hm1) ⟨62729, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum313 (mem313 Elkies28.K28Z015.datum313 hm2) ⟨62730, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144100

namespace Row144101
local instance : Fact (Nat.Prime 785947) := ⟨Elkies28.K28Z015.datum314.prime⟩
noncomputable def split : SplitData 785947 where
  t0 := Elkies28.K28Z015.datum314.translatedRoot
  t1 := Elkies28.K28Z015.datum315.translatedRoot
  t2 := Elkies28.K28Z015.datum316.translatedRoot
  exponent := Elkies28.K28Z015.datum314.exponent
  root0 := Elkies28.K28Z015.datum314.root
  root1 := Elkies28.K28Z015.datum315.root
  root2 := Elkies28.K28Z015.datum316.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144101)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62731, by decide⟩ ⟨62732, by decide⟩ ⟨62733, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144101) = [(62731, 2), (62732, 2), (62733, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum314 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum315 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum316 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum314 (mem313 Elkies28.K28Z015.datum314 hm0) ⟨62731, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum315 (mem313 Elkies28.K28Z015.datum315 hm1) ⟨62732, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum316 (mem313 Elkies28.K28Z015.datum316 hm2) ⟨62733, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144101

namespace Row144102
local instance : Fact (Nat.Prime 786017) := ⟨Elkies28.K28Z015.datum319.prime⟩
noncomputable def split : SplitData 786017 where
  t0 := Elkies28.K28Z015.datum319.translatedRoot
  t1 := Elkies28.K28Z015.datum320.translatedRoot
  t2 := Elkies28.K28Z015.datum321.translatedRoot
  exponent := Elkies28.K28Z015.datum319.exponent
  root0 := Elkies28.K28Z015.datum319.root
  root1 := Elkies28.K28Z015.datum320.root
  root2 := Elkies28.K28Z015.datum321.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144102)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62736, by decide⟩ ⟨62737, by decide⟩ ⟨62738, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144102) = [(62736, 2), (62737, 2), (62738, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum319 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum320 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum321 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum319 (mem313 Elkies28.K28Z015.datum319 hm0) ⟨62736, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum320 (mem313 Elkies28.K28Z015.datum320 hm1) ⟨62737, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum321 (mem313 Elkies28.K28Z015.datum321 hm2) ⟨62738, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144102

namespace Row144103
local instance : Fact (Nat.Prime 786077) := ⟨Elkies28.K28Z015.datum325.prime⟩
noncomputable def split : SplitData 786077 where
  t0 := Elkies28.K28Z015.datum325.translatedRoot
  t1 := Elkies28.K28Z015.datum326.translatedRoot
  t2 := Elkies28.K28Z015.datum327.translatedRoot
  exponent := Elkies28.K28Z015.datum325.exponent
  root0 := Elkies28.K28Z015.datum325.root
  root1 := Elkies28.K28Z015.datum326.root
  root2 := Elkies28.K28Z015.datum327.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144103)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62742, by decide⟩ ⟨62743, by decide⟩ ⟨62744, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144103) = [(62742, 2), (62743, 2), (62744, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum325 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum326 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum327 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum325 (mem313 Elkies28.K28Z015.datum325 hm0) ⟨62742, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum326 (mem313 Elkies28.K28Z015.datum326 hm1) ⟨62743, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum327 (mem313 Elkies28.K28Z015.datum327 hm2) ⟨62744, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144103

namespace Row144104
local instance : Fact (Nat.Prime 786109) := ⟨Elkies28.K28Z015.datum328.prime⟩
noncomputable def split : SplitData 786109 where
  t0 := Elkies28.K28Z015.datum328.translatedRoot
  t1 := Elkies28.K28Z015.datum329.translatedRoot
  t2 := Elkies28.K28Z015.datum330.translatedRoot
  exponent := Elkies28.K28Z015.datum328.exponent
  root0 := Elkies28.K28Z015.datum328.root
  root1 := Elkies28.K28Z015.datum329.root
  root2 := Elkies28.K28Z015.datum330.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144104)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62745, by decide⟩ ⟨62746, by decide⟩ ⟨62747, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144104) = [(62745, 2), (62746, 2), (62747, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum328 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum329 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum330 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum328 (mem313 Elkies28.K28Z015.datum328 hm0) ⟨62745, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum329 (mem313 Elkies28.K28Z015.datum329 hm1) ⟨62746, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum330 (mem313 Elkies28.K28Z015.datum330 hm2) ⟨62747, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144104

namespace Row144105
local instance : Fact (Nat.Prime 786151) := ⟨Elkies28.K28Z015.datum331.prime⟩
noncomputable def split : SplitData 786151 where
  t0 := Elkies28.K28Z015.datum331.translatedRoot
  t1 := Elkies28.K28Z015.datum332.translatedRoot
  t2 := Elkies28.K28Z015.datum333.translatedRoot
  exponent := Elkies28.K28Z015.datum331.exponent
  root0 := Elkies28.K28Z015.datum331.root
  root1 := Elkies28.K28Z015.datum332.root
  root2 := Elkies28.K28Z015.datum333.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144105)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62748, by decide⟩ ⟨62749, by decide⟩ ⟨62750, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144105) = [(62748, 2), (62749, 2), (62750, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum331 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum332 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum333 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum331 (mem313 Elkies28.K28Z015.datum331 hm0) ⟨62748, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum332 (mem313 Elkies28.K28Z015.datum332 hm1) ⟨62749, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum333 (mem313 Elkies28.K28Z015.datum333 hm2) ⟨62750, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144105

namespace Row144106
local instance : Fact (Nat.Prime 786197) := ⟨Elkies28.K28Z015.datum336.prime⟩
noncomputable def split : SplitData 786197 where
  t0 := Elkies28.K28Z015.datum336.translatedRoot
  t1 := Elkies28.K28Z015.datum337.translatedRoot
  t2 := Elkies28.K28Z015.datum338.translatedRoot
  exponent := Elkies28.K28Z015.datum336.exponent
  root0 := Elkies28.K28Z015.datum336.root
  root1 := Elkies28.K28Z015.datum337.root
  root2 := Elkies28.K28Z015.datum338.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144106)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62753, by decide⟩ ⟨62754, by decide⟩ ⟨62755, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144106) = [(62753, 2), (62754, 2), (62755, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum336 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum337 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum338 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum336 (mem313 Elkies28.K28Z015.datum336 hm0) ⟨62753, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum337 (mem313 Elkies28.K28Z015.datum337 hm1) ⟨62754, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum338 (mem313 Elkies28.K28Z015.datum338 hm2) ⟨62755, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144106

namespace Row144107
local instance : Fact (Nat.Prime 786419) := ⟨Elkies28.K28Z015.datum347.prime⟩
noncomputable def split : SplitData 786419 where
  t0 := Elkies28.K28Z015.datum347.translatedRoot
  t1 := Elkies28.K28Z015.datum348.translatedRoot
  t2 := Elkies28.K28Z015.datum349.translatedRoot
  exponent := Elkies28.K28Z015.datum347.exponent
  root0 := Elkies28.K28Z015.datum347.root
  root1 := Elkies28.K28Z015.datum348.root
  root2 := Elkies28.K28Z015.datum349.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144107)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62764, by decide⟩ ⟨62765, by decide⟩ ⟨62766, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144107) = [(62764, 2), (62765, 2), (62766, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum347 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum348 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum349 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum347 (mem313 Elkies28.K28Z015.datum347 hm0) ⟨62764, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum348 (mem313 Elkies28.K28Z015.datum348 hm1) ⟨62765, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum349 (mem313 Elkies28.K28Z015.datum349 hm2) ⟨62766, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144107

namespace Row144108
local instance : Fact (Nat.Prime 786433) := ⟨Elkies28.K28Z015.datum351.prime⟩
noncomputable def split : SplitData 786433 where
  t0 := Elkies28.K28Z015.datum351.translatedRoot
  t1 := Elkies28.K28Z015.datum352.translatedRoot
  t2 := Elkies28.K28Z015.datum353.translatedRoot
  exponent := Elkies28.K28Z015.datum351.exponent
  root0 := Elkies28.K28Z015.datum351.root
  root1 := Elkies28.K28Z015.datum352.root
  root2 := Elkies28.K28Z015.datum353.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144108)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62768, by decide⟩ ⟨62769, by decide⟩ ⟨62770, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144108) = [(62768, 2), (62769, 2), (62770, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum351 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum352 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum353 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum351 (mem313 Elkies28.K28Z015.datum351 hm0) ⟨62768, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum352 (mem313 Elkies28.K28Z015.datum352 hm1) ⟨62769, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum353 (mem313 Elkies28.K28Z015.datum353 hm2) ⟨62770, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144108

namespace Row144109
local instance : Fact (Nat.Prime 786469) := ⟨Elkies28.K28Z015.datum354.prime⟩
noncomputable def split : SplitData 786469 where
  t0 := Elkies28.K28Z015.datum354.translatedRoot
  t1 := Elkies28.K28Z015.datum355.translatedRoot
  t2 := Elkies28.K28Z015.datum356.translatedRoot
  exponent := Elkies28.K28Z015.datum354.exponent
  root0 := Elkies28.K28Z015.datum354.root
  root1 := Elkies28.K28Z015.datum355.root
  root2 := Elkies28.K28Z015.datum356.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144109)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62771, by decide⟩ ⟨62772, by decide⟩ ⟨62773, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144109) = [(62771, 2), (62772, 2), (62773, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum354 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum355 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum356 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum354 (mem313 Elkies28.K28Z015.datum354 hm0) ⟨62771, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum355 (mem313 Elkies28.K28Z015.datum355 hm1) ⟨62772, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum356 (mem313 Elkies28.K28Z015.datum356 hm2) ⟨62773, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144109

namespace Row144110
local instance : Fact (Nat.Prime 786691) := ⟨Elkies28.K28Z015.datum365.prime⟩
noncomputable def split : SplitData 786691 where
  t0 := Elkies28.K28Z015.datum365.translatedRoot
  t1 := Elkies28.K28Z015.datum366.translatedRoot
  t2 := Elkies28.K28Z015.datum367.translatedRoot
  exponent := Elkies28.K28Z015.datum365.exponent
  root0 := Elkies28.K28Z015.datum365.root
  root1 := Elkies28.K28Z015.datum366.root
  root2 := Elkies28.K28Z015.datum367.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144110)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62782, by decide⟩ ⟨62783, by decide⟩ ⟨62784, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144110) = [(62782, 2), (62783, 2), (62784, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum365 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum366 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum367 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum365 (mem313 Elkies28.K28Z015.datum365 hm0) ⟨62782, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum366 (mem313 Elkies28.K28Z015.datum366 hm1) ⟨62783, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum367 (mem313 Elkies28.K28Z015.datum367 hm2) ⟨62784, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144110

namespace Row144111
local instance : Fact (Nat.Prime 786707) := ⟨Elkies28.K28Z015.datum370.prime⟩
noncomputable def split : SplitData 786707 where
  t0 := Elkies28.K28Z015.datum370.translatedRoot
  t1 := Elkies28.K28Z015.datum371.translatedRoot
  t2 := Elkies28.K28Z015.datum372.translatedRoot
  exponent := Elkies28.K28Z015.datum370.exponent
  root0 := Elkies28.K28Z015.datum370.root
  root1 := Elkies28.K28Z015.datum371.root
  root2 := Elkies28.K28Z015.datum372.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144111)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62787, by decide⟩ ⟨62788, by decide⟩ ⟨62789, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144111) = [(62787, 2), (62788, 2), (62789, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum370 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum371 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum372 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum370 (mem313 Elkies28.K28Z015.datum370 hm0) ⟨62787, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum371 (mem313 Elkies28.K28Z015.datum371 hm1) ⟨62788, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum372 (mem313 Elkies28.K28Z015.datum372 hm2) ⟨62789, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144111

namespace Row144112
local instance : Fact (Nat.Prime 786803) := ⟨Elkies28.K28Z015.datum374.prime⟩
noncomputable def split : SplitData 786803 where
  t0 := Elkies28.K28Z015.datum374.translatedRoot
  t1 := Elkies28.K28Z015.datum375.translatedRoot
  t2 := Elkies28.K28Z015.datum376.translatedRoot
  exponent := Elkies28.K28Z015.datum374.exponent
  root0 := Elkies28.K28Z015.datum374.root
  root1 := Elkies28.K28Z015.datum375.root
  root2 := Elkies28.K28Z015.datum376.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144112)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62791, by decide⟩ ⟨62792, by decide⟩ ⟨62793, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144112) = [(62791, 2), (62792, 2), (62793, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum374 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum375 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum376 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum374 (mem313 Elkies28.K28Z015.datum374 hm0) ⟨62791, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum375 (mem313 Elkies28.K28Z015.datum375 hm1) ⟨62792, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum376 (mem313 Elkies28.K28Z015.datum376 hm2) ⟨62793, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144112

namespace Row144113
local instance : Fact (Nat.Prime 786881) := ⟨Elkies28.K28Z015.datum379.prime⟩
noncomputable def split : SplitData 786881 where
  t0 := Elkies28.K28Z015.datum379.translatedRoot
  t1 := Elkies28.K28Z015.datum380.translatedRoot
  t2 := Elkies28.K28Z015.datum381.translatedRoot
  exponent := Elkies28.K28Z015.datum379.exponent
  root0 := Elkies28.K28Z015.datum379.root
  root1 := Elkies28.K28Z015.datum380.root
  root2 := Elkies28.K28Z015.datum381.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144113)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62796, by decide⟩ ⟨62797, by decide⟩ ⟨62798, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144113) = [(62796, 2), (62797, 2), (62798, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum379 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum380 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum381 ∈ Elkies28.K28C313.rawData := by simp [Elkies28.K28C313.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum379 (mem313 Elkies28.K28Z015.datum379 hm0) ⟨62796, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum380 (mem313 Elkies28.K28Z015.datum380 hm1) ⟨62797, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum381 (mem313 Elkies28.K28Z015.datum381 hm2) ⟨62798, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144113

namespace Row144114
local instance : Fact (Nat.Prime 787217) := ⟨Elkies28.K28Z015.datum400.prime⟩
noncomputable def split : SplitData 787217 where
  t0 := Elkies28.K28Z015.datum400.translatedRoot
  t1 := Elkies28.K28Z015.datum401.translatedRoot
  t2 := Elkies28.K28Z015.datum402.translatedRoot
  exponent := Elkies28.K28Z015.datum400.exponent
  root0 := Elkies28.K28Z015.datum400.root
  root1 := Elkies28.K28Z015.datum401.root
  root2 := Elkies28.K28Z015.datum402.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144114)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62817, by decide⟩ ⟨62818, by decide⟩ ⟨62819, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144114) = [(62817, 2), (62818, 2), (62819, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum400 ∈ Elkies28.K28C314.rawData := by simp [Elkies28.K28C314.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum401 ∈ Elkies28.K28C314.rawData := by simp [Elkies28.K28C314.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum402 ∈ Elkies28.K28C314.rawData := by simp [Elkies28.K28C314.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum400 (mem314 Elkies28.K28Z015.datum400 hm0) ⟨62817, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum401 (mem314 Elkies28.K28Z015.datum401 hm1) ⟨62818, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum402 (mem314 Elkies28.K28Z015.datum402 hm2) ⟨62819, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144114

namespace Row144115
local instance : Fact (Nat.Prime 787331) := ⟨Elkies28.K28Z015.datum406.prime⟩
noncomputable def split : SplitData 787331 where
  t0 := Elkies28.K28Z015.datum406.translatedRoot
  t1 := Elkies28.K28Z015.datum407.translatedRoot
  t2 := Elkies28.K28Z015.datum408.translatedRoot
  exponent := Elkies28.K28Z015.datum406.exponent
  root0 := Elkies28.K28Z015.datum406.root
  root1 := Elkies28.K28Z015.datum407.root
  root2 := Elkies28.K28Z015.datum408.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144115)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62823, by decide⟩ ⟨62824, by decide⟩ ⟨62825, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144115) = [(62823, 2), (62824, 2), (62825, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum406 ∈ Elkies28.K28C314.rawData := by simp [Elkies28.K28C314.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum407 ∈ Elkies28.K28C314.rawData := by simp [Elkies28.K28C314.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum408 ∈ Elkies28.K28C314.rawData := by simp [Elkies28.K28C314.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum406 (mem314 Elkies28.K28Z015.datum406 hm0) ⟨62823, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum407 (mem314 Elkies28.K28Z015.datum407 hm1) ⟨62824, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum408 (mem314 Elkies28.K28Z015.datum408 hm2) ⟨62825, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144115

namespace Row144116
local instance : Fact (Nat.Prime 787357) := ⟨Elkies28.K28Z015.datum410.prime⟩
noncomputable def split : SplitData 787357 where
  t0 := Elkies28.K28Z015.datum410.translatedRoot
  t1 := Elkies28.K28Z015.datum411.translatedRoot
  t2 := Elkies28.K28Z015.datum412.translatedRoot
  exponent := Elkies28.K28Z015.datum410.exponent
  root0 := Elkies28.K28Z015.datum410.root
  root1 := Elkies28.K28Z015.datum411.root
  root2 := Elkies28.K28Z015.datum412.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144116)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62827, by decide⟩ ⟨62828, by decide⟩ ⟨62829, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144116) = [(62827, 2), (62828, 2), (62829, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum410 ∈ Elkies28.K28C314.rawData := by simp [Elkies28.K28C314.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum411 ∈ Elkies28.K28C314.rawData := by simp [Elkies28.K28C314.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum412 ∈ Elkies28.K28C314.rawData := by simp [Elkies28.K28C314.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum410 (mem314 Elkies28.K28Z015.datum410 hm0) ⟨62827, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum411 (mem314 Elkies28.K28Z015.datum411 hm1) ⟨62828, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum412 (mem314 Elkies28.K28Z015.datum412 hm2) ⟨62829, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144116

namespace Row144117
local instance : Fact (Nat.Prime 787439) := ⟨Elkies28.K28Z015.datum415.prime⟩
noncomputable def split : SplitData 787439 where
  t0 := Elkies28.K28Z015.datum415.translatedRoot
  t1 := Elkies28.K28Z015.datum416.translatedRoot
  t2 := Elkies28.K28Z015.datum417.translatedRoot
  exponent := Elkies28.K28Z015.datum415.exponent
  root0 := Elkies28.K28Z015.datum415.root
  root1 := Elkies28.K28Z015.datum416.root
  root2 := Elkies28.K28Z015.datum417.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144117)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62832, by decide⟩ ⟨62833, by decide⟩ ⟨62834, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144117) = [(62832, 2), (62833, 2), (62834, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum415 ∈ Elkies28.K28C314.rawData := by simp [Elkies28.K28C314.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum416 ∈ Elkies28.K28C314.rawData := by simp [Elkies28.K28C314.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum417 ∈ Elkies28.K28C314.rawData := by simp [Elkies28.K28C314.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum415 (mem314 Elkies28.K28Z015.datum415 hm0) ⟨62832, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum416 (mem314 Elkies28.K28Z015.datum416 hm1) ⟨62833, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum417 (mem314 Elkies28.K28Z015.datum417 hm2) ⟨62834, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144117

namespace Row144118
local instance : Fact (Nat.Prime 787573) := ⟨Elkies28.K28Z015.datum423.prime⟩
noncomputable def split : SplitData 787573 where
  t0 := Elkies28.K28Z015.datum423.translatedRoot
  t1 := Elkies28.K28Z015.datum424.translatedRoot
  t2 := Elkies28.K28Z015.datum425.translatedRoot
  exponent := Elkies28.K28Z015.datum423.exponent
  root0 := Elkies28.K28Z015.datum423.root
  root1 := Elkies28.K28Z015.datum424.root
  root2 := Elkies28.K28Z015.datum425.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144118)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62840, by decide⟩ ⟨62841, by decide⟩ ⟨62842, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144118) = [(62840, 2), (62841, 2), (62842, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum423 ∈ Elkies28.K28C314.rawData := by simp [Elkies28.K28C314.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum424 ∈ Elkies28.K28C314.rawData := by simp [Elkies28.K28C314.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum425 ∈ Elkies28.K28C314.rawData := by simp [Elkies28.K28C314.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum423 (mem314 Elkies28.K28Z015.datum423 hm0) ⟨62840, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum424 (mem314 Elkies28.K28Z015.datum424 hm1) ⟨62841, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum425 (mem314 Elkies28.K28Z015.datum425 hm2) ⟨62842, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144118

namespace Row144119
local instance : Fact (Nat.Prime 787771) := ⟨Elkies28.K28Z015.datum434.prime⟩
noncomputable def split : SplitData 787771 where
  t0 := Elkies28.K28Z015.datum434.translatedRoot
  t1 := Elkies28.K28Z015.datum435.translatedRoot
  t2 := Elkies28.K28Z015.datum436.translatedRoot
  exponent := Elkies28.K28Z015.datum434.exponent
  root0 := Elkies28.K28Z015.datum434.root
  root1 := Elkies28.K28Z015.datum435.root
  root2 := Elkies28.K28Z015.datum436.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144119)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62851, by decide⟩ ⟨62852, by decide⟩ ⟨62853, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144119) = [(62851, 2), (62852, 2), (62853, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum434 ∈ Elkies28.K28C314.rawData := by simp [Elkies28.K28C314.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum435 ∈ Elkies28.K28C314.rawData := by simp [Elkies28.K28C314.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum436 ∈ Elkies28.K28C314.rawData := by simp [Elkies28.K28C314.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum434 (mem314 Elkies28.K28Z015.datum434 hm0) ⟨62851, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum435 (mem314 Elkies28.K28Z015.datum435 hm1) ⟨62852, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum436 (mem314 Elkies28.K28Z015.datum436 hm2) ⟨62853, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144119

namespace Row144120
local instance : Fact (Nat.Prime 787907) := ⟨Elkies28.K28Z015.datum443.prime⟩
noncomputable def split : SplitData 787907 where
  t0 := Elkies28.K28Z015.datum443.translatedRoot
  t1 := Elkies28.K28Z015.datum444.translatedRoot
  t2 := Elkies28.K28Z015.datum445.translatedRoot
  exponent := Elkies28.K28Z015.datum443.exponent
  root0 := Elkies28.K28Z015.datum443.root
  root1 := Elkies28.K28Z015.datum444.root
  root2 := Elkies28.K28Z015.datum445.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144120)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62860, by decide⟩ ⟨62861, by decide⟩ ⟨62862, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144120) = [(62860, 2), (62861, 2), (62862, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum443 ∈ Elkies28.K28C314.rawData := by simp [Elkies28.K28C314.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum444 ∈ Elkies28.K28C314.rawData := by simp [Elkies28.K28C314.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum445 ∈ Elkies28.K28C314.rawData := by simp [Elkies28.K28C314.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum443 (mem314 Elkies28.K28Z015.datum443 hm0) ⟨62860, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum444 (mem314 Elkies28.K28Z015.datum444 hm1) ⟨62861, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum445 (mem314 Elkies28.K28Z015.datum445 hm2) ⟨62862, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144120

namespace Row144121
local instance : Fact (Nat.Prime 788023) := ⟨Elkies28.K28Z015.datum448.prime⟩
noncomputable def split : SplitData 788023 where
  t0 := Elkies28.K28Z015.datum448.translatedRoot
  t1 := Elkies28.K28Z015.datum449.translatedRoot
  t2 := Elkies28.K28Z015.datum450.translatedRoot
  exponent := Elkies28.K28Z015.datum448.exponent
  root0 := Elkies28.K28Z015.datum448.root
  root1 := Elkies28.K28Z015.datum449.root
  root2 := Elkies28.K28Z015.datum450.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144121)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62865, by decide⟩ ⟨62866, by decide⟩ ⟨62867, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144121) = [(62865, 2), (62866, 2), (62867, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum448 ∈ Elkies28.K28C314.rawData := by simp [Elkies28.K28C314.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum449 ∈ Elkies28.K28C314.rawData := by simp [Elkies28.K28C314.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum450 ∈ Elkies28.K28C314.rawData := by simp [Elkies28.K28C314.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum448 (mem314 Elkies28.K28Z015.datum448 hm0) ⟨62865, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum449 (mem314 Elkies28.K28Z015.datum449 hm1) ⟨62866, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum450 (mem314 Elkies28.K28Z015.datum450 hm2) ⟨62867, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144121

namespace Row144122
local instance : Fact (Nat.Prime 788213) := ⟨Elkies28.K28Z015.datum461.prime⟩
noncomputable def split : SplitData 788213 where
  t0 := Elkies28.K28Z015.datum461.translatedRoot
  t1 := Elkies28.K28Z015.datum462.translatedRoot
  t2 := Elkies28.K28Z015.datum463.translatedRoot
  exponent := Elkies28.K28Z015.datum461.exponent
  root0 := Elkies28.K28Z015.datum461.root
  root1 := Elkies28.K28Z015.datum462.root
  root2 := Elkies28.K28Z015.datum463.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144122)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62878, by decide⟩ ⟨62879, by decide⟩ ⟨62880, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144122) = [(62878, 2), (62879, 2), (62880, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum461 ∈ Elkies28.K28C314.rawData := by simp [Elkies28.K28C314.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum462 ∈ Elkies28.K28C314.rawData := by simp [Elkies28.K28C314.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum463 ∈ Elkies28.K28C314.rawData := by simp [Elkies28.K28C314.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum461 (mem314 Elkies28.K28Z015.datum461 hm0) ⟨62878, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum462 (mem314 Elkies28.K28Z015.datum462 hm1) ⟨62879, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum463 (mem314 Elkies28.K28Z015.datum463 hm2) ⟨62880, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144122

namespace Row144123
local instance : Fact (Nat.Prime 788369) := ⟨Elkies28.K28Z015.datum472.prime⟩
noncomputable def split : SplitData 788369 where
  t0 := Elkies28.K28Z015.datum472.translatedRoot
  t1 := Elkies28.K28Z015.datum473.translatedRoot
  t2 := Elkies28.K28Z015.datum474.translatedRoot
  exponent := Elkies28.K28Z015.datum472.exponent
  root0 := Elkies28.K28Z015.datum472.root
  root1 := Elkies28.K28Z015.datum473.root
  root2 := Elkies28.K28Z015.datum474.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144123)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62889, by decide⟩ ⟨62890, by decide⟩ ⟨62891, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144123) = [(62889, 2), (62890, 2), (62891, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum472 ∈ Elkies28.K28C314.rawData := by simp [Elkies28.K28C314.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum473 ∈ Elkies28.K28C314.rawData := by simp [Elkies28.K28C314.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum474 ∈ Elkies28.K28C314.rawData := by simp [Elkies28.K28C314.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum472 (mem314 Elkies28.K28Z015.datum472 hm0) ⟨62889, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum473 (mem314 Elkies28.K28Z015.datum473 hm1) ⟨62890, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum474 (mem314 Elkies28.K28Z015.datum474 hm2) ⟨62891, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144123

namespace Row144124
local instance : Fact (Nat.Prime 788537) := ⟨Elkies28.K28Z015.datum485.prime⟩
noncomputable def split : SplitData 788537 where
  t0 := Elkies28.K28Z015.datum485.translatedRoot
  t1 := Elkies28.K28Z015.datum486.translatedRoot
  t2 := Elkies28.K28Z015.datum487.translatedRoot
  exponent := Elkies28.K28Z015.datum485.exponent
  root0 := Elkies28.K28Z015.datum485.root
  root1 := Elkies28.K28Z015.datum486.root
  root2 := Elkies28.K28Z015.datum487.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144124)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62902, by decide⟩ ⟨62903, by decide⟩ ⟨62904, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144124) = [(62902, 2), (62903, 2), (62904, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum485 ∈ Elkies28.K28C314.rawData := by simp [Elkies28.K28C314.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum486 ∈ Elkies28.K28C314.rawData := by simp [Elkies28.K28C314.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum487 ∈ Elkies28.K28C314.rawData := by simp [Elkies28.K28C314.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum485 (mem314 Elkies28.K28Z015.datum485 hm0) ⟨62902, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum486 (mem314 Elkies28.K28Z015.datum486 hm1) ⟨62903, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum487 (mem314 Elkies28.K28Z015.datum487 hm2) ⟨62904, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144124

namespace Row144125
local instance : Fact (Nat.Prime 788621) := ⟨Elkies28.K28Z015.datum491.prime⟩
noncomputable def split : SplitData 788621 where
  t0 := Elkies28.K28Z015.datum491.translatedRoot
  t1 := Elkies28.K28Z015.datum492.translatedRoot
  t2 := Elkies28.K28Z015.datum493.translatedRoot
  exponent := Elkies28.K28Z015.datum491.exponent
  root0 := Elkies28.K28Z015.datum491.root
  root1 := Elkies28.K28Z015.datum492.root
  root2 := Elkies28.K28Z015.datum493.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144125)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62908, by decide⟩ ⟨62909, by decide⟩ ⟨62910, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144125) = [(62908, 2), (62909, 2), (62910, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum491 ∈ Elkies28.K28C314.rawData := by simp [Elkies28.K28C314.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum492 ∈ Elkies28.K28C314.rawData := by simp [Elkies28.K28C314.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum493 ∈ Elkies28.K28C314.rawData := by simp [Elkies28.K28C314.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum491 (mem314 Elkies28.K28Z015.datum491 hm0) ⟨62908, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum492 (mem314 Elkies28.K28Z015.datum492 hm1) ⟨62909, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum493 (mem314 Elkies28.K28Z015.datum493 hm2) ⟨62910, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144125

namespace Row144126
local instance : Fact (Nat.Prime 788873) := ⟨Elkies28.K28Z015.datum504.prime⟩
noncomputable def split : SplitData 788873 where
  t0 := Elkies28.K28Z015.datum504.translatedRoot
  t1 := Elkies28.K28Z015.datum505.translatedRoot
  t2 := Elkies28.K28Z015.datum506.translatedRoot
  exponent := Elkies28.K28Z015.datum504.exponent
  root0 := Elkies28.K28Z015.datum504.root
  root1 := Elkies28.K28Z015.datum505.root
  root2 := Elkies28.K28Z015.datum506.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144126)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62921, by decide⟩ ⟨62922, by decide⟩ ⟨62923, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144126) = [(62921, 2), (62922, 2), (62923, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum504 ∈ Elkies28.K28C314.rawData := by simp [Elkies28.K28C314.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum505 ∈ Elkies28.K28C314.rawData := by simp [Elkies28.K28C314.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum506 ∈ Elkies28.K28C314.rawData := by simp [Elkies28.K28C314.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum504 (mem314 Elkies28.K28Z015.datum504 hm0) ⟨62921, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum505 (mem314 Elkies28.K28Z015.datum505 hm1) ⟨62922, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum506 (mem314 Elkies28.K28Z015.datum506 hm2) ⟨62923, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144126

namespace Row144127
local instance : Fact (Nat.Prime 788897) := ⟨Elkies28.K28Z015.datum507.prime⟩
noncomputable def split : SplitData 788897 where
  t0 := Elkies28.K28Z015.datum507.translatedRoot
  t1 := Elkies28.K28Z015.datum508.translatedRoot
  t2 := Elkies28.K28Z015.datum509.translatedRoot
  exponent := Elkies28.K28Z015.datum507.exponent
  root0 := Elkies28.K28Z015.datum507.root
  root1 := Elkies28.K28Z015.datum508.root
  root2 := Elkies28.K28Z015.datum509.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144127)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62924, by decide⟩ ⟨62925, by decide⟩ ⟨62926, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144127) = [(62924, 2), (62925, 2), (62926, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum507 ∈ Elkies28.K28C314.rawData := by simp [Elkies28.K28C314.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum508 ∈ Elkies28.K28C314.rawData := by simp [Elkies28.K28C314.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum509 ∈ Elkies28.K28C314.rawData := by simp [Elkies28.K28C314.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum507 (mem314 Elkies28.K28Z015.datum507 hm0) ⟨62924, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum508 (mem314 Elkies28.K28Z015.datum508 hm1) ⟨62925, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum509 (mem314 Elkies28.K28Z015.datum509 hm2) ⟨62926, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144127

namespace Row144128
local instance : Fact (Nat.Prime 788941) := ⟨Elkies28.K28Z015.datum513.prime⟩
noncomputable def split : SplitData 788941 where
  t0 := Elkies28.K28Z015.datum513.translatedRoot
  t1 := Elkies28.K28Z015.datum514.translatedRoot
  t2 := Elkies28.K28Z015.datum515.translatedRoot
  exponent := Elkies28.K28Z015.datum513.exponent
  root0 := Elkies28.K28Z015.datum513.root
  root1 := Elkies28.K28Z015.datum514.root
  root2 := Elkies28.K28Z015.datum515.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144128)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62930, by decide⟩ ⟨62931, by decide⟩ ⟨62932, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144128) = [(62930, 2), (62931, 2), (62932, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum513 ∈ Elkies28.K28C314.rawData := by simp [Elkies28.K28C314.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum514 ∈ Elkies28.K28C314.rawData := by simp [Elkies28.K28C314.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum515 ∈ Elkies28.K28C314.rawData := by simp [Elkies28.K28C314.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum513 (mem314 Elkies28.K28Z015.datum513 hm0) ⟨62930, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum514 (mem314 Elkies28.K28Z015.datum514 hm1) ⟨62931, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum515 (mem314 Elkies28.K28Z015.datum515 hm2) ⟨62932, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144128

namespace Row144129
local instance : Fact (Nat.Prime 789001) := ⟨Elkies28.K28Z015.datum521.prime⟩
noncomputable def split : SplitData 789001 where
  t0 := Elkies28.K28Z015.datum521.translatedRoot
  t1 := Elkies28.K28Z015.datum522.translatedRoot
  t2 := Elkies28.K28Z015.datum523.translatedRoot
  exponent := Elkies28.K28Z015.datum521.exponent
  root0 := Elkies28.K28Z015.datum521.root
  root1 := Elkies28.K28Z015.datum522.root
  root2 := Elkies28.K28Z015.datum523.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144129)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62938, by decide⟩ ⟨62939, by decide⟩ ⟨62940, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144129) = [(62938, 2), (62939, 2), (62940, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum521 ∈ Elkies28.K28C314.rawData := by simp [Elkies28.K28C314.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum522 ∈ Elkies28.K28C314.rawData := by simp [Elkies28.K28C314.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum523 ∈ Elkies28.K28C314.rawData := by simp [Elkies28.K28C314.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum521 (mem314 Elkies28.K28Z015.datum521 hm0) ⟨62938, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum522 (mem314 Elkies28.K28Z015.datum522 hm1) ⟨62939, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum523 (mem314 Elkies28.K28Z015.datum523 hm2) ⟨62940, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144129

namespace Row144130
local instance : Fact (Nat.Prime 789067) := ⟨Elkies28.K28Z015.datum526.prime⟩
noncomputable def split : SplitData 789067 where
  t0 := Elkies28.K28Z015.datum526.translatedRoot
  t1 := Elkies28.K28Z015.datum527.translatedRoot
  t2 := Elkies28.K28Z015.datum528.translatedRoot
  exponent := Elkies28.K28Z015.datum526.exponent
  root0 := Elkies28.K28Z015.datum526.root
  root1 := Elkies28.K28Z015.datum527.root
  root2 := Elkies28.K28Z015.datum528.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144130)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62943, by decide⟩ ⟨62944, by decide⟩ ⟨62945, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144130) = [(62943, 2), (62944, 2), (62945, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum526 ∈ Elkies28.K28C314.rawData := by simp [Elkies28.K28C314.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum527 ∈ Elkies28.K28C314.rawData := by simp [Elkies28.K28C314.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum528 ∈ Elkies28.K28C314.rawData := by simp [Elkies28.K28C314.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum526 (mem314 Elkies28.K28Z015.datum526 hm0) ⟨62943, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum527 (mem314 Elkies28.K28Z015.datum527 hm1) ⟨62944, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum528 (mem314 Elkies28.K28Z015.datum528 hm2) ⟨62945, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144130

namespace Row144131
local instance : Fact (Nat.Prime 789077) := ⟨Elkies28.K28Z015.datum529.prime⟩
noncomputable def split : SplitData 789077 where
  t0 := Elkies28.K28Z015.datum529.translatedRoot
  t1 := Elkies28.K28Z015.datum530.translatedRoot
  t2 := Elkies28.K28Z015.datum531.translatedRoot
  exponent := Elkies28.K28Z015.datum529.exponent
  root0 := Elkies28.K28Z015.datum529.root
  root1 := Elkies28.K28Z015.datum530.root
  root2 := Elkies28.K28Z015.datum531.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144131)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62946, by decide⟩ ⟨62947, by decide⟩ ⟨62948, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144131) = [(62946, 2), (62947, 2), (62948, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum529 ∈ Elkies28.K28C314.rawData := by simp [Elkies28.K28C314.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum530 ∈ Elkies28.K28C314.rawData := by simp [Elkies28.K28C314.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum531 ∈ Elkies28.K28C314.rawData := by simp [Elkies28.K28C314.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum529 (mem314 Elkies28.K28Z015.datum529 hm0) ⟨62946, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum530 (mem314 Elkies28.K28Z015.datum530 hm1) ⟨62947, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum531 (mem314 Elkies28.K28Z015.datum531 hm2) ⟨62948, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144131

namespace Row144132
local instance : Fact (Nat.Prime 789091) := ⟨Elkies28.K28Z015.datum532.prime⟩
noncomputable def split : SplitData 789091 where
  t0 := Elkies28.K28Z015.datum532.translatedRoot
  t1 := Elkies28.K28Z015.datum533.translatedRoot
  t2 := Elkies28.K28Z015.datum534.translatedRoot
  exponent := Elkies28.K28Z015.datum532.exponent
  root0 := Elkies28.K28Z015.datum532.root
  root1 := Elkies28.K28Z015.datum533.root
  root2 := Elkies28.K28Z015.datum534.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144132)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62949, by decide⟩ ⟨62950, by decide⟩ ⟨62951, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144132) = [(62949, 2), (62950, 2), (62951, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum532 ∈ Elkies28.K28C314.rawData := by simp [Elkies28.K28C314.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum533 ∈ Elkies28.K28C314.rawData := by simp [Elkies28.K28C314.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum534 ∈ Elkies28.K28C314.rawData := by simp [Elkies28.K28C314.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum532 (mem314 Elkies28.K28Z015.datum532 hm0) ⟨62949, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum533 (mem314 Elkies28.K28Z015.datum533 hm1) ⟨62950, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum534 (mem314 Elkies28.K28Z015.datum534 hm2) ⟨62951, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144132

namespace Row144133
local instance : Fact (Nat.Prime 789109) := ⟨Elkies28.K28Z015.datum536.prime⟩
noncomputable def split : SplitData 789109 where
  t0 := Elkies28.K28Z015.datum536.translatedRoot
  t1 := Elkies28.K28Z015.datum537.translatedRoot
  t2 := Elkies28.K28Z015.datum538.translatedRoot
  exponent := Elkies28.K28Z015.datum536.exponent
  root0 := Elkies28.K28Z015.datum536.root
  root1 := Elkies28.K28Z015.datum537.root
  root2 := Elkies28.K28Z015.datum538.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144133)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62953, by decide⟩ ⟨62954, by decide⟩ ⟨62955, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144133) = [(62953, 2), (62954, 2), (62955, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum536 ∈ Elkies28.K28C314.rawData := by simp [Elkies28.K28C314.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum537 ∈ Elkies28.K28C314.rawData := by simp [Elkies28.K28C314.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum538 ∈ Elkies28.K28C314.rawData := by simp [Elkies28.K28C314.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum536 (mem314 Elkies28.K28Z015.datum536 hm0) ⟨62953, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum537 (mem314 Elkies28.K28Z015.datum537 hm1) ⟨62954, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum538 (mem314 Elkies28.K28Z015.datum538 hm2) ⟨62955, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144133

namespace Row144134
local instance : Fact (Nat.Prime 789149) := ⟨Elkies28.K28Z015.datum540.prime⟩
noncomputable def split : SplitData 789149 where
  t0 := Elkies28.K28Z015.datum540.translatedRoot
  t1 := Elkies28.K28Z015.datum541.translatedRoot
  t2 := Elkies28.K28Z015.datum542.translatedRoot
  exponent := Elkies28.K28Z015.datum540.exponent
  root0 := Elkies28.K28Z015.datum540.root
  root1 := Elkies28.K28Z015.datum541.root
  root2 := Elkies28.K28Z015.datum542.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144134)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62957, by decide⟩ ⟨62958, by decide⟩ ⟨62959, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144134) = [(62957, 2), (62958, 2), (62959, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum540 ∈ Elkies28.K28C314.rawData := by simp [Elkies28.K28C314.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum541 ∈ Elkies28.K28C314.rawData := by simp [Elkies28.K28C314.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum542 ∈ Elkies28.K28C314.rawData := by simp [Elkies28.K28C314.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum540 (mem314 Elkies28.K28Z015.datum540 hm0) ⟨62957, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum541 (mem314 Elkies28.K28Z015.datum541 hm1) ⟨62958, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum542 (mem314 Elkies28.K28Z015.datum542 hm2) ⟨62959, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144134

namespace Row144135
local instance : Fact (Nat.Prime 789227) := ⟨Elkies28.K28Z015.datum545.prime⟩
noncomputable def split : SplitData 789227 where
  t0 := Elkies28.K28Z015.datum545.translatedRoot
  t1 := Elkies28.K28Z015.datum546.translatedRoot
  t2 := Elkies28.K28Z015.datum547.translatedRoot
  exponent := Elkies28.K28Z015.datum545.exponent
  root0 := Elkies28.K28Z015.datum545.root
  root1 := Elkies28.K28Z015.datum546.root
  root2 := Elkies28.K28Z015.datum547.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144135)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62962, by decide⟩ ⟨62963, by decide⟩ ⟨62964, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144135) = [(62962, 2), (62963, 2), (62964, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum545 ∈ Elkies28.K28C314.rawData := by simp [Elkies28.K28C314.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum546 ∈ Elkies28.K28C314.rawData := by simp [Elkies28.K28C314.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum547 ∈ Elkies28.K28C314.rawData := by simp [Elkies28.K28C314.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum545 (mem314 Elkies28.K28Z015.datum545 hm0) ⟨62962, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum546 (mem314 Elkies28.K28Z015.datum546 hm1) ⟨62963, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum547 (mem314 Elkies28.K28Z015.datum547 hm2) ⟨62964, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144135

namespace Row144136
local instance : Fact (Nat.Prime 789331) := ⟨Elkies28.K28Z015.datum551.prime⟩
noncomputable def split : SplitData 789331 where
  t0 := Elkies28.K28Z015.datum551.translatedRoot
  t1 := Elkies28.K28Z015.datum552.translatedRoot
  t2 := Elkies28.K28Z015.datum553.translatedRoot
  exponent := Elkies28.K28Z015.datum551.exponent
  root0 := Elkies28.K28Z015.datum551.root
  root1 := Elkies28.K28Z015.datum552.root
  root2 := Elkies28.K28Z015.datum553.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144136)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62968, by decide⟩ ⟨62969, by decide⟩ ⟨62970, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144136) = [(62968, 2), (62969, 2), (62970, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum551 ∈ Elkies28.K28C314.rawData := by simp [Elkies28.K28C314.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum552 ∈ Elkies28.K28C314.rawData := by simp [Elkies28.K28C314.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum553 ∈ Elkies28.K28C314.rawData := by simp [Elkies28.K28C314.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum551 (mem314 Elkies28.K28Z015.datum551 hm0) ⟨62968, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum552 (mem314 Elkies28.K28Z015.datum552 hm1) ⟨62969, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum553 (mem314 Elkies28.K28Z015.datum553 hm2) ⟨62970, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144136

namespace Row144137
local instance : Fact (Nat.Prime 789377) := ⟨Elkies28.K28Z015.datum556.prime⟩
noncomputable def split : SplitData 789377 where
  t0 := Elkies28.K28Z015.datum556.translatedRoot
  t1 := Elkies28.K28Z015.datum557.translatedRoot
  t2 := Elkies28.K28Z015.datum558.translatedRoot
  exponent := Elkies28.K28Z015.datum556.exponent
  root0 := Elkies28.K28Z015.datum556.root
  root1 := Elkies28.K28Z015.datum557.root
  root2 := Elkies28.K28Z015.datum558.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144137)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62973, by decide⟩ ⟨62974, by decide⟩ ⟨62975, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144137) = [(62973, 2), (62974, 2), (62975, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum556 ∈ Elkies28.K28C314.rawData := by simp [Elkies28.K28C314.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum557 ∈ Elkies28.K28C314.rawData := by simp [Elkies28.K28C314.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum558 ∈ Elkies28.K28C314.rawData := by simp [Elkies28.K28C314.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum556 (mem314 Elkies28.K28Z015.datum556 hm0) ⟨62973, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum557 (mem314 Elkies28.K28Z015.datum557 hm1) ⟨62974, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum558 (mem314 Elkies28.K28Z015.datum558 hm2) ⟨62975, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144137

namespace Row144138
local instance : Fact (Nat.Prime 789389) := ⟨Elkies28.K28Z015.datum559.prime⟩
noncomputable def split : SplitData 789389 where
  t0 := Elkies28.K28Z015.datum559.translatedRoot
  t1 := Elkies28.K28Z015.datum560.translatedRoot
  t2 := Elkies28.K28Z015.datum561.translatedRoot
  exponent := Elkies28.K28Z015.datum559.exponent
  root0 := Elkies28.K28Z015.datum559.root
  root1 := Elkies28.K28Z015.datum560.root
  root2 := Elkies28.K28Z015.datum561.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144138)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62976, by decide⟩ ⟨62977, by decide⟩ ⟨62978, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144138) = [(62976, 2), (62977, 2), (62978, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum559 ∈ Elkies28.K28C314.rawData := by simp [Elkies28.K28C314.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum560 ∈ Elkies28.K28C314.rawData := by simp [Elkies28.K28C314.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum561 ∈ Elkies28.K28C314.rawData := by simp [Elkies28.K28C314.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum559 (mem314 Elkies28.K28Z015.datum559 hm0) ⟨62976, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum560 (mem314 Elkies28.K28Z015.datum560 hm1) ⟨62977, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum561 (mem314 Elkies28.K28Z015.datum561 hm2) ⟨62978, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144138

namespace Row144139
local instance : Fact (Nat.Prime 789391) := ⟨Elkies28.K28Z015.datum562.prime⟩
noncomputable def split : SplitData 789391 where
  t0 := Elkies28.K28Z015.datum562.translatedRoot
  t1 := Elkies28.K28Z015.datum563.translatedRoot
  t2 := Elkies28.K28Z015.datum564.translatedRoot
  exponent := Elkies28.K28Z015.datum562.exponent
  root0 := Elkies28.K28Z015.datum562.root
  root1 := Elkies28.K28Z015.datum563.root
  root2 := Elkies28.K28Z015.datum564.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144139)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62979, by decide⟩ ⟨62980, by decide⟩ ⟨62981, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144139) = [(62979, 2), (62980, 2), (62981, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum562 ∈ Elkies28.K28C314.rawData := by simp [Elkies28.K28C314.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum563 ∈ Elkies28.K28C314.rawData := by simp [Elkies28.K28C314.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum564 ∈ Elkies28.K28C314.rawData := by simp [Elkies28.K28C314.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum562 (mem314 Elkies28.K28Z015.datum562 hm0) ⟨62979, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum563 (mem314 Elkies28.K28Z015.datum563 hm1) ⟨62980, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum564 (mem314 Elkies28.K28Z015.datum564 hm2) ⟨62981, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144139

namespace Row144140
local instance : Fact (Nat.Prime 789493) := ⟨Elkies28.K28Z015.datum567.prime⟩
noncomputable def split : SplitData 789493 where
  t0 := Elkies28.K28Z015.datum567.translatedRoot
  t1 := Elkies28.K28Z015.datum568.translatedRoot
  t2 := Elkies28.K28Z015.datum569.translatedRoot
  exponent := Elkies28.K28Z015.datum567.exponent
  root0 := Elkies28.K28Z015.datum567.root
  root1 := Elkies28.K28Z015.datum568.root
  root2 := Elkies28.K28Z015.datum569.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144140)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62984, by decide⟩ ⟨62985, by decide⟩ ⟨62986, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144140) = [(62984, 2), (62985, 2), (62986, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum567 ∈ Elkies28.K28C314.rawData := by simp [Elkies28.K28C314.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum568 ∈ Elkies28.K28C314.rawData := by simp [Elkies28.K28C314.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum569 ∈ Elkies28.K28C314.rawData := by simp [Elkies28.K28C314.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum567 (mem314 Elkies28.K28Z015.datum567 hm0) ⟨62984, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum568 (mem314 Elkies28.K28Z015.datum568 hm1) ⟨62985, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum569 (mem314 Elkies28.K28Z015.datum569 hm2) ⟨62986, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144140

namespace Row144141
local instance : Fact (Nat.Prime 789557) := ⟨Elkies28.K28Z015.datum571.prime⟩
noncomputable def split : SplitData 789557 where
  t0 := Elkies28.K28Z015.datum571.translatedRoot
  t1 := Elkies28.K28Z015.datum572.translatedRoot
  t2 := Elkies28.K28Z015.datum573.translatedRoot
  exponent := Elkies28.K28Z015.datum571.exponent
  root0 := Elkies28.K28Z015.datum571.root
  root1 := Elkies28.K28Z015.datum572.root
  root2 := Elkies28.K28Z015.datum573.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144141)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62988, by decide⟩ ⟨62989, by decide⟩ ⟨62990, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144141) = [(62988, 2), (62989, 2), (62990, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum571 ∈ Elkies28.K28C314.rawData := by simp [Elkies28.K28C314.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum572 ∈ Elkies28.K28C314.rawData := by simp [Elkies28.K28C314.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum573 ∈ Elkies28.K28C314.rawData := by simp [Elkies28.K28C314.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum571 (mem314 Elkies28.K28Z015.datum571 hm0) ⟨62988, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum572 (mem314 Elkies28.K28Z015.datum572 hm1) ⟨62989, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum573 (mem314 Elkies28.K28Z015.datum573 hm2) ⟨62990, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144141

namespace Row144142
local instance : Fact (Nat.Prime 789623) := ⟨Elkies28.K28Z015.datum578.prime⟩
noncomputable def split : SplitData 789623 where
  t0 := Elkies28.K28Z015.datum578.translatedRoot
  t1 := Elkies28.K28Z015.datum579.translatedRoot
  t2 := Elkies28.K28Z015.datum580.translatedRoot
  exponent := Elkies28.K28Z015.datum578.exponent
  root0 := Elkies28.K28Z015.datum578.root
  root1 := Elkies28.K28Z015.datum579.root
  root2 := Elkies28.K28Z015.datum580.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144142)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨62995, by decide⟩ ⟨62996, by decide⟩ ⟨62997, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144142) = [(62995, 2), (62996, 2), (62997, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum578 ∈ Elkies28.K28C314.rawData := by simp [Elkies28.K28C314.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum579 ∈ Elkies28.K28C314.rawData := by simp [Elkies28.K28C314.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum580 ∈ Elkies28.K28C314.rawData := by simp [Elkies28.K28C314.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum578 (mem314 Elkies28.K28Z015.datum578 hm0) ⟨62995, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum579 (mem314 Elkies28.K28Z015.datum579 hm1) ⟨62996, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum580 (mem314 Elkies28.K28Z015.datum580 hm2) ⟨62997, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144142

namespace Row144143
local instance : Fact (Nat.Prime 789829) := ⟨Elkies28.K28Z015.datum588.prime⟩
noncomputable def split : SplitData 789829 where
  t0 := Elkies28.K28Z015.datum588.translatedRoot
  t1 := Elkies28.K28Z015.datum589.translatedRoot
  t2 := Elkies28.K28Z015.datum590.translatedRoot
  exponent := Elkies28.K28Z015.datum588.exponent
  root0 := Elkies28.K28Z015.datum588.root
  root1 := Elkies28.K28Z015.datum589.root
  root2 := Elkies28.K28Z015.datum590.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144143)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63005, by decide⟩ ⟨63006, by decide⟩ ⟨63007, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144143) = [(63005, 2), (63006, 2), (63007, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum588 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum589 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum590 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum588 (mem315 Elkies28.K28Z015.datum588 hm0) ⟨63005, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum589 (mem315 Elkies28.K28Z015.datum589 hm1) ⟨63006, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum590 (mem315 Elkies28.K28Z015.datum590 hm2) ⟨63007, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144143

namespace Row144144
local instance : Fact (Nat.Prime 789941) := ⟨Elkies28.K28Z015.datum594.prime⟩
noncomputable def split : SplitData 789941 where
  t0 := Elkies28.K28Z015.datum594.translatedRoot
  t1 := Elkies28.K28Z015.datum595.translatedRoot
  t2 := Elkies28.K28Z015.datum596.translatedRoot
  exponent := Elkies28.K28Z015.datum594.exponent
  root0 := Elkies28.K28Z015.datum594.root
  root1 := Elkies28.K28Z015.datum595.root
  root2 := Elkies28.K28Z015.datum596.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144144)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63011, by decide⟩ ⟨63012, by decide⟩ ⟨63013, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144144) = [(63011, 2), (63012, 2), (63013, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum594 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum595 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum596 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum594 (mem315 Elkies28.K28Z015.datum594 hm0) ⟨63011, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum595 (mem315 Elkies28.K28Z015.datum595 hm1) ⟨63012, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum596 (mem315 Elkies28.K28Z015.datum596 hm2) ⟨63013, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144144

namespace Row144145
local instance : Fact (Nat.Prime 789959) := ⟨Elkies28.K28Z015.datum597.prime⟩
noncomputable def split : SplitData 789959 where
  t0 := Elkies28.K28Z015.datum597.translatedRoot
  t1 := Elkies28.K28Z015.datum598.translatedRoot
  t2 := Elkies28.K28Z015.datum599.translatedRoot
  exponent := Elkies28.K28Z015.datum597.exponent
  root0 := Elkies28.K28Z015.datum597.root
  root1 := Elkies28.K28Z015.datum598.root
  root2 := Elkies28.K28Z015.datum599.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144145)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63014, by decide⟩ ⟨63015, by decide⟩ ⟨63016, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144145) = [(63014, 2), (63015, 2), (63016, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum597 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum598 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum599 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum597 (mem315 Elkies28.K28Z015.datum597 hm0) ⟨63014, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum598 (mem315 Elkies28.K28Z015.datum598 hm1) ⟨63015, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum599 (mem315 Elkies28.K28Z015.datum599 hm2) ⟨63016, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144145

namespace Row144146
local instance : Fact (Nat.Prime 789961) := ⟨Elkies28.K28Z015.datum600.prime⟩
noncomputable def split : SplitData 789961 where
  t0 := Elkies28.K28Z015.datum600.translatedRoot
  t1 := Elkies28.K28Z015.datum601.translatedRoot
  t2 := Elkies28.K28Z015.datum602.translatedRoot
  exponent := Elkies28.K28Z015.datum600.exponent
  root0 := Elkies28.K28Z015.datum600.root
  root1 := Elkies28.K28Z015.datum601.root
  root2 := Elkies28.K28Z015.datum602.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144146)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63017, by decide⟩ ⟨63018, by decide⟩ ⟨63019, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144146) = [(63017, 2), (63018, 2), (63019, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum600 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum601 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum602 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum600 (mem315 Elkies28.K28Z015.datum600 hm0) ⟨63017, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum601 (mem315 Elkies28.K28Z015.datum601 hm1) ⟨63018, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum602 (mem315 Elkies28.K28Z015.datum602 hm2) ⟨63019, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144146

namespace Row144147
local instance : Fact (Nat.Prime 789967) := ⟨Elkies28.K28Z015.datum603.prime⟩
noncomputable def split : SplitData 789967 where
  t0 := Elkies28.K28Z015.datum603.translatedRoot
  t1 := Elkies28.K28Z015.datum604.translatedRoot
  t2 := Elkies28.K28Z015.datum605.translatedRoot
  exponent := Elkies28.K28Z015.datum603.exponent
  root0 := Elkies28.K28Z015.datum603.root
  root1 := Elkies28.K28Z015.datum604.root
  root2 := Elkies28.K28Z015.datum605.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144147)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨63020, by decide⟩ ⟨63021, by decide⟩ ⟨63022, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144147) = [(63020, 2), (63021, 2), (63022, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum603 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum604 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum605 ∈ Elkies28.K28C315.rawData := by simp [Elkies28.K28C315.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z015.datum603 (mem315 Elkies28.K28Z015.datum603 hm0) ⟨63020, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum604 (mem315 Elkies28.K28Z015.datum604 hm1) ⟨63021, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z015.datum605 (mem315 Elkies28.K28Z015.datum605 hm2) ⟨63022, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144147

def part000 : List (Fin 149155) := [rowFin 144048, rowFin 144049, rowFin 144050, rowFin 144051, rowFin 144052, rowFin 144053, rowFin 144054, rowFin 144055, rowFin 144056, rowFin 144057]

def part001 : List (Fin 149155) := [rowFin 144058, rowFin 144059, rowFin 144060, rowFin 144061, rowFin 144062, rowFin 144063, rowFin 144064, rowFin 144065, rowFin 144066, rowFin 144067]

def part002 : List (Fin 149155) := [rowFin 144068, rowFin 144069, rowFin 144070, rowFin 144071, rowFin 144072, rowFin 144073, rowFin 144074, rowFin 144075, rowFin 144076, rowFin 144077]

def part003 : List (Fin 149155) := [rowFin 144078, rowFin 144079, rowFin 144080, rowFin 144081, rowFin 144082, rowFin 144083, rowFin 144084, rowFin 144085, rowFin 144086, rowFin 144087]

def part004 : List (Fin 149155) := [rowFin 144088, rowFin 144089, rowFin 144090, rowFin 144091, rowFin 144092, rowFin 144093, rowFin 144094, rowFin 144095, rowFin 144096, rowFin 144097]

def part005 : List (Fin 149155) := [rowFin 144098, rowFin 144099, rowFin 144100, rowFin 144101, rowFin 144102, rowFin 144103, rowFin 144104, rowFin 144105, rowFin 144106, rowFin 144107]

def part006 : List (Fin 149155) := [rowFin 144108, rowFin 144109, rowFin 144110, rowFin 144111, rowFin 144112, rowFin 144113, rowFin 144114, rowFin 144115, rowFin 144116, rowFin 144117]

def part007 : List (Fin 149155) := [rowFin 144118, rowFin 144119, rowFin 144120, rowFin 144121, rowFin 144122, rowFin 144123, rowFin 144124, rowFin 144125, rowFin 144126, rowFin 144127]

def part008 : List (Fin 149155) := [rowFin 144128, rowFin 144129, rowFin 144130, rowFin 144131, rowFin 144132, rowFin 144133, rowFin 144134, rowFin 144135, rowFin 144136, rowFin 144137]

def part009 : List (Fin 149155) := [rowFin 144138, rowFin 144139, rowFin 144140, rowFin 144141, rowFin 144142, rowFin 144143, rowFin 144144, rowFin 144145, rowFin 144146, rowFin 144147]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144048.done (And.intro Row144049.done (And.intro Row144050.done (And.intro Row144051.done (And.intro Row144052.done (And.intro Row144053.done (And.intro Row144054.done (And.intro Row144055.done (And.intro Row144056.done (Row144057.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144058.done (And.intro Row144059.done (And.intro Row144060.done (And.intro Row144061.done (And.intro Row144062.done (And.intro Row144063.done (And.intro Row144064.done (And.intro Row144065.done (And.intro Row144066.done (Row144067.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144068.done (And.intro Row144069.done (And.intro Row144070.done (And.intro Row144071.done (And.intro Row144072.done (And.intro Row144073.done (And.intro Row144074.done (And.intro Row144075.done (And.intro Row144076.done (Row144077.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144078.done (And.intro Row144079.done (And.intro Row144080.done (And.intro Row144081.done (And.intro Row144082.done (And.intro Row144083.done (And.intro Row144084.done (And.intro Row144085.done (And.intro Row144086.done (Row144087.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144088.done (And.intro Row144089.done (And.intro Row144090.done (And.intro Row144091.done (And.intro Row144092.done (And.intro Row144093.done (And.intro Row144094.done (And.intro Row144095.done (And.intro Row144096.done (Row144097.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144098.done (And.intro Row144099.done (And.intro Row144100.done (And.intro Row144101.done (And.intro Row144102.done (And.intro Row144103.done (And.intro Row144104.done (And.intro Row144105.done (And.intro Row144106.done (Row144107.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144108.done (And.intro Row144109.done (And.intro Row144110.done (And.intro Row144111.done (And.intro Row144112.done (And.intro Row144113.done (And.intro Row144114.done (And.intro Row144115.done (And.intro Row144116.done (Row144117.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144118.done (And.intro Row144119.done (And.intro Row144120.done (And.intro Row144121.done (And.intro Row144122.done (And.intro Row144123.done (And.intro Row144124.done (And.intro Row144125.done (And.intro Row144126.done (Row144127.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144128.done (And.intro Row144129.done (And.intro Row144130.done (And.intro Row144131.done (And.intro Row144132.done (And.intro Row144133.done (And.intro Row144134.done (And.intro Row144135.done (And.intro Row144136.done (Row144137.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144138.done (And.intro Row144139.done (And.intro Row144140.done (And.intro Row144141.done (And.intro Row144142.done (And.intro Row144143.done (And.intro Row144144.done (And.intro Row144145.done (And.intro Row144146.done (Row144147.done)))))))))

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
end Elkies28.ScalarShards.G105
