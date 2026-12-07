import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28R077
import roots.K28R078
import roots.K28R079
import roots.K28R080

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G027
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem077 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C077.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N001.rawData,
    Elkies28.K28T00N009.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))))

private lemma mem078 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C078.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N001.rawData,
    Elkies28.K28T00N009.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr h)))))))))))))))))))

private lemma mem079 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C079.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N001.rawData,
    Elkies28.K28T00N009.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr h))))))))))))))))))

private lemma mem080 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C080.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N001.rawData,
    Elkies28.K28T00N010.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))))))))))))))))))))

namespace Row136248
local instance : Fact (Nat.Prime 169919) := ⟨Elkies28.K28R077.datum164.prime⟩
noncomputable def split : SplitData 169919 where
  t0 := Elkies28.K28R077.datum164.translatedRoot
  t1 := Elkies28.K28R077.datum165.translatedRoot
  t2 := Elkies28.K28R077.datum166.translatedRoot
  exponent := Elkies28.K28R077.datum164.exponent
  root0 := Elkies28.K28R077.datum164.root
  root1 := Elkies28.K28R077.datum165.root
  root2 := Elkies28.K28R077.datum166.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136248)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15581, by decide⟩ ⟨15582, by decide⟩ ⟨15583, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136248) = [(15581, 2), (15582, 2), (15583, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum164 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum165 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum166 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R077.datum164 (mem077 Elkies28.K28R077.datum164 hm0) ⟨15581, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R077.datum165 (mem077 Elkies28.K28R077.datum165 hm1) ⟨15582, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R077.datum166 (mem077 Elkies28.K28R077.datum166 hm2) ⟨15583, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136248

namespace Row136249
local instance : Fact (Nat.Prime 169951) := ⟨Elkies28.K28R077.datum170.prime⟩
noncomputable def split : SplitData 169951 where
  t0 := Elkies28.K28R077.datum170.translatedRoot
  t1 := Elkies28.K28R077.datum171.translatedRoot
  t2 := Elkies28.K28R077.datum172.translatedRoot
  exponent := Elkies28.K28R077.datum170.exponent
  root0 := Elkies28.K28R077.datum170.root
  root1 := Elkies28.K28R077.datum171.root
  root2 := Elkies28.K28R077.datum172.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136249)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15587, by decide⟩ ⟨15588, by decide⟩ ⟨15589, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136249) = [(15587, 2), (15588, 2), (15589, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum170 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum171 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum172 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R077.datum170 (mem077 Elkies28.K28R077.datum170 hm0) ⟨15587, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R077.datum171 (mem077 Elkies28.K28R077.datum171 hm1) ⟨15588, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R077.datum172 (mem077 Elkies28.K28R077.datum172 hm2) ⟨15589, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136249

namespace Row136250
local instance : Fact (Nat.Prime 169957) := ⟨Elkies28.K28R077.datum173.prime⟩
noncomputable def split : SplitData 169957 where
  t0 := Elkies28.K28R077.datum173.translatedRoot
  t1 := Elkies28.K28R077.datum174.translatedRoot
  t2 := Elkies28.K28R077.datum175.translatedRoot
  exponent := Elkies28.K28R077.datum173.exponent
  root0 := Elkies28.K28R077.datum173.root
  root1 := Elkies28.K28R077.datum174.root
  root2 := Elkies28.K28R077.datum175.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136250)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15590, by decide⟩ ⟨15591, by decide⟩ ⟨15592, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136250) = [(15590, 2), (15591, 2), (15592, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum173 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum174 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum175 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R077.datum173 (mem077 Elkies28.K28R077.datum173 hm0) ⟨15590, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R077.datum174 (mem077 Elkies28.K28R077.datum174 hm1) ⟨15591, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R077.datum175 (mem077 Elkies28.K28R077.datum175 hm2) ⟨15592, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136250

namespace Row136251
local instance : Fact (Nat.Prime 170047) := ⟨Elkies28.K28R077.datum179.prime⟩
noncomputable def split : SplitData 170047 where
  t0 := Elkies28.K28R077.datum179.translatedRoot
  t1 := Elkies28.K28R077.datum180.translatedRoot
  t2 := Elkies28.K28R077.datum181.translatedRoot
  exponent := Elkies28.K28R077.datum179.exponent
  root0 := Elkies28.K28R077.datum179.root
  root1 := Elkies28.K28R077.datum180.root
  root2 := Elkies28.K28R077.datum181.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136251)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15596, by decide⟩ ⟨15597, by decide⟩ ⟨15598, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136251) = [(15596, 2), (15597, 2), (15598, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum179 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum180 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum181 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R077.datum179 (mem077 Elkies28.K28R077.datum179 hm0) ⟨15596, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R077.datum180 (mem077 Elkies28.K28R077.datum180 hm1) ⟨15597, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R077.datum181 (mem077 Elkies28.K28R077.datum181 hm2) ⟨15598, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136251

namespace Row136252
local instance : Fact (Nat.Prime 170063) := ⟨Elkies28.K28R077.datum183.prime⟩
noncomputable def split : SplitData 170063 where
  t0 := Elkies28.K28R077.datum183.translatedRoot
  t1 := Elkies28.K28R077.datum184.translatedRoot
  t2 := Elkies28.K28R077.datum185.translatedRoot
  exponent := Elkies28.K28R077.datum183.exponent
  root0 := Elkies28.K28R077.datum183.root
  root1 := Elkies28.K28R077.datum184.root
  root2 := Elkies28.K28R077.datum185.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136252)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15600, by decide⟩ ⟨15601, by decide⟩ ⟨15602, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136252) = [(15600, 2), (15601, 2), (15602, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum183 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum184 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum185 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R077.datum183 (mem078 Elkies28.K28R077.datum183 hm0) ⟨15600, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R077.datum184 (mem078 Elkies28.K28R077.datum184 hm1) ⟨15601, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R077.datum185 (mem078 Elkies28.K28R077.datum185 hm2) ⟨15602, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136252

namespace Row136253
local instance : Fact (Nat.Prime 170099) := ⟨Elkies28.K28R077.datum187.prime⟩
noncomputable def split : SplitData 170099 where
  t0 := Elkies28.K28R077.datum187.translatedRoot
  t1 := Elkies28.K28R077.datum188.translatedRoot
  t2 := Elkies28.K28R077.datum189.translatedRoot
  exponent := Elkies28.K28R077.datum187.exponent
  root0 := Elkies28.K28R077.datum187.root
  root1 := Elkies28.K28R077.datum188.root
  root2 := Elkies28.K28R077.datum189.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136253)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15604, by decide⟩ ⟨15605, by decide⟩ ⟨15606, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136253) = [(15604, 2), (15605, 2), (15606, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum187 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum188 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum189 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R077.datum187 (mem078 Elkies28.K28R077.datum187 hm0) ⟨15604, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R077.datum188 (mem078 Elkies28.K28R077.datum188 hm1) ⟨15605, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R077.datum189 (mem078 Elkies28.K28R077.datum189 hm2) ⟨15606, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136253

namespace Row136254
local instance : Fact (Nat.Prime 170123) := ⟨Elkies28.K28R077.datum191.prime⟩
noncomputable def split : SplitData 170123 where
  t0 := Elkies28.K28R077.datum191.translatedRoot
  t1 := Elkies28.K28R077.datum192.translatedRoot
  t2 := Elkies28.K28R077.datum193.translatedRoot
  exponent := Elkies28.K28R077.datum191.exponent
  root0 := Elkies28.K28R077.datum191.root
  root1 := Elkies28.K28R077.datum192.root
  root2 := Elkies28.K28R077.datum193.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136254)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15608, by decide⟩ ⟨15609, by decide⟩ ⟨15610, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136254) = [(15608, 2), (15609, 2), (15610, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum191 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum192 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum193 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R077.datum191 (mem078 Elkies28.K28R077.datum191 hm0) ⟨15608, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R077.datum192 (mem078 Elkies28.K28R077.datum192 hm1) ⟨15609, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R077.datum193 (mem078 Elkies28.K28R077.datum193 hm2) ⟨15610, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136254

namespace Row136255
local instance : Fact (Nat.Prime 170249) := ⟨Elkies28.K28R077.datum198.prime⟩
noncomputable def split : SplitData 170249 where
  t0 := Elkies28.K28R077.datum198.translatedRoot
  t1 := Elkies28.K28R077.datum199.translatedRoot
  t2 := Elkies28.K28R078.datum000.translatedRoot
  exponent := Elkies28.K28R077.datum198.exponent
  root0 := Elkies28.K28R077.datum198.root
  root1 := Elkies28.K28R077.datum199.root
  root2 := Elkies28.K28R078.datum000.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136255)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15615, by decide⟩ ⟨15616, by decide⟩ ⟨15617, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136255) = [(15615, 2), (15616, 2), (15617, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum198 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum199 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum000 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R077.datum198 (mem078 Elkies28.K28R077.datum198 hm0) ⟨15615, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R077.datum199 (mem078 Elkies28.K28R077.datum199 hm1) ⟨15616, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R078.datum000 (mem078 Elkies28.K28R078.datum000 hm2) ⟨15617, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136255

namespace Row136256
local instance : Fact (Nat.Prime 170347) := ⟨Elkies28.K28R078.datum007.prime⟩
noncomputable def split : SplitData 170347 where
  t0 := Elkies28.K28R078.datum007.translatedRoot
  t1 := Elkies28.K28R078.datum008.translatedRoot
  t2 := Elkies28.K28R078.datum009.translatedRoot
  exponent := Elkies28.K28R078.datum007.exponent
  root0 := Elkies28.K28R078.datum007.root
  root1 := Elkies28.K28R078.datum008.root
  root2 := Elkies28.K28R078.datum009.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136256)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15624, by decide⟩ ⟨15625, by decide⟩ ⟨15626, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136256) = [(15624, 2), (15625, 2), (15626, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum007 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum008 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum009 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R078.datum007 (mem078 Elkies28.K28R078.datum007 hm0) ⟨15624, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R078.datum008 (mem078 Elkies28.K28R078.datum008 hm1) ⟨15625, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R078.datum009 (mem078 Elkies28.K28R078.datum009 hm2) ⟨15626, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136256

namespace Row136257
local instance : Fact (Nat.Prime 170369) := ⟨Elkies28.K28R078.datum012.prime⟩
noncomputable def split : SplitData 170369 where
  t0 := Elkies28.K28R078.datum012.translatedRoot
  t1 := Elkies28.K28R078.datum013.translatedRoot
  t2 := Elkies28.K28R078.datum014.translatedRoot
  exponent := Elkies28.K28R078.datum012.exponent
  root0 := Elkies28.K28R078.datum012.root
  root1 := Elkies28.K28R078.datum013.root
  root2 := Elkies28.K28R078.datum014.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136257)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15629, by decide⟩ ⟨15630, by decide⟩ ⟨15631, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136257) = [(15629, 2), (15630, 2), (15631, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum012 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum013 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum014 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R078.datum012 (mem078 Elkies28.K28R078.datum012 hm0) ⟨15629, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R078.datum013 (mem078 Elkies28.K28R078.datum013 hm1) ⟨15630, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R078.datum014 (mem078 Elkies28.K28R078.datum014 hm2) ⟨15631, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136257

namespace Row136258
local instance : Fact (Nat.Prime 170371) := ⟨Elkies28.K28R078.datum015.prime⟩
noncomputable def split : SplitData 170371 where
  t0 := Elkies28.K28R078.datum015.translatedRoot
  t1 := Elkies28.K28R078.datum016.translatedRoot
  t2 := Elkies28.K28R078.datum017.translatedRoot
  exponent := Elkies28.K28R078.datum015.exponent
  root0 := Elkies28.K28R078.datum015.root
  root1 := Elkies28.K28R078.datum016.root
  root2 := Elkies28.K28R078.datum017.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136258)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15632, by decide⟩ ⟨15633, by decide⟩ ⟨15634, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136258) = [(15632, 2), (15633, 2), (15634, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum015 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum016 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum017 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R078.datum015 (mem078 Elkies28.K28R078.datum015 hm0) ⟨15632, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R078.datum016 (mem078 Elkies28.K28R078.datum016 hm1) ⟨15633, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R078.datum017 (mem078 Elkies28.K28R078.datum017 hm2) ⟨15634, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136258

namespace Row136259
local instance : Fact (Nat.Prime 170413) := ⟨Elkies28.K28R078.datum019.prime⟩
noncomputable def split : SplitData 170413 where
  t0 := Elkies28.K28R078.datum019.translatedRoot
  t1 := Elkies28.K28R078.datum020.translatedRoot
  t2 := Elkies28.K28R078.datum021.translatedRoot
  exponent := Elkies28.K28R078.datum019.exponent
  root0 := Elkies28.K28R078.datum019.root
  root1 := Elkies28.K28R078.datum020.root
  root2 := Elkies28.K28R078.datum021.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136259)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15636, by decide⟩ ⟨15637, by decide⟩ ⟨15638, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136259) = [(15636, 2), (15637, 2), (15638, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum019 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum020 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum021 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R078.datum019 (mem078 Elkies28.K28R078.datum019 hm0) ⟨15636, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R078.datum020 (mem078 Elkies28.K28R078.datum020 hm1) ⟨15637, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R078.datum021 (mem078 Elkies28.K28R078.datum021 hm2) ⟨15638, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136259

namespace Row136260
local instance : Fact (Nat.Prime 170473) := ⟨Elkies28.K28R078.datum023.prime⟩
noncomputable def split : SplitData 170473 where
  t0 := Elkies28.K28R078.datum023.translatedRoot
  t1 := Elkies28.K28R078.datum024.translatedRoot
  t2 := Elkies28.K28R078.datum025.translatedRoot
  exponent := Elkies28.K28R078.datum023.exponent
  root0 := Elkies28.K28R078.datum023.root
  root1 := Elkies28.K28R078.datum024.root
  root2 := Elkies28.K28R078.datum025.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136260)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15640, by decide⟩ ⟨15641, by decide⟩ ⟨15642, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136260) = [(15640, 2), (15641, 2), (15642, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum023 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum024 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum025 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R078.datum023 (mem078 Elkies28.K28R078.datum023 hm0) ⟨15640, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R078.datum024 (mem078 Elkies28.K28R078.datum024 hm1) ⟨15641, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R078.datum025 (mem078 Elkies28.K28R078.datum025 hm2) ⟨15642, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136260

namespace Row136261
local instance : Fact (Nat.Prime 170503) := ⟨Elkies28.K28R078.datum028.prime⟩
noncomputable def split : SplitData 170503 where
  t0 := Elkies28.K28R078.datum028.translatedRoot
  t1 := Elkies28.K28R078.datum029.translatedRoot
  t2 := Elkies28.K28R078.datum030.translatedRoot
  exponent := Elkies28.K28R078.datum028.exponent
  root0 := Elkies28.K28R078.datum028.root
  root1 := Elkies28.K28R078.datum029.root
  root2 := Elkies28.K28R078.datum030.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136261)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15645, by decide⟩ ⟨15646, by decide⟩ ⟨15647, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136261) = [(15645, 2), (15646, 2), (15647, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum028 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum029 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum030 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R078.datum028 (mem078 Elkies28.K28R078.datum028 hm0) ⟨15645, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R078.datum029 (mem078 Elkies28.K28R078.datum029 hm1) ⟨15646, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R078.datum030 (mem078 Elkies28.K28R078.datum030 hm2) ⟨15647, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136261

namespace Row136262
local instance : Fact (Nat.Prime 170537) := ⟨Elkies28.K28R078.datum032.prime⟩
noncomputable def split : SplitData 170537 where
  t0 := Elkies28.K28R078.datum032.translatedRoot
  t1 := Elkies28.K28R078.datum033.translatedRoot
  t2 := Elkies28.K28R078.datum034.translatedRoot
  exponent := Elkies28.K28R078.datum032.exponent
  root0 := Elkies28.K28R078.datum032.root
  root1 := Elkies28.K28R078.datum033.root
  root2 := Elkies28.K28R078.datum034.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136262)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15649, by decide⟩ ⟨15650, by decide⟩ ⟨15651, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136262) = [(15649, 2), (15650, 2), (15651, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum032 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum033 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum034 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R078.datum032 (mem078 Elkies28.K28R078.datum032 hm0) ⟨15649, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R078.datum033 (mem078 Elkies28.K28R078.datum033 hm1) ⟨15650, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R078.datum034 (mem078 Elkies28.K28R078.datum034 hm2) ⟨15651, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136262

namespace Row136263
local instance : Fact (Nat.Prime 170539) := ⟨Elkies28.K28R078.datum035.prime⟩
noncomputable def split : SplitData 170539 where
  t0 := Elkies28.K28R078.datum035.translatedRoot
  t1 := Elkies28.K28R078.datum036.translatedRoot
  t2 := Elkies28.K28R078.datum037.translatedRoot
  exponent := Elkies28.K28R078.datum035.exponent
  root0 := Elkies28.K28R078.datum035.root
  root1 := Elkies28.K28R078.datum036.root
  root2 := Elkies28.K28R078.datum037.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136263)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15652, by decide⟩ ⟨15653, by decide⟩ ⟨15654, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136263) = [(15652, 2), (15653, 2), (15654, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum035 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum036 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum037 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R078.datum035 (mem078 Elkies28.K28R078.datum035 hm0) ⟨15652, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R078.datum036 (mem078 Elkies28.K28R078.datum036 hm1) ⟨15653, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R078.datum037 (mem078 Elkies28.K28R078.datum037 hm2) ⟨15654, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136263

namespace Row136264
local instance : Fact (Nat.Prime 170627) := ⟨Elkies28.K28R078.datum041.prime⟩
noncomputable def split : SplitData 170627 where
  t0 := Elkies28.K28R078.datum041.translatedRoot
  t1 := Elkies28.K28R078.datum042.translatedRoot
  t2 := Elkies28.K28R078.datum043.translatedRoot
  exponent := Elkies28.K28R078.datum041.exponent
  root0 := Elkies28.K28R078.datum041.root
  root1 := Elkies28.K28R078.datum042.root
  root2 := Elkies28.K28R078.datum043.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136264)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15658, by decide⟩ ⟨15659, by decide⟩ ⟨15660, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136264) = [(15658, 2), (15659, 2), (15660, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum041 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum042 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum043 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R078.datum041 (mem078 Elkies28.K28R078.datum041 hm0) ⟨15658, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R078.datum042 (mem078 Elkies28.K28R078.datum042 hm1) ⟨15659, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R078.datum043 (mem078 Elkies28.K28R078.datum043 hm2) ⟨15660, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136264

namespace Row136265
local instance : Fact (Nat.Prime 170669) := ⟨Elkies28.K28R078.datum046.prime⟩
noncomputable def split : SplitData 170669 where
  t0 := Elkies28.K28R078.datum046.translatedRoot
  t1 := Elkies28.K28R078.datum047.translatedRoot
  t2 := Elkies28.K28R078.datum048.translatedRoot
  exponent := Elkies28.K28R078.datum046.exponent
  root0 := Elkies28.K28R078.datum046.root
  root1 := Elkies28.K28R078.datum047.root
  root2 := Elkies28.K28R078.datum048.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136265)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15663, by decide⟩ ⟨15664, by decide⟩ ⟨15665, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136265) = [(15663, 2), (15664, 2), (15665, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum046 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum047 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum048 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R078.datum046 (mem078 Elkies28.K28R078.datum046 hm0) ⟨15663, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R078.datum047 (mem078 Elkies28.K28R078.datum047 hm1) ⟨15664, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R078.datum048 (mem078 Elkies28.K28R078.datum048 hm2) ⟨15665, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136265

namespace Row136266
local instance : Fact (Nat.Prime 170707) := ⟨Elkies28.K28R078.datum049.prime⟩
noncomputable def split : SplitData 170707 where
  t0 := Elkies28.K28R078.datum049.translatedRoot
  t1 := Elkies28.K28R078.datum050.translatedRoot
  t2 := Elkies28.K28R078.datum051.translatedRoot
  exponent := Elkies28.K28R078.datum049.exponent
  root0 := Elkies28.K28R078.datum049.root
  root1 := Elkies28.K28R078.datum050.root
  root2 := Elkies28.K28R078.datum051.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136266)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15666, by decide⟩ ⟨15667, by decide⟩ ⟨15668, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136266) = [(15666, 2), (15667, 2), (15668, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum049 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum050 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum051 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R078.datum049 (mem078 Elkies28.K28R078.datum049 hm0) ⟨15666, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R078.datum050 (mem078 Elkies28.K28R078.datum050 hm1) ⟨15667, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R078.datum051 (mem078 Elkies28.K28R078.datum051 hm2) ⟨15668, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136266

namespace Row136267
local instance : Fact (Nat.Prime 170749) := ⟨Elkies28.K28R078.datum053.prime⟩
noncomputable def split : SplitData 170749 where
  t0 := Elkies28.K28R078.datum053.translatedRoot
  t1 := Elkies28.K28R078.datum054.translatedRoot
  t2 := Elkies28.K28R078.datum055.translatedRoot
  exponent := Elkies28.K28R078.datum053.exponent
  root0 := Elkies28.K28R078.datum053.root
  root1 := Elkies28.K28R078.datum054.root
  root2 := Elkies28.K28R078.datum055.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136267)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15670, by decide⟩ ⟨15671, by decide⟩ ⟨15672, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136267) = [(15670, 2), (15671, 2), (15672, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum053 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum054 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum055 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R078.datum053 (mem078 Elkies28.K28R078.datum053 hm0) ⟨15670, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R078.datum054 (mem078 Elkies28.K28R078.datum054 hm1) ⟨15671, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R078.datum055 (mem078 Elkies28.K28R078.datum055 hm2) ⟨15672, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136267

namespace Row136268
local instance : Fact (Nat.Prime 171043) := ⟨Elkies28.K28R078.datum069.prime⟩
noncomputable def split : SplitData 171043 where
  t0 := Elkies28.K28R078.datum069.translatedRoot
  t1 := Elkies28.K28R078.datum070.translatedRoot
  t2 := Elkies28.K28R078.datum071.translatedRoot
  exponent := Elkies28.K28R078.datum069.exponent
  root0 := Elkies28.K28R078.datum069.root
  root1 := Elkies28.K28R078.datum070.root
  root2 := Elkies28.K28R078.datum071.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136268)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15686, by decide⟩ ⟨15687, by decide⟩ ⟨15688, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136268) = [(15686, 2), (15687, 2), (15688, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum069 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum070 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum071 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R078.datum069 (mem078 Elkies28.K28R078.datum069 hm0) ⟨15686, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R078.datum070 (mem078 Elkies28.K28R078.datum070 hm1) ⟨15687, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R078.datum071 (mem078 Elkies28.K28R078.datum071 hm2) ⟨15688, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136268

namespace Row136269
local instance : Fact (Nat.Prime 171167) := ⟨Elkies28.K28R078.datum078.prime⟩
noncomputable def split : SplitData 171167 where
  t0 := Elkies28.K28R078.datum078.translatedRoot
  t1 := Elkies28.K28R078.datum079.translatedRoot
  t2 := Elkies28.K28R078.datum080.translatedRoot
  exponent := Elkies28.K28R078.datum078.exponent
  root0 := Elkies28.K28R078.datum078.root
  root1 := Elkies28.K28R078.datum079.root
  root2 := Elkies28.K28R078.datum080.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136269)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15695, by decide⟩ ⟨15696, by decide⟩ ⟨15697, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136269) = [(15695, 2), (15696, 2), (15697, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum078 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum079 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum080 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R078.datum078 (mem078 Elkies28.K28R078.datum078 hm0) ⟨15695, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R078.datum079 (mem078 Elkies28.K28R078.datum079 hm1) ⟨15696, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R078.datum080 (mem078 Elkies28.K28R078.datum080 hm2) ⟨15697, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136269

namespace Row136270
local instance : Fact (Nat.Prime 171427) := ⟨Elkies28.K28R078.datum093.prime⟩
noncomputable def split : SplitData 171427 where
  t0 := Elkies28.K28R078.datum093.translatedRoot
  t1 := Elkies28.K28R078.datum094.translatedRoot
  t2 := Elkies28.K28R078.datum095.translatedRoot
  exponent := Elkies28.K28R078.datum093.exponent
  root0 := Elkies28.K28R078.datum093.root
  root1 := Elkies28.K28R078.datum094.root
  root2 := Elkies28.K28R078.datum095.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136270)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15710, by decide⟩ ⟨15711, by decide⟩ ⟨15712, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136270) = [(15710, 2), (15711, 2), (15712, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum093 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum094 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum095 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R078.datum093 (mem078 Elkies28.K28R078.datum093 hm0) ⟨15710, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R078.datum094 (mem078 Elkies28.K28R078.datum094 hm1) ⟨15711, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R078.datum095 (mem078 Elkies28.K28R078.datum095 hm2) ⟨15712, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136270

namespace Row136271
local instance : Fact (Nat.Prime 171529) := ⟨Elkies28.K28R078.datum101.prime⟩
noncomputable def split : SplitData 171529 where
  t0 := Elkies28.K28R078.datum101.translatedRoot
  t1 := Elkies28.K28R078.datum102.translatedRoot
  t2 := Elkies28.K28R078.datum103.translatedRoot
  exponent := Elkies28.K28R078.datum101.exponent
  root0 := Elkies28.K28R078.datum101.root
  root1 := Elkies28.K28R078.datum102.root
  root2 := Elkies28.K28R078.datum103.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136271)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15718, by decide⟩ ⟨15719, by decide⟩ ⟨15720, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136271) = [(15718, 2), (15719, 2), (15720, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum101 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum102 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum103 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R078.datum101 (mem078 Elkies28.K28R078.datum101 hm0) ⟨15718, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R078.datum102 (mem078 Elkies28.K28R078.datum102 hm1) ⟨15719, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R078.datum103 (mem078 Elkies28.K28R078.datum103 hm2) ⟨15720, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136271

namespace Row136272
local instance : Fact (Nat.Prime 171553) := ⟨Elkies28.K28R078.datum105.prime⟩
noncomputable def split : SplitData 171553 where
  t0 := Elkies28.K28R078.datum105.translatedRoot
  t1 := Elkies28.K28R078.datum106.translatedRoot
  t2 := Elkies28.K28R078.datum107.translatedRoot
  exponent := Elkies28.K28R078.datum105.exponent
  root0 := Elkies28.K28R078.datum105.root
  root1 := Elkies28.K28R078.datum106.root
  root2 := Elkies28.K28R078.datum107.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136272)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15722, by decide⟩ ⟨15723, by decide⟩ ⟨15724, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136272) = [(15722, 2), (15723, 2), (15724, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum105 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum106 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum107 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R078.datum105 (mem078 Elkies28.K28R078.datum105 hm0) ⟨15722, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R078.datum106 (mem078 Elkies28.K28R078.datum106 hm1) ⟨15723, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R078.datum107 (mem078 Elkies28.K28R078.datum107 hm2) ⟨15724, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136272

namespace Row136273
local instance : Fact (Nat.Prime 171571) := ⟨Elkies28.K28R078.datum108.prime⟩
noncomputable def split : SplitData 171571 where
  t0 := Elkies28.K28R078.datum108.translatedRoot
  t1 := Elkies28.K28R078.datum109.translatedRoot
  t2 := Elkies28.K28R078.datum110.translatedRoot
  exponent := Elkies28.K28R078.datum108.exponent
  root0 := Elkies28.K28R078.datum108.root
  root1 := Elkies28.K28R078.datum109.root
  root2 := Elkies28.K28R078.datum110.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136273)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15725, by decide⟩ ⟨15726, by decide⟩ ⟨15727, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136273) = [(15725, 2), (15726, 2), (15727, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum108 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum109 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum110 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R078.datum108 (mem078 Elkies28.K28R078.datum108 hm0) ⟨15725, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R078.datum109 (mem078 Elkies28.K28R078.datum109 hm1) ⟨15726, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R078.datum110 (mem078 Elkies28.K28R078.datum110 hm2) ⟨15727, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136273

namespace Row136274
local instance : Fact (Nat.Prime 171629) := ⟨Elkies28.K28R078.datum112.prime⟩
noncomputable def split : SplitData 171629 where
  t0 := Elkies28.K28R078.datum112.translatedRoot
  t1 := Elkies28.K28R078.datum113.translatedRoot
  t2 := Elkies28.K28R078.datum114.translatedRoot
  exponent := Elkies28.K28R078.datum112.exponent
  root0 := Elkies28.K28R078.datum112.root
  root1 := Elkies28.K28R078.datum113.root
  root2 := Elkies28.K28R078.datum114.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136274)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15729, by decide⟩ ⟨15730, by decide⟩ ⟨15731, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136274) = [(15729, 2), (15730, 2), (15731, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum112 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum113 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum114 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R078.datum112 (mem078 Elkies28.K28R078.datum112 hm0) ⟨15729, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R078.datum113 (mem078 Elkies28.K28R078.datum113 hm1) ⟨15730, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R078.datum114 (mem078 Elkies28.K28R078.datum114 hm2) ⟨15731, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136274

namespace Row136275
local instance : Fact (Nat.Prime 171719) := ⟨Elkies28.K28R078.datum119.prime⟩
noncomputable def split : SplitData 171719 where
  t0 := Elkies28.K28R078.datum119.translatedRoot
  t1 := Elkies28.K28R078.datum120.translatedRoot
  t2 := Elkies28.K28R078.datum121.translatedRoot
  exponent := Elkies28.K28R078.datum119.exponent
  root0 := Elkies28.K28R078.datum119.root
  root1 := Elkies28.K28R078.datum120.root
  root2 := Elkies28.K28R078.datum121.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136275)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15736, by decide⟩ ⟨15737, by decide⟩ ⟨15738, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136275) = [(15736, 2), (15737, 2), (15738, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum119 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum120 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum121 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R078.datum119 (mem078 Elkies28.K28R078.datum119 hm0) ⟨15736, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R078.datum120 (mem078 Elkies28.K28R078.datum120 hm1) ⟨15737, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R078.datum121 (mem078 Elkies28.K28R078.datum121 hm2) ⟨15738, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136275

namespace Row136276
local instance : Fact (Nat.Prime 171733) := ⟨Elkies28.K28R078.datum122.prime⟩
noncomputable def split : SplitData 171733 where
  t0 := Elkies28.K28R078.datum122.translatedRoot
  t1 := Elkies28.K28R078.datum123.translatedRoot
  t2 := Elkies28.K28R078.datum124.translatedRoot
  exponent := Elkies28.K28R078.datum122.exponent
  root0 := Elkies28.K28R078.datum122.root
  root1 := Elkies28.K28R078.datum123.root
  root2 := Elkies28.K28R078.datum124.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136276)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15739, by decide⟩ ⟨15740, by decide⟩ ⟨15741, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136276) = [(15739, 2), (15740, 2), (15741, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum122 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum123 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum124 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R078.datum122 (mem078 Elkies28.K28R078.datum122 hm0) ⟨15739, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R078.datum123 (mem078 Elkies28.K28R078.datum123 hm1) ⟨15740, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R078.datum124 (mem078 Elkies28.K28R078.datum124 hm2) ⟨15741, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136276

namespace Row136277
local instance : Fact (Nat.Prime 171881) := ⟨Elkies28.K28R078.datum133.prime⟩
noncomputable def split : SplitData 171881 where
  t0 := Elkies28.K28R078.datum133.translatedRoot
  t1 := Elkies28.K28R078.datum134.translatedRoot
  t2 := Elkies28.K28R078.datum135.translatedRoot
  exponent := Elkies28.K28R078.datum133.exponent
  root0 := Elkies28.K28R078.datum133.root
  root1 := Elkies28.K28R078.datum134.root
  root2 := Elkies28.K28R078.datum135.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136277)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15750, by decide⟩ ⟨15751, by decide⟩ ⟨15752, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136277) = [(15750, 2), (15751, 2), (15752, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum133 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum134 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum135 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R078.datum133 (mem078 Elkies28.K28R078.datum133 hm0) ⟨15750, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R078.datum134 (mem078 Elkies28.K28R078.datum134 hm1) ⟨15751, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R078.datum135 (mem078 Elkies28.K28R078.datum135 hm2) ⟨15752, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136277

namespace Row136278
local instance : Fact (Nat.Prime 172001) := ⟨Elkies28.K28R078.datum140.prime⟩
noncomputable def split : SplitData 172001 where
  t0 := Elkies28.K28R078.datum140.translatedRoot
  t1 := Elkies28.K28R078.datum141.translatedRoot
  t2 := Elkies28.K28R078.datum142.translatedRoot
  exponent := Elkies28.K28R078.datum140.exponent
  root0 := Elkies28.K28R078.datum140.root
  root1 := Elkies28.K28R078.datum141.root
  root2 := Elkies28.K28R078.datum142.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136278)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15757, by decide⟩ ⟨15758, by decide⟩ ⟨15759, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136278) = [(15757, 2), (15758, 2), (15759, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum140 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum141 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum142 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R078.datum140 (mem078 Elkies28.K28R078.datum140 hm0) ⟨15757, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R078.datum141 (mem078 Elkies28.K28R078.datum141 hm1) ⟨15758, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R078.datum142 (mem078 Elkies28.K28R078.datum142 hm2) ⟨15759, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136278

namespace Row136279
local instance : Fact (Nat.Prime 172009) := ⟨Elkies28.K28R078.datum143.prime⟩
noncomputable def split : SplitData 172009 where
  t0 := Elkies28.K28R078.datum143.translatedRoot
  t1 := Elkies28.K28R078.datum144.translatedRoot
  t2 := Elkies28.K28R078.datum145.translatedRoot
  exponent := Elkies28.K28R078.datum143.exponent
  root0 := Elkies28.K28R078.datum143.root
  root1 := Elkies28.K28R078.datum144.root
  root2 := Elkies28.K28R078.datum145.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136279)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15760, by decide⟩ ⟨15761, by decide⟩ ⟨15762, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136279) = [(15760, 2), (15761, 2), (15762, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum143 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum144 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum145 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R078.datum143 (mem078 Elkies28.K28R078.datum143 hm0) ⟨15760, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R078.datum144 (mem078 Elkies28.K28R078.datum144 hm1) ⟨15761, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R078.datum145 (mem078 Elkies28.K28R078.datum145 hm2) ⟨15762, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136279

namespace Row136280
local instance : Fact (Nat.Prime 172279) := ⟨Elkies28.K28R078.datum158.prime⟩
noncomputable def split : SplitData 172279 where
  t0 := Elkies28.K28R078.datum158.translatedRoot
  t1 := Elkies28.K28R078.datum159.translatedRoot
  t2 := Elkies28.K28R078.datum160.translatedRoot
  exponent := Elkies28.K28R078.datum158.exponent
  root0 := Elkies28.K28R078.datum158.root
  root1 := Elkies28.K28R078.datum159.root
  root2 := Elkies28.K28R078.datum160.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136280)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15775, by decide⟩ ⟨15776, by decide⟩ ⟨15777, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136280) = [(15775, 2), (15776, 2), (15777, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum158 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum159 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum160 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R078.datum158 (mem078 Elkies28.K28R078.datum158 hm0) ⟨15775, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R078.datum159 (mem078 Elkies28.K28R078.datum159 hm1) ⟨15776, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R078.datum160 (mem078 Elkies28.K28R078.datum160 hm2) ⟨15777, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136280

namespace Row136281
local instance : Fact (Nat.Prime 172307) := ⟨Elkies28.K28R078.datum161.prime⟩
noncomputable def split : SplitData 172307 where
  t0 := Elkies28.K28R078.datum161.translatedRoot
  t1 := Elkies28.K28R078.datum162.translatedRoot
  t2 := Elkies28.K28R078.datum163.translatedRoot
  exponent := Elkies28.K28R078.datum161.exponent
  root0 := Elkies28.K28R078.datum161.root
  root1 := Elkies28.K28R078.datum162.root
  root2 := Elkies28.K28R078.datum163.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136281)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15778, by decide⟩ ⟨15779, by decide⟩ ⟨15780, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136281) = [(15778, 2), (15779, 2), (15780, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum161 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum162 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum163 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R078.datum161 (mem078 Elkies28.K28R078.datum161 hm0) ⟨15778, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R078.datum162 (mem078 Elkies28.K28R078.datum162 hm1) ⟨15779, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R078.datum163 (mem078 Elkies28.K28R078.datum163 hm2) ⟨15780, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136281

namespace Row136282
local instance : Fact (Nat.Prime 172321) := ⟨Elkies28.K28R078.datum165.prime⟩
noncomputable def split : SplitData 172321 where
  t0 := Elkies28.K28R078.datum165.translatedRoot
  t1 := Elkies28.K28R078.datum166.translatedRoot
  t2 := Elkies28.K28R078.datum167.translatedRoot
  exponent := Elkies28.K28R078.datum165.exponent
  root0 := Elkies28.K28R078.datum165.root
  root1 := Elkies28.K28R078.datum166.root
  root2 := Elkies28.K28R078.datum167.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136282)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15782, by decide⟩ ⟨15783, by decide⟩ ⟨15784, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136282) = [(15782, 2), (15783, 2), (15784, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum165 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum166 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum167 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R078.datum165 (mem078 Elkies28.K28R078.datum165 hm0) ⟨15782, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R078.datum166 (mem078 Elkies28.K28R078.datum166 hm1) ⟨15783, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R078.datum167 (mem078 Elkies28.K28R078.datum167 hm2) ⟨15784, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136282

namespace Row136283
local instance : Fact (Nat.Prime 172331) := ⟨Elkies28.K28R078.datum168.prime⟩
noncomputable def split : SplitData 172331 where
  t0 := Elkies28.K28R078.datum168.translatedRoot
  t1 := Elkies28.K28R078.datum169.translatedRoot
  t2 := Elkies28.K28R078.datum170.translatedRoot
  exponent := Elkies28.K28R078.datum168.exponent
  root0 := Elkies28.K28R078.datum168.root
  root1 := Elkies28.K28R078.datum169.root
  root2 := Elkies28.K28R078.datum170.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136283)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15785, by decide⟩ ⟨15786, by decide⟩ ⟨15787, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136283) = [(15785, 2), (15786, 2), (15787, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum168 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum169 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum170 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R078.datum168 (mem078 Elkies28.K28R078.datum168 hm0) ⟨15785, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R078.datum169 (mem078 Elkies28.K28R078.datum169 hm1) ⟨15786, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R078.datum170 (mem078 Elkies28.K28R078.datum170 hm2) ⟨15787, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136283

namespace Row136284
local instance : Fact (Nat.Prime 172373) := ⟨Elkies28.K28R078.datum171.prime⟩
noncomputable def split : SplitData 172373 where
  t0 := Elkies28.K28R078.datum171.translatedRoot
  t1 := Elkies28.K28R078.datum172.translatedRoot
  t2 := Elkies28.K28R078.datum173.translatedRoot
  exponent := Elkies28.K28R078.datum171.exponent
  root0 := Elkies28.K28R078.datum171.root
  root1 := Elkies28.K28R078.datum172.root
  root2 := Elkies28.K28R078.datum173.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136284)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15788, by decide⟩ ⟨15789, by decide⟩ ⟨15790, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136284) = [(15788, 2), (15789, 2), (15790, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum171 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum172 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum173 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R078.datum171 (mem078 Elkies28.K28R078.datum171 hm0) ⟨15788, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R078.datum172 (mem078 Elkies28.K28R078.datum172 hm1) ⟨15789, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R078.datum173 (mem078 Elkies28.K28R078.datum173 hm2) ⟨15790, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136284

namespace Row136285
local instance : Fact (Nat.Prime 172411) := ⟨Elkies28.K28R078.datum175.prime⟩
noncomputable def split : SplitData 172411 where
  t0 := Elkies28.K28R078.datum175.translatedRoot
  t1 := Elkies28.K28R078.datum176.translatedRoot
  t2 := Elkies28.K28R078.datum177.translatedRoot
  exponent := Elkies28.K28R078.datum175.exponent
  root0 := Elkies28.K28R078.datum175.root
  root1 := Elkies28.K28R078.datum176.root
  root2 := Elkies28.K28R078.datum177.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136285)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15792, by decide⟩ ⟨15793, by decide⟩ ⟨15794, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136285) = [(15792, 2), (15793, 2), (15794, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum175 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum176 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum177 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R078.datum175 (mem078 Elkies28.K28R078.datum175 hm0) ⟨15792, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R078.datum176 (mem078 Elkies28.K28R078.datum176 hm1) ⟨15793, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R078.datum177 (mem078 Elkies28.K28R078.datum177 hm2) ⟨15794, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136285

namespace Row136286
local instance : Fact (Nat.Prime 172423) := ⟨Elkies28.K28R078.datum179.prime⟩
noncomputable def split : SplitData 172423 where
  t0 := Elkies28.K28R078.datum179.translatedRoot
  t1 := Elkies28.K28R078.datum180.translatedRoot
  t2 := Elkies28.K28R078.datum181.translatedRoot
  exponent := Elkies28.K28R078.datum179.exponent
  root0 := Elkies28.K28R078.datum179.root
  root1 := Elkies28.K28R078.datum180.root
  root2 := Elkies28.K28R078.datum181.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136286)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15796, by decide⟩ ⟨15797, by decide⟩ ⟨15798, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136286) = [(15796, 2), (15797, 2), (15798, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum179 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum180 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum181 ∈ Elkies28.K28C078.rawData := by simp [Elkies28.K28C078.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R078.datum179 (mem078 Elkies28.K28R078.datum179 hm0) ⟨15796, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R078.datum180 (mem078 Elkies28.K28R078.datum180 hm1) ⟨15797, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R078.datum181 (mem078 Elkies28.K28R078.datum181 hm2) ⟨15798, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136286

namespace Row136287
local instance : Fact (Nat.Prime 172517) := ⟨Elkies28.K28R078.datum186.prime⟩
noncomputable def split : SplitData 172517 where
  t0 := Elkies28.K28R078.datum186.translatedRoot
  t1 := Elkies28.K28R078.datum187.translatedRoot
  t2 := Elkies28.K28R078.datum188.translatedRoot
  exponent := Elkies28.K28R078.datum186.exponent
  root0 := Elkies28.K28R078.datum186.root
  root1 := Elkies28.K28R078.datum187.root
  root2 := Elkies28.K28R078.datum188.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136287)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15803, by decide⟩ ⟨15804, by decide⟩ ⟨15805, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136287) = [(15803, 2), (15804, 2), (15805, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum186 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum187 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum188 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R078.datum186 (mem079 Elkies28.K28R078.datum186 hm0) ⟨15803, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R078.datum187 (mem079 Elkies28.K28R078.datum187 hm1) ⟨15804, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R078.datum188 (mem079 Elkies28.K28R078.datum188 hm2) ⟨15805, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136287

namespace Row136288
local instance : Fact (Nat.Prime 172589) := ⟨Elkies28.K28R078.datum194.prime⟩
noncomputable def split : SplitData 172589 where
  t0 := Elkies28.K28R078.datum194.translatedRoot
  t1 := Elkies28.K28R078.datum195.translatedRoot
  t2 := Elkies28.K28R078.datum196.translatedRoot
  exponent := Elkies28.K28R078.datum194.exponent
  root0 := Elkies28.K28R078.datum194.root
  root1 := Elkies28.K28R078.datum195.root
  root2 := Elkies28.K28R078.datum196.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136288)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15811, by decide⟩ ⟨15812, by decide⟩ ⟨15813, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136288) = [(15811, 2), (15812, 2), (15813, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum194 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum195 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum196 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R078.datum194 (mem079 Elkies28.K28R078.datum194 hm0) ⟨15811, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R078.datum195 (mem079 Elkies28.K28R078.datum195 hm1) ⟨15812, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R078.datum196 (mem079 Elkies28.K28R078.datum196 hm2) ⟨15813, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136288

namespace Row136289
local instance : Fact (Nat.Prime 172619) := ⟨Elkies28.K28R078.datum199.prime⟩
noncomputable def split : SplitData 172619 where
  t0 := Elkies28.K28R078.datum199.translatedRoot
  t1 := Elkies28.K28R079.datum000.translatedRoot
  t2 := Elkies28.K28R079.datum001.translatedRoot
  exponent := Elkies28.K28R078.datum199.exponent
  root0 := Elkies28.K28R078.datum199.root
  root1 := Elkies28.K28R079.datum000.root
  root2 := Elkies28.K28R079.datum001.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136289)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15816, by decide⟩ ⟨15817, by decide⟩ ⟨15818, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136289) = [(15816, 2), (15817, 2), (15818, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum199 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum000 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum001 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R078.datum199 (mem079 Elkies28.K28R078.datum199 hm0) ⟨15816, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R079.datum000 (mem079 Elkies28.K28R079.datum000 hm1) ⟨15817, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R079.datum001 (mem079 Elkies28.K28R079.datum001 hm2) ⟨15818, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136289

namespace Row136290
local instance : Fact (Nat.Prime 172717) := ⟨Elkies28.K28R079.datum009.prime⟩
noncomputable def split : SplitData 172717 where
  t0 := Elkies28.K28R079.datum009.translatedRoot
  t1 := Elkies28.K28R079.datum010.translatedRoot
  t2 := Elkies28.K28R079.datum011.translatedRoot
  exponent := Elkies28.K28R079.datum009.exponent
  root0 := Elkies28.K28R079.datum009.root
  root1 := Elkies28.K28R079.datum010.root
  root2 := Elkies28.K28R079.datum011.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136290)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15826, by decide⟩ ⟨15827, by decide⟩ ⟨15828, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136290) = [(15826, 2), (15827, 2), (15828, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum009 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum010 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum011 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R079.datum009 (mem079 Elkies28.K28R079.datum009 hm0) ⟨15826, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R079.datum010 (mem079 Elkies28.K28R079.datum010 hm1) ⟨15827, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R079.datum011 (mem079 Elkies28.K28R079.datum011 hm2) ⟨15828, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136290

namespace Row136291
local instance : Fact (Nat.Prime 172759) := ⟨Elkies28.K28R079.datum014.prime⟩
noncomputable def split : SplitData 172759 where
  t0 := Elkies28.K28R079.datum014.translatedRoot
  t1 := Elkies28.K28R079.datum015.translatedRoot
  t2 := Elkies28.K28R079.datum016.translatedRoot
  exponent := Elkies28.K28R079.datum014.exponent
  root0 := Elkies28.K28R079.datum014.root
  root1 := Elkies28.K28R079.datum015.root
  root2 := Elkies28.K28R079.datum016.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136291)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15831, by decide⟩ ⟨15832, by decide⟩ ⟨15833, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136291) = [(15831, 2), (15832, 2), (15833, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum014 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum015 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum016 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R079.datum014 (mem079 Elkies28.K28R079.datum014 hm0) ⟨15831, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R079.datum015 (mem079 Elkies28.K28R079.datum015 hm1) ⟨15832, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R079.datum016 (mem079 Elkies28.K28R079.datum016 hm2) ⟨15833, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136291

namespace Row136292
local instance : Fact (Nat.Prime 172787) := ⟨Elkies28.K28R079.datum017.prime⟩
noncomputable def split : SplitData 172787 where
  t0 := Elkies28.K28R079.datum017.translatedRoot
  t1 := Elkies28.K28R079.datum018.translatedRoot
  t2 := Elkies28.K28R079.datum019.translatedRoot
  exponent := Elkies28.K28R079.datum017.exponent
  root0 := Elkies28.K28R079.datum017.root
  root1 := Elkies28.K28R079.datum018.root
  root2 := Elkies28.K28R079.datum019.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136292)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15834, by decide⟩ ⟨15835, by decide⟩ ⟨15836, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136292) = [(15834, 2), (15835, 2), (15836, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum017 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum018 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum019 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R079.datum017 (mem079 Elkies28.K28R079.datum017 hm0) ⟨15834, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R079.datum018 (mem079 Elkies28.K28R079.datum018 hm1) ⟨15835, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R079.datum019 (mem079 Elkies28.K28R079.datum019 hm2) ⟨15836, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136292

namespace Row136293
local instance : Fact (Nat.Prime 172829) := ⟨Elkies28.K28R079.datum021.prime⟩
noncomputable def split : SplitData 172829 where
  t0 := Elkies28.K28R079.datum021.translatedRoot
  t1 := Elkies28.K28R079.datum022.translatedRoot
  t2 := Elkies28.K28R079.datum023.translatedRoot
  exponent := Elkies28.K28R079.datum021.exponent
  root0 := Elkies28.K28R079.datum021.root
  root1 := Elkies28.K28R079.datum022.root
  root2 := Elkies28.K28R079.datum023.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136293)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15838, by decide⟩ ⟨15839, by decide⟩ ⟨15840, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136293) = [(15838, 2), (15839, 2), (15840, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum021 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum022 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum023 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R079.datum021 (mem079 Elkies28.K28R079.datum021 hm0) ⟨15838, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R079.datum022 (mem079 Elkies28.K28R079.datum022 hm1) ⟨15839, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R079.datum023 (mem079 Elkies28.K28R079.datum023 hm2) ⟨15840, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136293

namespace Row136294
local instance : Fact (Nat.Prime 172969) := ⟨Elkies28.K28R079.datum031.prime⟩
noncomputable def split : SplitData 172969 where
  t0 := Elkies28.K28R079.datum031.translatedRoot
  t1 := Elkies28.K28R079.datum032.translatedRoot
  t2 := Elkies28.K28R079.datum033.translatedRoot
  exponent := Elkies28.K28R079.datum031.exponent
  root0 := Elkies28.K28R079.datum031.root
  root1 := Elkies28.K28R079.datum032.root
  root2 := Elkies28.K28R079.datum033.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136294)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15848, by decide⟩ ⟨15849, by decide⟩ ⟨15850, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136294) = [(15848, 2), (15849, 2), (15850, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum031 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum032 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum033 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R079.datum031 (mem079 Elkies28.K28R079.datum031 hm0) ⟨15848, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R079.datum032 (mem079 Elkies28.K28R079.datum032 hm1) ⟨15849, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R079.datum033 (mem079 Elkies28.K28R079.datum033 hm2) ⟨15850, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136294

namespace Row136295
local instance : Fact (Nat.Prime 172993) := ⟨Elkies28.K28R079.datum035.prime⟩
noncomputable def split : SplitData 172993 where
  t0 := Elkies28.K28R079.datum035.translatedRoot
  t1 := Elkies28.K28R079.datum036.translatedRoot
  t2 := Elkies28.K28R079.datum037.translatedRoot
  exponent := Elkies28.K28R079.datum035.exponent
  root0 := Elkies28.K28R079.datum035.root
  root1 := Elkies28.K28R079.datum036.root
  root2 := Elkies28.K28R079.datum037.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136295)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15852, by decide⟩ ⟨15853, by decide⟩ ⟨15854, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136295) = [(15852, 2), (15853, 2), (15854, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum035 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum036 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum037 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R079.datum035 (mem079 Elkies28.K28R079.datum035 hm0) ⟨15852, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R079.datum036 (mem079 Elkies28.K28R079.datum036 hm1) ⟨15853, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R079.datum037 (mem079 Elkies28.K28R079.datum037 hm2) ⟨15854, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136295

namespace Row136296
local instance : Fact (Nat.Prime 173023) := ⟨Elkies28.K28R079.datum040.prime⟩
noncomputable def split : SplitData 173023 where
  t0 := Elkies28.K28R079.datum040.translatedRoot
  t1 := Elkies28.K28R079.datum041.translatedRoot
  t2 := Elkies28.K28R079.datum042.translatedRoot
  exponent := Elkies28.K28R079.datum040.exponent
  root0 := Elkies28.K28R079.datum040.root
  root1 := Elkies28.K28R079.datum041.root
  root2 := Elkies28.K28R079.datum042.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136296)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15857, by decide⟩ ⟨15858, by decide⟩ ⟨15859, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136296) = [(15857, 2), (15858, 2), (15859, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum040 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum041 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum042 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R079.datum040 (mem079 Elkies28.K28R079.datum040 hm0) ⟨15857, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R079.datum041 (mem079 Elkies28.K28R079.datum041 hm1) ⟨15858, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R079.datum042 (mem079 Elkies28.K28R079.datum042 hm2) ⟨15859, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136296

namespace Row136297
local instance : Fact (Nat.Prime 173081) := ⟨Elkies28.K28R079.datum046.prime⟩
noncomputable def split : SplitData 173081 where
  t0 := Elkies28.K28R079.datum046.translatedRoot
  t1 := Elkies28.K28R079.datum047.translatedRoot
  t2 := Elkies28.K28R079.datum048.translatedRoot
  exponent := Elkies28.K28R079.datum046.exponent
  root0 := Elkies28.K28R079.datum046.root
  root1 := Elkies28.K28R079.datum047.root
  root2 := Elkies28.K28R079.datum048.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136297)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15863, by decide⟩ ⟨15864, by decide⟩ ⟨15865, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136297) = [(15863, 2), (15864, 2), (15865, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum046 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum047 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum048 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R079.datum046 (mem079 Elkies28.K28R079.datum046 hm0) ⟨15863, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R079.datum047 (mem079 Elkies28.K28R079.datum047 hm1) ⟨15864, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R079.datum048 (mem079 Elkies28.K28R079.datum048 hm2) ⟨15865, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136297

namespace Row136298
local instance : Fact (Nat.Prime 173099) := ⟨Elkies28.K28R079.datum049.prime⟩
noncomputable def split : SplitData 173099 where
  t0 := Elkies28.K28R079.datum049.translatedRoot
  t1 := Elkies28.K28R079.datum050.translatedRoot
  t2 := Elkies28.K28R079.datum051.translatedRoot
  exponent := Elkies28.K28R079.datum049.exponent
  root0 := Elkies28.K28R079.datum049.root
  root1 := Elkies28.K28R079.datum050.root
  root2 := Elkies28.K28R079.datum051.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136298)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15866, by decide⟩ ⟨15867, by decide⟩ ⟨15868, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136298) = [(15866, 2), (15867, 2), (15868, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum049 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum050 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum051 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R079.datum049 (mem079 Elkies28.K28R079.datum049 hm0) ⟨15866, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R079.datum050 (mem079 Elkies28.K28R079.datum050 hm1) ⟨15867, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R079.datum051 (mem079 Elkies28.K28R079.datum051 hm2) ⟨15868, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136298

namespace Row136299
local instance : Fact (Nat.Prime 173141) := ⟨Elkies28.K28R079.datum053.prime⟩
noncomputable def split : SplitData 173141 where
  t0 := Elkies28.K28R079.datum053.translatedRoot
  t1 := Elkies28.K28R079.datum054.translatedRoot
  t2 := Elkies28.K28R079.datum055.translatedRoot
  exponent := Elkies28.K28R079.datum053.exponent
  root0 := Elkies28.K28R079.datum053.root
  root1 := Elkies28.K28R079.datum054.root
  root2 := Elkies28.K28R079.datum055.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136299)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15870, by decide⟩ ⟨15871, by decide⟩ ⟨15872, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136299) = [(15870, 2), (15871, 2), (15872, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum053 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum054 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum055 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R079.datum053 (mem079 Elkies28.K28R079.datum053 hm0) ⟨15870, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R079.datum054 (mem079 Elkies28.K28R079.datum054 hm1) ⟨15871, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R079.datum055 (mem079 Elkies28.K28R079.datum055 hm2) ⟨15872, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136299

namespace Row136300
local instance : Fact (Nat.Prime 173149) := ⟨Elkies28.K28R079.datum056.prime⟩
noncomputable def split : SplitData 173149 where
  t0 := Elkies28.K28R079.datum056.translatedRoot
  t1 := Elkies28.K28R079.datum057.translatedRoot
  t2 := Elkies28.K28R079.datum058.translatedRoot
  exponent := Elkies28.K28R079.datum056.exponent
  root0 := Elkies28.K28R079.datum056.root
  root1 := Elkies28.K28R079.datum057.root
  root2 := Elkies28.K28R079.datum058.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136300)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15873, by decide⟩ ⟨15874, by decide⟩ ⟨15875, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136300) = [(15873, 2), (15874, 2), (15875, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum056 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum057 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum058 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R079.datum056 (mem079 Elkies28.K28R079.datum056 hm0) ⟨15873, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R079.datum057 (mem079 Elkies28.K28R079.datum057 hm1) ⟨15874, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R079.datum058 (mem079 Elkies28.K28R079.datum058 hm2) ⟨15875, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136300

namespace Row136301
local instance : Fact (Nat.Prime 173207) := ⟨Elkies28.K28R079.datum062.prime⟩
noncomputable def split : SplitData 173207 where
  t0 := Elkies28.K28R079.datum062.translatedRoot
  t1 := Elkies28.K28R079.datum063.translatedRoot
  t2 := Elkies28.K28R079.datum064.translatedRoot
  exponent := Elkies28.K28R079.datum062.exponent
  root0 := Elkies28.K28R079.datum062.root
  root1 := Elkies28.K28R079.datum063.root
  root2 := Elkies28.K28R079.datum064.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136301)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15879, by decide⟩ ⟨15880, by decide⟩ ⟨15881, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136301) = [(15879, 2), (15880, 2), (15881, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum062 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum063 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum064 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R079.datum062 (mem079 Elkies28.K28R079.datum062 hm0) ⟨15879, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R079.datum063 (mem079 Elkies28.K28R079.datum063 hm1) ⟨15880, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R079.datum064 (mem079 Elkies28.K28R079.datum064 hm2) ⟨15881, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136301

namespace Row136302
local instance : Fact (Nat.Prime 173263) := ⟨Elkies28.K28R079.datum067.prime⟩
noncomputable def split : SplitData 173263 where
  t0 := Elkies28.K28R079.datum067.translatedRoot
  t1 := Elkies28.K28R079.datum068.translatedRoot
  t2 := Elkies28.K28R079.datum069.translatedRoot
  exponent := Elkies28.K28R079.datum067.exponent
  root0 := Elkies28.K28R079.datum067.root
  root1 := Elkies28.K28R079.datum068.root
  root2 := Elkies28.K28R079.datum069.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136302)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15884, by decide⟩ ⟨15885, by decide⟩ ⟨15886, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136302) = [(15884, 2), (15885, 2), (15886, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum067 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum068 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum069 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R079.datum067 (mem079 Elkies28.K28R079.datum067 hm0) ⟨15884, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R079.datum068 (mem079 Elkies28.K28R079.datum068 hm1) ⟨15885, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R079.datum069 (mem079 Elkies28.K28R079.datum069 hm2) ⟨15886, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136302

namespace Row136303
local instance : Fact (Nat.Prime 173429) := ⟨Elkies28.K28R079.datum074.prime⟩
noncomputable def split : SplitData 173429 where
  t0 := Elkies28.K28R079.datum074.translatedRoot
  t1 := Elkies28.K28R079.datum075.translatedRoot
  t2 := Elkies28.K28R079.datum076.translatedRoot
  exponent := Elkies28.K28R079.datum074.exponent
  root0 := Elkies28.K28R079.datum074.root
  root1 := Elkies28.K28R079.datum075.root
  root2 := Elkies28.K28R079.datum076.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136303)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15891, by decide⟩ ⟨15892, by decide⟩ ⟨15893, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136303) = [(15891, 2), (15892, 2), (15893, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum074 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum075 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum076 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R079.datum074 (mem079 Elkies28.K28R079.datum074 hm0) ⟨15891, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R079.datum075 (mem079 Elkies28.K28R079.datum075 hm1) ⟨15892, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R079.datum076 (mem079 Elkies28.K28R079.datum076 hm2) ⟨15893, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136303

namespace Row136304
local instance : Fact (Nat.Prime 173473) := ⟨Elkies28.K28R079.datum078.prime⟩
noncomputable def split : SplitData 173473 where
  t0 := Elkies28.K28R079.datum078.translatedRoot
  t1 := Elkies28.K28R079.datum079.translatedRoot
  t2 := Elkies28.K28R079.datum080.translatedRoot
  exponent := Elkies28.K28R079.datum078.exponent
  root0 := Elkies28.K28R079.datum078.root
  root1 := Elkies28.K28R079.datum079.root
  root2 := Elkies28.K28R079.datum080.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136304)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15895, by decide⟩ ⟨15896, by decide⟩ ⟨15897, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136304) = [(15895, 2), (15896, 2), (15897, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum078 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum079 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum080 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R079.datum078 (mem079 Elkies28.K28R079.datum078 hm0) ⟨15895, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R079.datum079 (mem079 Elkies28.K28R079.datum079 hm1) ⟨15896, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R079.datum080 (mem079 Elkies28.K28R079.datum080 hm2) ⟨15897, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136304

namespace Row136305
local instance : Fact (Nat.Prime 173531) := ⟨Elkies28.K28R079.datum084.prime⟩
noncomputable def split : SplitData 173531 where
  t0 := Elkies28.K28R079.datum084.translatedRoot
  t1 := Elkies28.K28R079.datum085.translatedRoot
  t2 := Elkies28.K28R079.datum086.translatedRoot
  exponent := Elkies28.K28R079.datum084.exponent
  root0 := Elkies28.K28R079.datum084.root
  root1 := Elkies28.K28R079.datum085.root
  root2 := Elkies28.K28R079.datum086.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136305)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15901, by decide⟩ ⟨15902, by decide⟩ ⟨15903, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136305) = [(15901, 2), (15902, 2), (15903, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum084 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum085 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum086 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R079.datum084 (mem079 Elkies28.K28R079.datum084 hm0) ⟨15901, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R079.datum085 (mem079 Elkies28.K28R079.datum085 hm1) ⟨15902, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R079.datum086 (mem079 Elkies28.K28R079.datum086 hm2) ⟨15903, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136305

namespace Row136306
local instance : Fact (Nat.Prime 173561) := ⟨Elkies28.K28R079.datum090.prime⟩
noncomputable def split : SplitData 173561 where
  t0 := Elkies28.K28R079.datum090.translatedRoot
  t1 := Elkies28.K28R079.datum091.translatedRoot
  t2 := Elkies28.K28R079.datum092.translatedRoot
  exponent := Elkies28.K28R079.datum090.exponent
  root0 := Elkies28.K28R079.datum090.root
  root1 := Elkies28.K28R079.datum091.root
  root2 := Elkies28.K28R079.datum092.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136306)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15907, by decide⟩ ⟨15908, by decide⟩ ⟨15909, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136306) = [(15907, 2), (15908, 2), (15909, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum090 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum091 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum092 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R079.datum090 (mem079 Elkies28.K28R079.datum090 hm0) ⟨15907, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R079.datum091 (mem079 Elkies28.K28R079.datum091 hm1) ⟨15908, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R079.datum092 (mem079 Elkies28.K28R079.datum092 hm2) ⟨15909, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136306

namespace Row136307
local instance : Fact (Nat.Prime 173573) := ⟨Elkies28.K28R079.datum093.prime⟩
noncomputable def split : SplitData 173573 where
  t0 := Elkies28.K28R079.datum093.translatedRoot
  t1 := Elkies28.K28R079.datum094.translatedRoot
  t2 := Elkies28.K28R079.datum095.translatedRoot
  exponent := Elkies28.K28R079.datum093.exponent
  root0 := Elkies28.K28R079.datum093.root
  root1 := Elkies28.K28R079.datum094.root
  root2 := Elkies28.K28R079.datum095.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136307)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15910, by decide⟩ ⟨15911, by decide⟩ ⟨15912, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136307) = [(15910, 2), (15911, 2), (15912, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum093 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum094 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum095 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R079.datum093 (mem079 Elkies28.K28R079.datum093 hm0) ⟨15910, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R079.datum094 (mem079 Elkies28.K28R079.datum094 hm1) ⟨15911, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R079.datum095 (mem079 Elkies28.K28R079.datum095 hm2) ⟨15912, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136307

namespace Row136308
local instance : Fact (Nat.Prime 173687) := ⟨Elkies28.K28R079.datum101.prime⟩
noncomputable def split : SplitData 173687 where
  t0 := Elkies28.K28R079.datum101.translatedRoot
  t1 := Elkies28.K28R079.datum102.translatedRoot
  t2 := Elkies28.K28R079.datum103.translatedRoot
  exponent := Elkies28.K28R079.datum101.exponent
  root0 := Elkies28.K28R079.datum101.root
  root1 := Elkies28.K28R079.datum102.root
  root2 := Elkies28.K28R079.datum103.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136308)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15918, by decide⟩ ⟨15919, by decide⟩ ⟨15920, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136308) = [(15918, 2), (15919, 2), (15920, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum101 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum102 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum103 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R079.datum101 (mem079 Elkies28.K28R079.datum101 hm0) ⟨15918, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R079.datum102 (mem079 Elkies28.K28R079.datum102 hm1) ⟨15919, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R079.datum103 (mem079 Elkies28.K28R079.datum103 hm2) ⟨15920, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136308

namespace Row136309
local instance : Fact (Nat.Prime 173807) := ⟨Elkies28.K28R079.datum109.prime⟩
noncomputable def split : SplitData 173807 where
  t0 := Elkies28.K28R079.datum109.translatedRoot
  t1 := Elkies28.K28R079.datum110.translatedRoot
  t2 := Elkies28.K28R079.datum111.translatedRoot
  exponent := Elkies28.K28R079.datum109.exponent
  root0 := Elkies28.K28R079.datum109.root
  root1 := Elkies28.K28R079.datum110.root
  root2 := Elkies28.K28R079.datum111.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136309)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15926, by decide⟩ ⟨15927, by decide⟩ ⟨15928, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136309) = [(15926, 2), (15927, 2), (15928, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum109 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum110 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum111 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R079.datum109 (mem079 Elkies28.K28R079.datum109 hm0) ⟨15926, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R079.datum110 (mem079 Elkies28.K28R079.datum110 hm1) ⟨15927, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R079.datum111 (mem079 Elkies28.K28R079.datum111 hm2) ⟨15928, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136309

namespace Row136310
local instance : Fact (Nat.Prime 174061) := ⟨Elkies28.K28R079.datum125.prime⟩
noncomputable def split : SplitData 174061 where
  t0 := Elkies28.K28R079.datum125.translatedRoot
  t1 := Elkies28.K28R079.datum126.translatedRoot
  t2 := Elkies28.K28R079.datum127.translatedRoot
  exponent := Elkies28.K28R079.datum125.exponent
  root0 := Elkies28.K28R079.datum125.root
  root1 := Elkies28.K28R079.datum126.root
  root2 := Elkies28.K28R079.datum127.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136310)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15942, by decide⟩ ⟨15943, by decide⟩ ⟨15944, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136310) = [(15942, 2), (15943, 2), (15944, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum125 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum126 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum127 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R079.datum125 (mem079 Elkies28.K28R079.datum125 hm0) ⟨15942, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R079.datum126 (mem079 Elkies28.K28R079.datum126 hm1) ⟨15943, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R079.datum127 (mem079 Elkies28.K28R079.datum127 hm2) ⟨15944, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136310

namespace Row136311
local instance : Fact (Nat.Prime 174077) := ⟨Elkies28.K28R079.datum129.prime⟩
noncomputable def split : SplitData 174077 where
  t0 := Elkies28.K28R079.datum129.translatedRoot
  t1 := Elkies28.K28R079.datum130.translatedRoot
  t2 := Elkies28.K28R079.datum131.translatedRoot
  exponent := Elkies28.K28R079.datum129.exponent
  root0 := Elkies28.K28R079.datum129.root
  root1 := Elkies28.K28R079.datum130.root
  root2 := Elkies28.K28R079.datum131.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136311)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15946, by decide⟩ ⟨15947, by decide⟩ ⟨15948, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136311) = [(15946, 2), (15947, 2), (15948, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum129 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum130 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum131 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R079.datum129 (mem079 Elkies28.K28R079.datum129 hm0) ⟨15946, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R079.datum130 (mem079 Elkies28.K28R079.datum130 hm1) ⟨15947, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R079.datum131 (mem079 Elkies28.K28R079.datum131 hm2) ⟨15948, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136311

namespace Row136312
local instance : Fact (Nat.Prime 174241) := ⟨Elkies28.K28R079.datum139.prime⟩
noncomputable def split : SplitData 174241 where
  t0 := Elkies28.K28R079.datum139.translatedRoot
  t1 := Elkies28.K28R079.datum140.translatedRoot
  t2 := Elkies28.K28R079.datum141.translatedRoot
  exponent := Elkies28.K28R079.datum139.exponent
  root0 := Elkies28.K28R079.datum139.root
  root1 := Elkies28.K28R079.datum140.root
  root2 := Elkies28.K28R079.datum141.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136312)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15956, by decide⟩ ⟨15957, by decide⟩ ⟨15958, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136312) = [(15956, 2), (15957, 2), (15958, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum139 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum140 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum141 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R079.datum139 (mem079 Elkies28.K28R079.datum139 hm0) ⟨15956, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R079.datum140 (mem079 Elkies28.K28R079.datum140 hm1) ⟨15957, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R079.datum141 (mem079 Elkies28.K28R079.datum141 hm2) ⟨15958, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136312

namespace Row136313
local instance : Fact (Nat.Prime 174289) := ⟨Elkies28.K28R079.datum145.prime⟩
noncomputable def split : SplitData 174289 where
  t0 := Elkies28.K28R079.datum145.translatedRoot
  t1 := Elkies28.K28R079.datum146.translatedRoot
  t2 := Elkies28.K28R079.datum147.translatedRoot
  exponent := Elkies28.K28R079.datum145.exponent
  root0 := Elkies28.K28R079.datum145.root
  root1 := Elkies28.K28R079.datum146.root
  root2 := Elkies28.K28R079.datum147.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136313)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15962, by decide⟩ ⟨15963, by decide⟩ ⟨15964, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136313) = [(15962, 2), (15963, 2), (15964, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum145 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum146 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum147 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R079.datum145 (mem079 Elkies28.K28R079.datum145 hm0) ⟨15962, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R079.datum146 (mem079 Elkies28.K28R079.datum146 hm1) ⟨15963, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R079.datum147 (mem079 Elkies28.K28R079.datum147 hm2) ⟨15964, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136313

namespace Row136314
local instance : Fact (Nat.Prime 174481) := ⟨Elkies28.K28R079.datum160.prime⟩
noncomputable def split : SplitData 174481 where
  t0 := Elkies28.K28R079.datum160.translatedRoot
  t1 := Elkies28.K28R079.datum161.translatedRoot
  t2 := Elkies28.K28R079.datum162.translatedRoot
  exponent := Elkies28.K28R079.datum160.exponent
  root0 := Elkies28.K28R079.datum160.root
  root1 := Elkies28.K28R079.datum161.root
  root2 := Elkies28.K28R079.datum162.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136314)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15977, by decide⟩ ⟨15978, by decide⟩ ⟨15979, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136314) = [(15977, 2), (15978, 2), (15979, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum160 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum161 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum162 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R079.datum160 (mem079 Elkies28.K28R079.datum160 hm0) ⟨15977, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R079.datum161 (mem079 Elkies28.K28R079.datum161 hm1) ⟨15978, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R079.datum162 (mem079 Elkies28.K28R079.datum162 hm2) ⟨15979, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136314

namespace Row136315
local instance : Fact (Nat.Prime 174491) := ⟨Elkies28.K28R079.datum163.prime⟩
noncomputable def split : SplitData 174491 where
  t0 := Elkies28.K28R079.datum163.translatedRoot
  t1 := Elkies28.K28R079.datum164.translatedRoot
  t2 := Elkies28.K28R079.datum165.translatedRoot
  exponent := Elkies28.K28R079.datum163.exponent
  root0 := Elkies28.K28R079.datum163.root
  root1 := Elkies28.K28R079.datum164.root
  root2 := Elkies28.K28R079.datum165.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136315)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15980, by decide⟩ ⟨15981, by decide⟩ ⟨15982, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136315) = [(15980, 2), (15981, 2), (15982, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum163 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum164 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum165 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R079.datum163 (mem079 Elkies28.K28R079.datum163 hm0) ⟨15980, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R079.datum164 (mem079 Elkies28.K28R079.datum164 hm1) ⟨15981, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R079.datum165 (mem079 Elkies28.K28R079.datum165 hm2) ⟨15982, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136315

namespace Row136316
local instance : Fact (Nat.Prime 174533) := ⟨Elkies28.K28R079.datum166.prime⟩
noncomputable def split : SplitData 174533 where
  t0 := Elkies28.K28R079.datum166.translatedRoot
  t1 := Elkies28.K28R079.datum167.translatedRoot
  t2 := Elkies28.K28R079.datum168.translatedRoot
  exponent := Elkies28.K28R079.datum166.exponent
  root0 := Elkies28.K28R079.datum166.root
  root1 := Elkies28.K28R079.datum167.root
  root2 := Elkies28.K28R079.datum168.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136316)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15983, by decide⟩ ⟨15984, by decide⟩ ⟨15985, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136316) = [(15983, 2), (15984, 2), (15985, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum166 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum167 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum168 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R079.datum166 (mem079 Elkies28.K28R079.datum166 hm0) ⟨15983, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R079.datum167 (mem079 Elkies28.K28R079.datum167 hm1) ⟨15984, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R079.datum168 (mem079 Elkies28.K28R079.datum168 hm2) ⟨15985, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136316

namespace Row136317
local instance : Fact (Nat.Prime 174583) := ⟨Elkies28.K28R079.datum170.prime⟩
noncomputable def split : SplitData 174583 where
  t0 := Elkies28.K28R079.datum170.translatedRoot
  t1 := Elkies28.K28R079.datum171.translatedRoot
  t2 := Elkies28.K28R079.datum172.translatedRoot
  exponent := Elkies28.K28R079.datum170.exponent
  root0 := Elkies28.K28R079.datum170.root
  root1 := Elkies28.K28R079.datum171.root
  root2 := Elkies28.K28R079.datum172.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136317)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15987, by decide⟩ ⟨15988, by decide⟩ ⟨15989, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136317) = [(15987, 2), (15988, 2), (15989, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum170 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum171 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum172 ∈ Elkies28.K28C079.rawData := by simp [Elkies28.K28C079.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R079.datum170 (mem079 Elkies28.K28R079.datum170 hm0) ⟨15987, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R079.datum171 (mem079 Elkies28.K28R079.datum171 hm1) ⟨15988, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R079.datum172 (mem079 Elkies28.K28R079.datum172 hm2) ⟨15989, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136317

namespace Row136318
local instance : Fact (Nat.Prime 174749) := ⟨Elkies28.K28R079.datum184.prime⟩
noncomputable def split : SplitData 174749 where
  t0 := Elkies28.K28R079.datum184.translatedRoot
  t1 := Elkies28.K28R079.datum185.translatedRoot
  t2 := Elkies28.K28R079.datum186.translatedRoot
  exponent := Elkies28.K28R079.datum184.exponent
  root0 := Elkies28.K28R079.datum184.root
  root1 := Elkies28.K28R079.datum185.root
  root2 := Elkies28.K28R079.datum186.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136318)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16001, by decide⟩ ⟨16002, by decide⟩ ⟨16003, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136318) = [(16001, 2), (16002, 2), (16003, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum184 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum185 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum186 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R079.datum184 (mem080 Elkies28.K28R079.datum184 hm0) ⟨16001, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R079.datum185 (mem080 Elkies28.K28R079.datum185 hm1) ⟨16002, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R079.datum186 (mem080 Elkies28.K28R079.datum186 hm2) ⟨16003, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136318

namespace Row136319
local instance : Fact (Nat.Prime 174859) := ⟨Elkies28.K28R079.datum191.prime⟩
noncomputable def split : SplitData 174859 where
  t0 := Elkies28.K28R079.datum191.translatedRoot
  t1 := Elkies28.K28R079.datum192.translatedRoot
  t2 := Elkies28.K28R079.datum193.translatedRoot
  exponent := Elkies28.K28R079.datum191.exponent
  root0 := Elkies28.K28R079.datum191.root
  root1 := Elkies28.K28R079.datum192.root
  root2 := Elkies28.K28R079.datum193.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136319)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16008, by decide⟩ ⟨16009, by decide⟩ ⟨16010, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136319) = [(16008, 2), (16009, 2), (16010, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum191 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum192 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum193 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R079.datum191 (mem080 Elkies28.K28R079.datum191 hm0) ⟨16008, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R079.datum192 (mem080 Elkies28.K28R079.datum192 hm1) ⟨16009, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R079.datum193 (mem080 Elkies28.K28R079.datum193 hm2) ⟨16010, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136319

namespace Row136320
local instance : Fact (Nat.Prime 174877) := ⟨Elkies28.K28R079.datum194.prime⟩
noncomputable def split : SplitData 174877 where
  t0 := Elkies28.K28R079.datum194.translatedRoot
  t1 := Elkies28.K28R079.datum195.translatedRoot
  t2 := Elkies28.K28R079.datum196.translatedRoot
  exponent := Elkies28.K28R079.datum194.exponent
  root0 := Elkies28.K28R079.datum194.root
  root1 := Elkies28.K28R079.datum195.root
  root2 := Elkies28.K28R079.datum196.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136320)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16011, by decide⟩ ⟨16012, by decide⟩ ⟨16013, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136320) = [(16011, 2), (16012, 2), (16013, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum194 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum195 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum196 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R079.datum194 (mem080 Elkies28.K28R079.datum194 hm0) ⟨16011, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R079.datum195 (mem080 Elkies28.K28R079.datum195 hm1) ⟨16012, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R079.datum196 (mem080 Elkies28.K28R079.datum196 hm2) ⟨16013, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136320

namespace Row136321
local instance : Fact (Nat.Prime 174943) := ⟨Elkies28.K28R080.datum000.prime⟩
noncomputable def split : SplitData 174943 where
  t0 := Elkies28.K28R080.datum000.translatedRoot
  t1 := Elkies28.K28R080.datum001.translatedRoot
  t2 := Elkies28.K28R080.datum002.translatedRoot
  exponent := Elkies28.K28R080.datum000.exponent
  root0 := Elkies28.K28R080.datum000.root
  root1 := Elkies28.K28R080.datum001.root
  root2 := Elkies28.K28R080.datum002.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136321)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16017, by decide⟩ ⟨16018, by decide⟩ ⟨16019, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136321) = [(16017, 2), (16018, 2), (16019, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum000 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum001 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum002 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R080.datum000 (mem080 Elkies28.K28R080.datum000 hm0) ⟨16017, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R080.datum001 (mem080 Elkies28.K28R080.datum001 hm1) ⟨16018, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R080.datum002 (mem080 Elkies28.K28R080.datum002 hm2) ⟨16019, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136321

namespace Row136322
local instance : Fact (Nat.Prime 174989) := ⟨Elkies28.K28R080.datum003.prime⟩
noncomputable def split : SplitData 174989 where
  t0 := Elkies28.K28R080.datum003.translatedRoot
  t1 := Elkies28.K28R080.datum004.translatedRoot
  t2 := Elkies28.K28R080.datum005.translatedRoot
  exponent := Elkies28.K28R080.datum003.exponent
  root0 := Elkies28.K28R080.datum003.root
  root1 := Elkies28.K28R080.datum004.root
  root2 := Elkies28.K28R080.datum005.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136322)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16020, by decide⟩ ⟨16021, by decide⟩ ⟨16022, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136322) = [(16020, 2), (16021, 2), (16022, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum003 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum004 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum005 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R080.datum003 (mem080 Elkies28.K28R080.datum003 hm0) ⟨16020, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R080.datum004 (mem080 Elkies28.K28R080.datum004 hm1) ⟨16021, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R080.datum005 (mem080 Elkies28.K28R080.datum005 hm2) ⟨16022, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136322

namespace Row136323
local instance : Fact (Nat.Prime 175013) := ⟨Elkies28.K28R080.datum007.prime⟩
noncomputable def split : SplitData 175013 where
  t0 := Elkies28.K28R080.datum007.translatedRoot
  t1 := Elkies28.K28R080.datum008.translatedRoot
  t2 := Elkies28.K28R080.datum009.translatedRoot
  exponent := Elkies28.K28R080.datum007.exponent
  root0 := Elkies28.K28R080.datum007.root
  root1 := Elkies28.K28R080.datum008.root
  root2 := Elkies28.K28R080.datum009.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136323)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16024, by decide⟩ ⟨16025, by decide⟩ ⟨16026, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136323) = [(16024, 2), (16025, 2), (16026, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum007 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum008 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum009 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R080.datum007 (mem080 Elkies28.K28R080.datum007 hm0) ⟨16024, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R080.datum008 (mem080 Elkies28.K28R080.datum008 hm1) ⟨16025, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R080.datum009 (mem080 Elkies28.K28R080.datum009 hm2) ⟨16026, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136323

namespace Row136324
local instance : Fact (Nat.Prime 175067) := ⟨Elkies28.K28R080.datum011.prime⟩
noncomputable def split : SplitData 175067 where
  t0 := Elkies28.K28R080.datum011.translatedRoot
  t1 := Elkies28.K28R080.datum012.translatedRoot
  t2 := Elkies28.K28R080.datum013.translatedRoot
  exponent := Elkies28.K28R080.datum011.exponent
  root0 := Elkies28.K28R080.datum011.root
  root1 := Elkies28.K28R080.datum012.root
  root2 := Elkies28.K28R080.datum013.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136324)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16028, by decide⟩ ⟨16029, by decide⟩ ⟨16030, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136324) = [(16028, 2), (16029, 2), (16030, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum011 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum012 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum013 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R080.datum011 (mem080 Elkies28.K28R080.datum011 hm0) ⟨16028, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R080.datum012 (mem080 Elkies28.K28R080.datum012 hm1) ⟨16029, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R080.datum013 (mem080 Elkies28.K28R080.datum013 hm2) ⟨16030, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136324

namespace Row136325
local instance : Fact (Nat.Prime 175103) := ⟨Elkies28.K28R080.datum016.prime⟩
noncomputable def split : SplitData 175103 where
  t0 := Elkies28.K28R080.datum016.translatedRoot
  t1 := Elkies28.K28R080.datum017.translatedRoot
  t2 := Elkies28.K28R080.datum018.translatedRoot
  exponent := Elkies28.K28R080.datum016.exponent
  root0 := Elkies28.K28R080.datum016.root
  root1 := Elkies28.K28R080.datum017.root
  root2 := Elkies28.K28R080.datum018.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136325)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16033, by decide⟩ ⟨16034, by decide⟩ ⟨16035, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136325) = [(16033, 2), (16034, 2), (16035, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum016 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum017 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum018 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R080.datum016 (mem080 Elkies28.K28R080.datum016 hm0) ⟨16033, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R080.datum017 (mem080 Elkies28.K28R080.datum017 hm1) ⟨16034, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R080.datum018 (mem080 Elkies28.K28R080.datum018 hm2) ⟨16035, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136325

namespace Row136326
local instance : Fact (Nat.Prime 175141) := ⟨Elkies28.K28R080.datum020.prime⟩
noncomputable def split : SplitData 175141 where
  t0 := Elkies28.K28R080.datum020.translatedRoot
  t1 := Elkies28.K28R080.datum021.translatedRoot
  t2 := Elkies28.K28R080.datum022.translatedRoot
  exponent := Elkies28.K28R080.datum020.exponent
  root0 := Elkies28.K28R080.datum020.root
  root1 := Elkies28.K28R080.datum021.root
  root2 := Elkies28.K28R080.datum022.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136326)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16037, by decide⟩ ⟨16038, by decide⟩ ⟨16039, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136326) = [(16037, 2), (16038, 2), (16039, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum020 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum021 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum022 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R080.datum020 (mem080 Elkies28.K28R080.datum020 hm0) ⟨16037, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R080.datum021 (mem080 Elkies28.K28R080.datum021 hm1) ⟨16038, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R080.datum022 (mem080 Elkies28.K28R080.datum022 hm2) ⟨16039, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136326

namespace Row136327
local instance : Fact (Nat.Prime 175211) := ⟨Elkies28.K28R080.datum023.prime⟩
noncomputable def split : SplitData 175211 where
  t0 := Elkies28.K28R080.datum023.translatedRoot
  t1 := Elkies28.K28R080.datum024.translatedRoot
  t2 := Elkies28.K28R080.datum025.translatedRoot
  exponent := Elkies28.K28R080.datum023.exponent
  root0 := Elkies28.K28R080.datum023.root
  root1 := Elkies28.K28R080.datum024.root
  root2 := Elkies28.K28R080.datum025.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136327)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16040, by decide⟩ ⟨16041, by decide⟩ ⟨16042, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136327) = [(16040, 2), (16041, 2), (16042, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum023 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum024 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum025 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R080.datum023 (mem080 Elkies28.K28R080.datum023 hm0) ⟨16040, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R080.datum024 (mem080 Elkies28.K28R080.datum024 hm1) ⟨16041, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R080.datum025 (mem080 Elkies28.K28R080.datum025 hm2) ⟨16042, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136327

namespace Row136328
local instance : Fact (Nat.Prime 175267) := ⟨Elkies28.K28R080.datum027.prime⟩
noncomputable def split : SplitData 175267 where
  t0 := Elkies28.K28R080.datum027.translatedRoot
  t1 := Elkies28.K28R080.datum028.translatedRoot
  t2 := Elkies28.K28R080.datum029.translatedRoot
  exponent := Elkies28.K28R080.datum027.exponent
  root0 := Elkies28.K28R080.datum027.root
  root1 := Elkies28.K28R080.datum028.root
  root2 := Elkies28.K28R080.datum029.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136328)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16044, by decide⟩ ⟨16045, by decide⟩ ⟨16046, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136328) = [(16044, 2), (16045, 2), (16046, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum027 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum028 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum029 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R080.datum027 (mem080 Elkies28.K28R080.datum027 hm0) ⟨16044, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R080.datum028 (mem080 Elkies28.K28R080.datum028 hm1) ⟨16045, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R080.datum029 (mem080 Elkies28.K28R080.datum029 hm2) ⟨16046, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136328

namespace Row136329
local instance : Fact (Nat.Prime 175277) := ⟨Elkies28.K28R080.datum030.prime⟩
noncomputable def split : SplitData 175277 where
  t0 := Elkies28.K28R080.datum030.translatedRoot
  t1 := Elkies28.K28R080.datum031.translatedRoot
  t2 := Elkies28.K28R080.datum032.translatedRoot
  exponent := Elkies28.K28R080.datum030.exponent
  root0 := Elkies28.K28R080.datum030.root
  root1 := Elkies28.K28R080.datum031.root
  root2 := Elkies28.K28R080.datum032.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136329)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16047, by decide⟩ ⟨16048, by decide⟩ ⟨16049, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136329) = [(16047, 2), (16048, 2), (16049, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum030 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum031 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum032 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R080.datum030 (mem080 Elkies28.K28R080.datum030 hm0) ⟨16047, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R080.datum031 (mem080 Elkies28.K28R080.datum031 hm1) ⟨16048, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R080.datum032 (mem080 Elkies28.K28R080.datum032 hm2) ⟨16049, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136329

namespace Row136330
local instance : Fact (Nat.Prime 175333) := ⟨Elkies28.K28R080.datum035.prime⟩
noncomputable def split : SplitData 175333 where
  t0 := Elkies28.K28R080.datum035.translatedRoot
  t1 := Elkies28.K28R080.datum036.translatedRoot
  t2 := Elkies28.K28R080.datum037.translatedRoot
  exponent := Elkies28.K28R080.datum035.exponent
  root0 := Elkies28.K28R080.datum035.root
  root1 := Elkies28.K28R080.datum036.root
  root2 := Elkies28.K28R080.datum037.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136330)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16052, by decide⟩ ⟨16053, by decide⟩ ⟨16054, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136330) = [(16052, 2), (16053, 2), (16054, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum035 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum036 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum037 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R080.datum035 (mem080 Elkies28.K28R080.datum035 hm0) ⟨16052, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R080.datum036 (mem080 Elkies28.K28R080.datum036 hm1) ⟨16053, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R080.datum037 (mem080 Elkies28.K28R080.datum037 hm2) ⟨16054, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136330

namespace Row136331
local instance : Fact (Nat.Prime 175673) := ⟨Elkies28.K28R080.datum055.prime⟩
noncomputable def split : SplitData 175673 where
  t0 := Elkies28.K28R080.datum055.translatedRoot
  t1 := Elkies28.K28R080.datum056.translatedRoot
  t2 := Elkies28.K28R080.datum057.translatedRoot
  exponent := Elkies28.K28R080.datum055.exponent
  root0 := Elkies28.K28R080.datum055.root
  root1 := Elkies28.K28R080.datum056.root
  root2 := Elkies28.K28R080.datum057.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136331)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16072, by decide⟩ ⟨16073, by decide⟩ ⟨16074, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136331) = [(16072, 2), (16073, 2), (16074, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum055 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum056 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum057 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R080.datum055 (mem080 Elkies28.K28R080.datum055 hm0) ⟨16072, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R080.datum056 (mem080 Elkies28.K28R080.datum056 hm1) ⟨16073, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R080.datum057 (mem080 Elkies28.K28R080.datum057 hm2) ⟨16074, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136331

namespace Row136332
local instance : Fact (Nat.Prime 175691) := ⟨Elkies28.K28R080.datum059.prime⟩
noncomputable def split : SplitData 175691 where
  t0 := Elkies28.K28R080.datum059.translatedRoot
  t1 := Elkies28.K28R080.datum060.translatedRoot
  t2 := Elkies28.K28R080.datum061.translatedRoot
  exponent := Elkies28.K28R080.datum059.exponent
  root0 := Elkies28.K28R080.datum059.root
  root1 := Elkies28.K28R080.datum060.root
  root2 := Elkies28.K28R080.datum061.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136332)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16076, by decide⟩ ⟨16077, by decide⟩ ⟨16078, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136332) = [(16076, 2), (16077, 2), (16078, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum059 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum060 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum061 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R080.datum059 (mem080 Elkies28.K28R080.datum059 hm0) ⟨16076, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R080.datum060 (mem080 Elkies28.K28R080.datum060 hm1) ⟨16077, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R080.datum061 (mem080 Elkies28.K28R080.datum061 hm2) ⟨16078, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136332

namespace Row136333
local instance : Fact (Nat.Prime 175699) := ⟨Elkies28.K28R080.datum062.prime⟩
noncomputable def split : SplitData 175699 where
  t0 := Elkies28.K28R080.datum062.translatedRoot
  t1 := Elkies28.K28R080.datum063.translatedRoot
  t2 := Elkies28.K28R080.datum064.translatedRoot
  exponent := Elkies28.K28R080.datum062.exponent
  root0 := Elkies28.K28R080.datum062.root
  root1 := Elkies28.K28R080.datum063.root
  root2 := Elkies28.K28R080.datum064.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136333)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16079, by decide⟩ ⟨16080, by decide⟩ ⟨16081, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136333) = [(16079, 2), (16080, 2), (16081, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum062 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum063 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum064 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R080.datum062 (mem080 Elkies28.K28R080.datum062 hm0) ⟨16079, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R080.datum063 (mem080 Elkies28.K28R080.datum063 hm1) ⟨16080, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R080.datum064 (mem080 Elkies28.K28R080.datum064 hm2) ⟨16081, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136333

namespace Row136334
local instance : Fact (Nat.Prime 175709) := ⟨Elkies28.K28R080.datum065.prime⟩
noncomputable def split : SplitData 175709 where
  t0 := Elkies28.K28R080.datum065.translatedRoot
  t1 := Elkies28.K28R080.datum066.translatedRoot
  t2 := Elkies28.K28R080.datum067.translatedRoot
  exponent := Elkies28.K28R080.datum065.exponent
  root0 := Elkies28.K28R080.datum065.root
  root1 := Elkies28.K28R080.datum066.root
  root2 := Elkies28.K28R080.datum067.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136334)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16082, by decide⟩ ⟨16083, by decide⟩ ⟨16084, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136334) = [(16082, 2), (16083, 2), (16084, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum065 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum066 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum067 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R080.datum065 (mem080 Elkies28.K28R080.datum065 hm0) ⟨16082, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R080.datum066 (mem080 Elkies28.K28R080.datum066 hm1) ⟨16083, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R080.datum067 (mem080 Elkies28.K28R080.datum067 hm2) ⟨16084, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136334

namespace Row136335
local instance : Fact (Nat.Prime 175723) := ⟨Elkies28.K28R080.datum068.prime⟩
noncomputable def split : SplitData 175723 where
  t0 := Elkies28.K28R080.datum068.translatedRoot
  t1 := Elkies28.K28R080.datum069.translatedRoot
  t2 := Elkies28.K28R080.datum070.translatedRoot
  exponent := Elkies28.K28R080.datum068.exponent
  root0 := Elkies28.K28R080.datum068.root
  root1 := Elkies28.K28R080.datum069.root
  root2 := Elkies28.K28R080.datum070.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136335)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16085, by decide⟩ ⟨16086, by decide⟩ ⟨16087, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136335) = [(16085, 2), (16086, 2), (16087, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum068 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum069 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum070 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R080.datum068 (mem080 Elkies28.K28R080.datum068 hm0) ⟨16085, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R080.datum069 (mem080 Elkies28.K28R080.datum069 hm1) ⟨16086, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R080.datum070 (mem080 Elkies28.K28R080.datum070 hm2) ⟨16087, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136335

namespace Row136336
local instance : Fact (Nat.Prime 175757) := ⟨Elkies28.K28R080.datum072.prime⟩
noncomputable def split : SplitData 175757 where
  t0 := Elkies28.K28R080.datum072.translatedRoot
  t1 := Elkies28.K28R080.datum073.translatedRoot
  t2 := Elkies28.K28R080.datum074.translatedRoot
  exponent := Elkies28.K28R080.datum072.exponent
  root0 := Elkies28.K28R080.datum072.root
  root1 := Elkies28.K28R080.datum073.root
  root2 := Elkies28.K28R080.datum074.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136336)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16089, by decide⟩ ⟨16090, by decide⟩ ⟨16091, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136336) = [(16089, 2), (16090, 2), (16091, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum072 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum073 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum074 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R080.datum072 (mem080 Elkies28.K28R080.datum072 hm0) ⟨16089, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R080.datum073 (mem080 Elkies28.K28R080.datum073 hm1) ⟨16090, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R080.datum074 (mem080 Elkies28.K28R080.datum074 hm2) ⟨16091, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136336

namespace Row136337
local instance : Fact (Nat.Prime 175829) := ⟨Elkies28.K28R080.datum078.prime⟩
noncomputable def split : SplitData 175829 where
  t0 := Elkies28.K28R080.datum078.translatedRoot
  t1 := Elkies28.K28R080.datum079.translatedRoot
  t2 := Elkies28.K28R080.datum080.translatedRoot
  exponent := Elkies28.K28R080.datum078.exponent
  root0 := Elkies28.K28R080.datum078.root
  root1 := Elkies28.K28R080.datum079.root
  root2 := Elkies28.K28R080.datum080.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136337)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16095, by decide⟩ ⟨16096, by decide⟩ ⟨16097, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136337) = [(16095, 2), (16096, 2), (16097, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum078 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum079 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum080 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R080.datum078 (mem080 Elkies28.K28R080.datum078 hm0) ⟨16095, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R080.datum079 (mem080 Elkies28.K28R080.datum079 hm1) ⟨16096, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R080.datum080 (mem080 Elkies28.K28R080.datum080 hm2) ⟨16097, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136337

namespace Row136338
local instance : Fact (Nat.Prime 175843) := ⟨Elkies28.K28R080.datum082.prime⟩
noncomputable def split : SplitData 175843 where
  t0 := Elkies28.K28R080.datum082.translatedRoot
  t1 := Elkies28.K28R080.datum083.translatedRoot
  t2 := Elkies28.K28R080.datum084.translatedRoot
  exponent := Elkies28.K28R080.datum082.exponent
  root0 := Elkies28.K28R080.datum082.root
  root1 := Elkies28.K28R080.datum083.root
  root2 := Elkies28.K28R080.datum084.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136338)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16099, by decide⟩ ⟨16100, by decide⟩ ⟨16101, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136338) = [(16099, 2), (16100, 2), (16101, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum082 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum083 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum084 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R080.datum082 (mem080 Elkies28.K28R080.datum082 hm0) ⟨16099, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R080.datum083 (mem080 Elkies28.K28R080.datum083 hm1) ⟨16100, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R080.datum084 (mem080 Elkies28.K28R080.datum084 hm2) ⟨16101, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136338

namespace Row136339
local instance : Fact (Nat.Prime 175991) := ⟨Elkies28.K28R080.datum094.prime⟩
noncomputable def split : SplitData 175991 where
  t0 := Elkies28.K28R080.datum094.translatedRoot
  t1 := Elkies28.K28R080.datum095.translatedRoot
  t2 := Elkies28.K28R080.datum096.translatedRoot
  exponent := Elkies28.K28R080.datum094.exponent
  root0 := Elkies28.K28R080.datum094.root
  root1 := Elkies28.K28R080.datum095.root
  root2 := Elkies28.K28R080.datum096.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136339)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16111, by decide⟩ ⟨16112, by decide⟩ ⟨16113, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136339) = [(16111, 2), (16112, 2), (16113, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum094 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum095 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum096 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R080.datum094 (mem080 Elkies28.K28R080.datum094 hm0) ⟨16111, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R080.datum095 (mem080 Elkies28.K28R080.datum095 hm1) ⟨16112, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R080.datum096 (mem080 Elkies28.K28R080.datum096 hm2) ⟨16113, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136339

namespace Row136340
local instance : Fact (Nat.Prime 176207) := ⟨Elkies28.K28R080.datum109.prime⟩
noncomputable def split : SplitData 176207 where
  t0 := Elkies28.K28R080.datum109.translatedRoot
  t1 := Elkies28.K28R080.datum110.translatedRoot
  t2 := Elkies28.K28R080.datum111.translatedRoot
  exponent := Elkies28.K28R080.datum109.exponent
  root0 := Elkies28.K28R080.datum109.root
  root1 := Elkies28.K28R080.datum110.root
  root2 := Elkies28.K28R080.datum111.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136340)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16126, by decide⟩ ⟨16127, by decide⟩ ⟨16128, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136340) = [(16126, 2), (16127, 2), (16128, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum109 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum110 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum111 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R080.datum109 (mem080 Elkies28.K28R080.datum109 hm0) ⟨16126, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R080.datum110 (mem080 Elkies28.K28R080.datum110 hm1) ⟨16127, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R080.datum111 (mem080 Elkies28.K28R080.datum111 hm2) ⟨16128, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136340

namespace Row136341
local instance : Fact (Nat.Prime 176303) := ⟨Elkies28.K28R080.datum115.prime⟩
noncomputable def split : SplitData 176303 where
  t0 := Elkies28.K28R080.datum115.translatedRoot
  t1 := Elkies28.K28R080.datum116.translatedRoot
  t2 := Elkies28.K28R080.datum117.translatedRoot
  exponent := Elkies28.K28R080.datum115.exponent
  root0 := Elkies28.K28R080.datum115.root
  root1 := Elkies28.K28R080.datum116.root
  root2 := Elkies28.K28R080.datum117.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136341)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16132, by decide⟩ ⟨16133, by decide⟩ ⟨16134, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136341) = [(16132, 2), (16133, 2), (16134, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum115 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum116 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum117 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R080.datum115 (mem080 Elkies28.K28R080.datum115 hm0) ⟨16132, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R080.datum116 (mem080 Elkies28.K28R080.datum116 hm1) ⟨16133, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R080.datum117 (mem080 Elkies28.K28R080.datum117 hm2) ⟨16134, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136341

namespace Row136342
local instance : Fact (Nat.Prime 176353) := ⟨Elkies28.K28R080.datum122.prime⟩
noncomputable def split : SplitData 176353 where
  t0 := Elkies28.K28R080.datum122.translatedRoot
  t1 := Elkies28.K28R080.datum123.translatedRoot
  t2 := Elkies28.K28R080.datum124.translatedRoot
  exponent := Elkies28.K28R080.datum122.exponent
  root0 := Elkies28.K28R080.datum122.root
  root1 := Elkies28.K28R080.datum123.root
  root2 := Elkies28.K28R080.datum124.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136342)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16139, by decide⟩ ⟨16140, by decide⟩ ⟨16141, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136342) = [(16139, 2), (16140, 2), (16141, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum122 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum123 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum124 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R080.datum122 (mem080 Elkies28.K28R080.datum122 hm0) ⟨16139, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R080.datum123 (mem080 Elkies28.K28R080.datum123 hm1) ⟨16140, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R080.datum124 (mem080 Elkies28.K28R080.datum124 hm2) ⟨16141, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136342

namespace Row136343
local instance : Fact (Nat.Prime 176551) := ⟨Elkies28.K28R080.datum135.prime⟩
noncomputable def split : SplitData 176551 where
  t0 := Elkies28.K28R080.datum135.translatedRoot
  t1 := Elkies28.K28R080.datum136.translatedRoot
  t2 := Elkies28.K28R080.datum137.translatedRoot
  exponent := Elkies28.K28R080.datum135.exponent
  root0 := Elkies28.K28R080.datum135.root
  root1 := Elkies28.K28R080.datum136.root
  root2 := Elkies28.K28R080.datum137.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136343)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16152, by decide⟩ ⟨16153, by decide⟩ ⟨16154, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136343) = [(16152, 2), (16153, 2), (16154, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum135 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum136 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum137 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R080.datum135 (mem080 Elkies28.K28R080.datum135 hm0) ⟨16152, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R080.datum136 (mem080 Elkies28.K28R080.datum136 hm1) ⟨16153, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R080.datum137 (mem080 Elkies28.K28R080.datum137 hm2) ⟨16154, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136343

namespace Row136344
local instance : Fact (Nat.Prime 176629) := ⟨Elkies28.K28R080.datum142.prime⟩
noncomputable def split : SplitData 176629 where
  t0 := Elkies28.K28R080.datum142.translatedRoot
  t1 := Elkies28.K28R080.datum143.translatedRoot
  t2 := Elkies28.K28R080.datum144.translatedRoot
  exponent := Elkies28.K28R080.datum142.exponent
  root0 := Elkies28.K28R080.datum142.root
  root1 := Elkies28.K28R080.datum143.root
  root2 := Elkies28.K28R080.datum144.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136344)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16159, by decide⟩ ⟨16160, by decide⟩ ⟨16161, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136344) = [(16159, 2), (16160, 2), (16161, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum142 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum143 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum144 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R080.datum142 (mem080 Elkies28.K28R080.datum142 hm0) ⟨16159, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R080.datum143 (mem080 Elkies28.K28R080.datum143 hm1) ⟨16160, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R080.datum144 (mem080 Elkies28.K28R080.datum144 hm2) ⟨16161, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136344

namespace Row136345
local instance : Fact (Nat.Prime 176779) := ⟨Elkies28.K28R080.datum151.prime⟩
noncomputable def split : SplitData 176779 where
  t0 := Elkies28.K28R080.datum151.translatedRoot
  t1 := Elkies28.K28R080.datum152.translatedRoot
  t2 := Elkies28.K28R080.datum153.translatedRoot
  exponent := Elkies28.K28R080.datum151.exponent
  root0 := Elkies28.K28R080.datum151.root
  root1 := Elkies28.K28R080.datum152.root
  root2 := Elkies28.K28R080.datum153.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136345)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16168, by decide⟩ ⟨16169, by decide⟩ ⟨16170, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136345) = [(16168, 2), (16169, 2), (16170, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum151 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum152 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum153 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R080.datum151 (mem080 Elkies28.K28R080.datum151 hm0) ⟨16168, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R080.datum152 (mem080 Elkies28.K28R080.datum152 hm1) ⟨16169, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R080.datum153 (mem080 Elkies28.K28R080.datum153 hm2) ⟨16170, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136345

namespace Row136346
local instance : Fact (Nat.Prime 176899) := ⟨Elkies28.K28R080.datum159.prime⟩
noncomputable def split : SplitData 176899 where
  t0 := Elkies28.K28R080.datum159.translatedRoot
  t1 := Elkies28.K28R080.datum160.translatedRoot
  t2 := Elkies28.K28R080.datum161.translatedRoot
  exponent := Elkies28.K28R080.datum159.exponent
  root0 := Elkies28.K28R080.datum159.root
  root1 := Elkies28.K28R080.datum160.root
  root2 := Elkies28.K28R080.datum161.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136346)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16176, by decide⟩ ⟨16177, by decide⟩ ⟨16178, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136346) = [(16176, 2), (16177, 2), (16178, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum159 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum160 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum161 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R080.datum159 (mem080 Elkies28.K28R080.datum159 hm0) ⟨16176, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R080.datum160 (mem080 Elkies28.K28R080.datum160 hm1) ⟨16177, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R080.datum161 (mem080 Elkies28.K28R080.datum161 hm2) ⟨16178, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136346

namespace Row136347
local instance : Fact (Nat.Prime 176933) := ⟨Elkies28.K28R080.datum165.prime⟩
noncomputable def split : SplitData 176933 where
  t0 := Elkies28.K28R080.datum165.translatedRoot
  t1 := Elkies28.K28R080.datum166.translatedRoot
  t2 := Elkies28.K28R080.datum167.translatedRoot
  exponent := Elkies28.K28R080.datum165.exponent
  root0 := Elkies28.K28R080.datum165.root
  root1 := Elkies28.K28R080.datum166.root
  root2 := Elkies28.K28R080.datum167.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136347)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16182, by decide⟩ ⟨16183, by decide⟩ ⟨16184, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136347) = [(16182, 2), (16183, 2), (16184, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum165 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum166 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum167 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R080.datum165 (mem080 Elkies28.K28R080.datum165 hm0) ⟨16182, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R080.datum166 (mem080 Elkies28.K28R080.datum166 hm1) ⟨16183, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R080.datum167 (mem080 Elkies28.K28R080.datum167 hm2) ⟨16184, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136347

def part000 : List (Fin 149155) := [rowFin 136248, rowFin 136249, rowFin 136250, rowFin 136251, rowFin 136252, rowFin 136253, rowFin 136254, rowFin 136255, rowFin 136256, rowFin 136257]

def part001 : List (Fin 149155) := [rowFin 136258, rowFin 136259, rowFin 136260, rowFin 136261, rowFin 136262, rowFin 136263, rowFin 136264, rowFin 136265, rowFin 136266, rowFin 136267]

def part002 : List (Fin 149155) := [rowFin 136268, rowFin 136269, rowFin 136270, rowFin 136271, rowFin 136272, rowFin 136273, rowFin 136274, rowFin 136275, rowFin 136276, rowFin 136277]

def part003 : List (Fin 149155) := [rowFin 136278, rowFin 136279, rowFin 136280, rowFin 136281, rowFin 136282, rowFin 136283, rowFin 136284, rowFin 136285, rowFin 136286, rowFin 136287]

def part004 : List (Fin 149155) := [rowFin 136288, rowFin 136289, rowFin 136290, rowFin 136291, rowFin 136292, rowFin 136293, rowFin 136294, rowFin 136295, rowFin 136296, rowFin 136297]

def part005 : List (Fin 149155) := [rowFin 136298, rowFin 136299, rowFin 136300, rowFin 136301, rowFin 136302, rowFin 136303, rowFin 136304, rowFin 136305, rowFin 136306, rowFin 136307]

def part006 : List (Fin 149155) := [rowFin 136308, rowFin 136309, rowFin 136310, rowFin 136311, rowFin 136312, rowFin 136313, rowFin 136314, rowFin 136315, rowFin 136316, rowFin 136317]

def part007 : List (Fin 149155) := [rowFin 136318, rowFin 136319, rowFin 136320, rowFin 136321, rowFin 136322, rowFin 136323, rowFin 136324, rowFin 136325, rowFin 136326, rowFin 136327]

def part008 : List (Fin 149155) := [rowFin 136328, rowFin 136329, rowFin 136330, rowFin 136331, rowFin 136332, rowFin 136333, rowFin 136334, rowFin 136335, rowFin 136336, rowFin 136337]

def part009 : List (Fin 149155) := [rowFin 136338, rowFin 136339, rowFin 136340, rowFin 136341, rowFin 136342, rowFin 136343, rowFin 136344, rowFin 136345, rowFin 136346, rowFin 136347]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136248.done (And.intro Row136249.done (And.intro Row136250.done (And.intro Row136251.done (And.intro Row136252.done (And.intro Row136253.done (And.intro Row136254.done (And.intro Row136255.done (And.intro Row136256.done (Row136257.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136258.done (And.intro Row136259.done (And.intro Row136260.done (And.intro Row136261.done (And.intro Row136262.done (And.intro Row136263.done (And.intro Row136264.done (And.intro Row136265.done (And.intro Row136266.done (Row136267.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136268.done (And.intro Row136269.done (And.intro Row136270.done (And.intro Row136271.done (And.intro Row136272.done (And.intro Row136273.done (And.intro Row136274.done (And.intro Row136275.done (And.intro Row136276.done (Row136277.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136278.done (And.intro Row136279.done (And.intro Row136280.done (And.intro Row136281.done (And.intro Row136282.done (And.intro Row136283.done (And.intro Row136284.done (And.intro Row136285.done (And.intro Row136286.done (Row136287.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136288.done (And.intro Row136289.done (And.intro Row136290.done (And.intro Row136291.done (And.intro Row136292.done (And.intro Row136293.done (And.intro Row136294.done (And.intro Row136295.done (And.intro Row136296.done (Row136297.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136298.done (And.intro Row136299.done (And.intro Row136300.done (And.intro Row136301.done (And.intro Row136302.done (And.intro Row136303.done (And.intro Row136304.done (And.intro Row136305.done (And.intro Row136306.done (Row136307.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136308.done (And.intro Row136309.done (And.intro Row136310.done (And.intro Row136311.done (And.intro Row136312.done (And.intro Row136313.done (And.intro Row136314.done (And.intro Row136315.done (And.intro Row136316.done (Row136317.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136318.done (And.intro Row136319.done (And.intro Row136320.done (And.intro Row136321.done (And.intro Row136322.done (And.intro Row136323.done (And.intro Row136324.done (And.intro Row136325.done (And.intro Row136326.done (Row136327.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136328.done (And.intro Row136329.done (And.intro Row136330.done (And.intro Row136331.done (And.intro Row136332.done (And.intro Row136333.done (And.intro Row136334.done (And.intro Row136335.done (And.intro Row136336.done (Row136337.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136338.done (And.intro Row136339.done (And.intro Row136340.done (And.intro Row136341.done (And.intro Row136342.done (And.intro Row136343.done (And.intro Row136344.done (And.intro Row136345.done (And.intro Row136346.done (Row136347.done)))))))))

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
end Elkies28.ScalarShards.G027
