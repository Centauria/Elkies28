import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Q053
import roots.K28Q054
import roots.K28Q055

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G066
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem194 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C194.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N003.rawData,
    Elkies28.K28T00N024.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))))

private lemma mem195 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C195.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N003.rawData,
    Elkies28.K28T00N024.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))))

private lemma mem196 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C196.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N003.rawData,
    Elkies28.K28T00N024.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))

private lemma mem197 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C197.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N003.rawData,
    Elkies28.K28T00N024.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))

namespace Row140148
local instance : Fact (Nat.Prime 467119) := ⟨Elkies28.K28Q053.datum293.prime⟩
noncomputable def split : SplitData 467119 where
  t0 := Elkies28.K28Q053.datum293.translatedRoot
  t1 := Elkies28.K28Q053.datum294.translatedRoot
  t2 := Elkies28.K28Q053.datum295.translatedRoot
  exponent := Elkies28.K28Q053.datum293.exponent
  root0 := Elkies28.K28Q053.datum293.root
  root1 := Elkies28.K28Q053.datum294.root
  root2 := Elkies28.K28Q053.datum295.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140148)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38910, by decide⟩ ⟨38911, by decide⟩ ⟨38912, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140148) = [(38910, 2), (38911, 2), (38912, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum293 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum294 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum295 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q053.datum293 (mem194 Elkies28.K28Q053.datum293 hm0) ⟨38910, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum294 (mem194 Elkies28.K28Q053.datum294 hm1) ⟨38911, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum295 (mem194 Elkies28.K28Q053.datum295 hm2) ⟨38912, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140148

namespace Row140149
local instance : Fact (Nat.Prime 467239) := ⟨Elkies28.K28Q053.datum303.prime⟩
noncomputable def split : SplitData 467239 where
  t0 := Elkies28.K28Q053.datum303.translatedRoot
  t1 := Elkies28.K28Q053.datum304.translatedRoot
  t2 := Elkies28.K28Q053.datum305.translatedRoot
  exponent := Elkies28.K28Q053.datum303.exponent
  root0 := Elkies28.K28Q053.datum303.root
  root1 := Elkies28.K28Q053.datum304.root
  root2 := Elkies28.K28Q053.datum305.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140149)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38920, by decide⟩ ⟨38921, by decide⟩ ⟨38922, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140149) = [(38920, 2), (38921, 2), (38922, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum303 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum304 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum305 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q053.datum303 (mem194 Elkies28.K28Q053.datum303 hm0) ⟨38920, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum304 (mem194 Elkies28.K28Q053.datum304 hm1) ⟨38921, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum305 (mem194 Elkies28.K28Q053.datum305 hm2) ⟨38922, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140149

namespace Row140150
local instance : Fact (Nat.Prime 467293) := ⟨Elkies28.K28Q053.datum307.prime⟩
noncomputable def split : SplitData 467293 where
  t0 := Elkies28.K28Q053.datum307.translatedRoot
  t1 := Elkies28.K28Q053.datum308.translatedRoot
  t2 := Elkies28.K28Q053.datum309.translatedRoot
  exponent := Elkies28.K28Q053.datum307.exponent
  root0 := Elkies28.K28Q053.datum307.root
  root1 := Elkies28.K28Q053.datum308.root
  root2 := Elkies28.K28Q053.datum309.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140150)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38924, by decide⟩ ⟨38925, by decide⟩ ⟨38926, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140150) = [(38924, 2), (38925, 2), (38926, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum307 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum308 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum309 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q053.datum307 (mem194 Elkies28.K28Q053.datum307 hm0) ⟨38924, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum308 (mem194 Elkies28.K28Q053.datum308 hm1) ⟨38925, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum309 (mem194 Elkies28.K28Q053.datum309 hm2) ⟨38926, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140150

namespace Row140151
local instance : Fact (Nat.Prime 467329) := ⟨Elkies28.K28Q053.datum312.prime⟩
noncomputable def split : SplitData 467329 where
  t0 := Elkies28.K28Q053.datum312.translatedRoot
  t1 := Elkies28.K28Q053.datum313.translatedRoot
  t2 := Elkies28.K28Q053.datum314.translatedRoot
  exponent := Elkies28.K28Q053.datum312.exponent
  root0 := Elkies28.K28Q053.datum312.root
  root1 := Elkies28.K28Q053.datum313.root
  root2 := Elkies28.K28Q053.datum314.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140151)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38929, by decide⟩ ⟨38930, by decide⟩ ⟨38931, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140151) = [(38929, 2), (38930, 2), (38931, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum312 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum313 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum314 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q053.datum312 (mem194 Elkies28.K28Q053.datum312 hm0) ⟨38929, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum313 (mem194 Elkies28.K28Q053.datum313 hm1) ⟨38930, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum314 (mem194 Elkies28.K28Q053.datum314 hm2) ⟨38931, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140151

namespace Row140152
local instance : Fact (Nat.Prime 467353) := ⟨Elkies28.K28Q053.datum316.prime⟩
noncomputable def split : SplitData 467353 where
  t0 := Elkies28.K28Q053.datum316.translatedRoot
  t1 := Elkies28.K28Q053.datum317.translatedRoot
  t2 := Elkies28.K28Q053.datum318.translatedRoot
  exponent := Elkies28.K28Q053.datum316.exponent
  root0 := Elkies28.K28Q053.datum316.root
  root1 := Elkies28.K28Q053.datum317.root
  root2 := Elkies28.K28Q053.datum318.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140152)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38933, by decide⟩ ⟨38934, by decide⟩ ⟨38935, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140152) = [(38933, 2), (38934, 2), (38935, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum316 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum317 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum318 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q053.datum316 (mem194 Elkies28.K28Q053.datum316 hm0) ⟨38933, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum317 (mem194 Elkies28.K28Q053.datum317 hm1) ⟨38934, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum318 (mem194 Elkies28.K28Q053.datum318 hm2) ⟨38935, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140152

namespace Row140153
local instance : Fact (Nat.Prime 467503) := ⟨Elkies28.K28Q053.datum328.prime⟩
noncomputable def split : SplitData 467503 where
  t0 := Elkies28.K28Q053.datum328.translatedRoot
  t1 := Elkies28.K28Q053.datum329.translatedRoot
  t2 := Elkies28.K28Q053.datum330.translatedRoot
  exponent := Elkies28.K28Q053.datum328.exponent
  root0 := Elkies28.K28Q053.datum328.root
  root1 := Elkies28.K28Q053.datum329.root
  root2 := Elkies28.K28Q053.datum330.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140153)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38945, by decide⟩ ⟨38946, by decide⟩ ⟨38947, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140153) = [(38945, 2), (38946, 2), (38947, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum328 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum329 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum330 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q053.datum328 (mem194 Elkies28.K28Q053.datum328 hm0) ⟨38945, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum329 (mem194 Elkies28.K28Q053.datum329 hm1) ⟨38946, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum330 (mem194 Elkies28.K28Q053.datum330 hm2) ⟨38947, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140153

namespace Row140154
local instance : Fact (Nat.Prime 467527) := ⟨Elkies28.K28Q053.datum331.prime⟩
noncomputable def split : SplitData 467527 where
  t0 := Elkies28.K28Q053.datum331.translatedRoot
  t1 := Elkies28.K28Q053.datum332.translatedRoot
  t2 := Elkies28.K28Q053.datum333.translatedRoot
  exponent := Elkies28.K28Q053.datum331.exponent
  root0 := Elkies28.K28Q053.datum331.root
  root1 := Elkies28.K28Q053.datum332.root
  root2 := Elkies28.K28Q053.datum333.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140154)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38948, by decide⟩ ⟨38949, by decide⟩ ⟨38950, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140154) = [(38948, 2), (38949, 2), (38950, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum331 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum332 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum333 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q053.datum331 (mem194 Elkies28.K28Q053.datum331 hm0) ⟨38948, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum332 (mem194 Elkies28.K28Q053.datum332 hm1) ⟨38949, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum333 (mem194 Elkies28.K28Q053.datum333 hm2) ⟨38950, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140154

namespace Row140155
local instance : Fact (Nat.Prime 467543) := ⟨Elkies28.K28Q053.datum335.prime⟩
noncomputable def split : SplitData 467543 where
  t0 := Elkies28.K28Q053.datum335.translatedRoot
  t1 := Elkies28.K28Q053.datum336.translatedRoot
  t2 := Elkies28.K28Q053.datum337.translatedRoot
  exponent := Elkies28.K28Q053.datum335.exponent
  root0 := Elkies28.K28Q053.datum335.root
  root1 := Elkies28.K28Q053.datum336.root
  root2 := Elkies28.K28Q053.datum337.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140155)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38952, by decide⟩ ⟨38953, by decide⟩ ⟨38954, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140155) = [(38952, 2), (38953, 2), (38954, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum335 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum336 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum337 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q053.datum335 (mem194 Elkies28.K28Q053.datum335 hm0) ⟨38952, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum336 (mem194 Elkies28.K28Q053.datum336 hm1) ⟨38953, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum337 (mem194 Elkies28.K28Q053.datum337 hm2) ⟨38954, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140155

namespace Row140156
local instance : Fact (Nat.Prime 467617) := ⟨Elkies28.K28Q053.datum340.prime⟩
noncomputable def split : SplitData 467617 where
  t0 := Elkies28.K28Q053.datum340.translatedRoot
  t1 := Elkies28.K28Q053.datum341.translatedRoot
  t2 := Elkies28.K28Q053.datum342.translatedRoot
  exponent := Elkies28.K28Q053.datum340.exponent
  root0 := Elkies28.K28Q053.datum340.root
  root1 := Elkies28.K28Q053.datum341.root
  root2 := Elkies28.K28Q053.datum342.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140156)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38957, by decide⟩ ⟨38958, by decide⟩ ⟨38959, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140156) = [(38957, 2), (38958, 2), (38959, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum340 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum341 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum342 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q053.datum340 (mem194 Elkies28.K28Q053.datum340 hm0) ⟨38957, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum341 (mem194 Elkies28.K28Q053.datum341 hm1) ⟨38958, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum342 (mem194 Elkies28.K28Q053.datum342 hm2) ⟨38959, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140156

namespace Row140157
local instance : Fact (Nat.Prime 467651) := ⟨Elkies28.K28Q053.datum345.prime⟩
noncomputable def split : SplitData 467651 where
  t0 := Elkies28.K28Q053.datum345.translatedRoot
  t1 := Elkies28.K28Q053.datum346.translatedRoot
  t2 := Elkies28.K28Q053.datum347.translatedRoot
  exponent := Elkies28.K28Q053.datum345.exponent
  root0 := Elkies28.K28Q053.datum345.root
  root1 := Elkies28.K28Q053.datum346.root
  root2 := Elkies28.K28Q053.datum347.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140157)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38962, by decide⟩ ⟨38963, by decide⟩ ⟨38964, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140157) = [(38962, 2), (38963, 2), (38964, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum345 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum346 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum347 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q053.datum345 (mem194 Elkies28.K28Q053.datum345 hm0) ⟨38962, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum346 (mem194 Elkies28.K28Q053.datum346 hm1) ⟨38963, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum347 (mem194 Elkies28.K28Q053.datum347 hm2) ⟨38964, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140157

namespace Row140158
local instance : Fact (Nat.Prime 467671) := ⟨Elkies28.K28Q053.datum349.prime⟩
noncomputable def split : SplitData 467671 where
  t0 := Elkies28.K28Q053.datum349.translatedRoot
  t1 := Elkies28.K28Q053.datum350.translatedRoot
  t2 := Elkies28.K28Q053.datum351.translatedRoot
  exponent := Elkies28.K28Q053.datum349.exponent
  root0 := Elkies28.K28Q053.datum349.root
  root1 := Elkies28.K28Q053.datum350.root
  root2 := Elkies28.K28Q053.datum351.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140158)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38966, by decide⟩ ⟨38967, by decide⟩ ⟨38968, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140158) = [(38966, 2), (38967, 2), (38968, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum349 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum350 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum351 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q053.datum349 (mem194 Elkies28.K28Q053.datum349 hm0) ⟨38966, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum350 (mem194 Elkies28.K28Q053.datum350 hm1) ⟨38967, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum351 (mem194 Elkies28.K28Q053.datum351 hm2) ⟨38968, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140158

namespace Row140159
local instance : Fact (Nat.Prime 467681) := ⟨Elkies28.K28Q053.datum352.prime⟩
noncomputable def split : SplitData 467681 where
  t0 := Elkies28.K28Q053.datum352.translatedRoot
  t1 := Elkies28.K28Q053.datum353.translatedRoot
  t2 := Elkies28.K28Q053.datum354.translatedRoot
  exponent := Elkies28.K28Q053.datum352.exponent
  root0 := Elkies28.K28Q053.datum352.root
  root1 := Elkies28.K28Q053.datum353.root
  root2 := Elkies28.K28Q053.datum354.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140159)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38969, by decide⟩ ⟨38970, by decide⟩ ⟨38971, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140159) = [(38969, 2), (38970, 2), (38971, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum352 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum353 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum354 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q053.datum352 (mem194 Elkies28.K28Q053.datum352 hm0) ⟨38969, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum353 (mem194 Elkies28.K28Q053.datum353 hm1) ⟨38970, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum354 (mem194 Elkies28.K28Q053.datum354 hm2) ⟨38971, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140159

namespace Row140160
local instance : Fact (Nat.Prime 467699) := ⟨Elkies28.K28Q053.datum355.prime⟩
noncomputable def split : SplitData 467699 where
  t0 := Elkies28.K28Q053.datum355.translatedRoot
  t1 := Elkies28.K28Q053.datum356.translatedRoot
  t2 := Elkies28.K28Q053.datum357.translatedRoot
  exponent := Elkies28.K28Q053.datum355.exponent
  root0 := Elkies28.K28Q053.datum355.root
  root1 := Elkies28.K28Q053.datum356.root
  root2 := Elkies28.K28Q053.datum357.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140160)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38972, by decide⟩ ⟨38973, by decide⟩ ⟨38974, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140160) = [(38972, 2), (38973, 2), (38974, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum355 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum356 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum357 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q053.datum355 (mem194 Elkies28.K28Q053.datum355 hm0) ⟨38972, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum356 (mem194 Elkies28.K28Q053.datum356 hm1) ⟨38973, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum357 (mem194 Elkies28.K28Q053.datum357 hm2) ⟨38974, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140160

namespace Row140161
local instance : Fact (Nat.Prime 467729) := ⟨Elkies28.K28Q053.datum359.prime⟩
noncomputable def split : SplitData 467729 where
  t0 := Elkies28.K28Q053.datum359.translatedRoot
  t1 := Elkies28.K28Q053.datum360.translatedRoot
  t2 := Elkies28.K28Q053.datum361.translatedRoot
  exponent := Elkies28.K28Q053.datum359.exponent
  root0 := Elkies28.K28Q053.datum359.root
  root1 := Elkies28.K28Q053.datum360.root
  root2 := Elkies28.K28Q053.datum361.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140161)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38976, by decide⟩ ⟨38977, by decide⟩ ⟨38978, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140161) = [(38976, 2), (38977, 2), (38978, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum359 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum360 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum361 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q053.datum359 (mem194 Elkies28.K28Q053.datum359 hm0) ⟨38976, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum360 (mem194 Elkies28.K28Q053.datum360 hm1) ⟨38977, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum361 (mem194 Elkies28.K28Q053.datum361 hm2) ⟨38978, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140161

namespace Row140162
local instance : Fact (Nat.Prime 467743) := ⟨Elkies28.K28Q053.datum363.prime⟩
noncomputable def split : SplitData 467743 where
  t0 := Elkies28.K28Q053.datum363.translatedRoot
  t1 := Elkies28.K28Q053.datum364.translatedRoot
  t2 := Elkies28.K28Q053.datum365.translatedRoot
  exponent := Elkies28.K28Q053.datum363.exponent
  root0 := Elkies28.K28Q053.datum363.root
  root1 := Elkies28.K28Q053.datum364.root
  root2 := Elkies28.K28Q053.datum365.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140162)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38980, by decide⟩ ⟨38981, by decide⟩ ⟨38982, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140162) = [(38980, 2), (38981, 2), (38982, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum363 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum364 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum365 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q053.datum363 (mem194 Elkies28.K28Q053.datum363 hm0) ⟨38980, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum364 (mem194 Elkies28.K28Q053.datum364 hm1) ⟨38981, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum365 (mem194 Elkies28.K28Q053.datum365 hm2) ⟨38982, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140162

namespace Row140163
local instance : Fact (Nat.Prime 467773) := ⟨Elkies28.K28Q053.datum367.prime⟩
noncomputable def split : SplitData 467773 where
  t0 := Elkies28.K28Q053.datum367.translatedRoot
  t1 := Elkies28.K28Q053.datum368.translatedRoot
  t2 := Elkies28.K28Q053.datum369.translatedRoot
  exponent := Elkies28.K28Q053.datum367.exponent
  root0 := Elkies28.K28Q053.datum367.root
  root1 := Elkies28.K28Q053.datum368.root
  root2 := Elkies28.K28Q053.datum369.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140163)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38984, by decide⟩ ⟨38985, by decide⟩ ⟨38986, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140163) = [(38984, 2), (38985, 2), (38986, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum367 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum368 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum369 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q053.datum367 (mem194 Elkies28.K28Q053.datum367 hm0) ⟨38984, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum368 (mem194 Elkies28.K28Q053.datum368 hm1) ⟨38985, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum369 (mem194 Elkies28.K28Q053.datum369 hm2) ⟨38986, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140163

namespace Row140164
local instance : Fact (Nat.Prime 467813) := ⟨Elkies28.K28Q053.datum371.prime⟩
noncomputable def split : SplitData 467813 where
  t0 := Elkies28.K28Q053.datum371.translatedRoot
  t1 := Elkies28.K28Q053.datum372.translatedRoot
  t2 := Elkies28.K28Q053.datum373.translatedRoot
  exponent := Elkies28.K28Q053.datum371.exponent
  root0 := Elkies28.K28Q053.datum371.root
  root1 := Elkies28.K28Q053.datum372.root
  root2 := Elkies28.K28Q053.datum373.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140164)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38988, by decide⟩ ⟨38989, by decide⟩ ⟨38990, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140164) = [(38988, 2), (38989, 2), (38990, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum371 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum372 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum373 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q053.datum371 (mem194 Elkies28.K28Q053.datum371 hm0) ⟨38988, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum372 (mem194 Elkies28.K28Q053.datum372 hm1) ⟨38989, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum373 (mem194 Elkies28.K28Q053.datum373 hm2) ⟨38990, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140164

namespace Row140165
local instance : Fact (Nat.Prime 467893) := ⟨Elkies28.K28Q053.datum380.prime⟩
noncomputable def split : SplitData 467893 where
  t0 := Elkies28.K28Q053.datum380.translatedRoot
  t1 := Elkies28.K28Q053.datum381.translatedRoot
  t2 := Elkies28.K28Q053.datum382.translatedRoot
  exponent := Elkies28.K28Q053.datum380.exponent
  root0 := Elkies28.K28Q053.datum380.root
  root1 := Elkies28.K28Q053.datum381.root
  root2 := Elkies28.K28Q053.datum382.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140165)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38997, by decide⟩ ⟨38998, by decide⟩ ⟨38999, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140165) = [(38997, 2), (38998, 2), (38999, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum380 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum381 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum382 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q053.datum380 (mem194 Elkies28.K28Q053.datum380 hm0) ⟨38997, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum381 (mem194 Elkies28.K28Q053.datum381 hm1) ⟨38998, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum382 (mem194 Elkies28.K28Q053.datum382 hm2) ⟨38999, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140165

namespace Row140166
local instance : Fact (Nat.Prime 468059) := ⟨Elkies28.K28Q053.datum390.prime⟩
noncomputable def split : SplitData 468059 where
  t0 := Elkies28.K28Q053.datum390.translatedRoot
  t1 := Elkies28.K28Q053.datum391.translatedRoot
  t2 := Elkies28.K28Q053.datum392.translatedRoot
  exponent := Elkies28.K28Q053.datum390.exponent
  root0 := Elkies28.K28Q053.datum390.root
  root1 := Elkies28.K28Q053.datum391.root
  root2 := Elkies28.K28Q053.datum392.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140166)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39007, by decide⟩ ⟨39008, by decide⟩ ⟨39009, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140166) = [(39007, 2), (39008, 2), (39009, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum390 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum391 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum392 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q053.datum390 (mem195 Elkies28.K28Q053.datum390 hm0) ⟨39007, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum391 (mem195 Elkies28.K28Q053.datum391 hm1) ⟨39008, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum392 (mem195 Elkies28.K28Q053.datum392 hm2) ⟨39009, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140166

namespace Row140167
local instance : Fact (Nat.Prime 468121) := ⟨Elkies28.K28Q053.datum397.prime⟩
noncomputable def split : SplitData 468121 where
  t0 := Elkies28.K28Q053.datum397.translatedRoot
  t1 := Elkies28.K28Q053.datum398.translatedRoot
  t2 := Elkies28.K28Q053.datum399.translatedRoot
  exponent := Elkies28.K28Q053.datum397.exponent
  root0 := Elkies28.K28Q053.datum397.root
  root1 := Elkies28.K28Q053.datum398.root
  root2 := Elkies28.K28Q053.datum399.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140167)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39014, by decide⟩ ⟨39015, by decide⟩ ⟨39016, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140167) = [(39014, 2), (39015, 2), (39016, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum397 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum398 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum399 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q053.datum397 (mem195 Elkies28.K28Q053.datum397 hm0) ⟨39014, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum398 (mem195 Elkies28.K28Q053.datum398 hm1) ⟨39015, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum399 (mem195 Elkies28.K28Q053.datum399 hm2) ⟨39016, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140167

namespace Row140168
local instance : Fact (Nat.Prime 468133) := ⟨Elkies28.K28Q054.datum000.prime⟩
noncomputable def split : SplitData 468133 where
  t0 := Elkies28.K28Q054.datum000.translatedRoot
  t1 := Elkies28.K28Q054.datum001.translatedRoot
  t2 := Elkies28.K28Q054.datum002.translatedRoot
  exponent := Elkies28.K28Q054.datum000.exponent
  root0 := Elkies28.K28Q054.datum000.root
  root1 := Elkies28.K28Q054.datum001.root
  root2 := Elkies28.K28Q054.datum002.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140168)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39017, by decide⟩ ⟨39018, by decide⟩ ⟨39019, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140168) = [(39017, 2), (39018, 2), (39019, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum000 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum001 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum002 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q054.datum000 (mem195 Elkies28.K28Q054.datum000 hm0) ⟨39017, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum001 (mem195 Elkies28.K28Q054.datum001 hm1) ⟨39018, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum002 (mem195 Elkies28.K28Q054.datum002 hm2) ⟨39019, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140168

namespace Row140169
local instance : Fact (Nat.Prime 468271) := ⟨Elkies28.K28Q054.datum007.prime⟩
noncomputable def split : SplitData 468271 where
  t0 := Elkies28.K28Q054.datum007.translatedRoot
  t1 := Elkies28.K28Q054.datum008.translatedRoot
  t2 := Elkies28.K28Q054.datum009.translatedRoot
  exponent := Elkies28.K28Q054.datum007.exponent
  root0 := Elkies28.K28Q054.datum007.root
  root1 := Elkies28.K28Q054.datum008.root
  root2 := Elkies28.K28Q054.datum009.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140169)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39024, by decide⟩ ⟨39025, by decide⟩ ⟨39026, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140169) = [(39024, 2), (39025, 2), (39026, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum007 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum008 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum009 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q054.datum007 (mem195 Elkies28.K28Q054.datum007 hm0) ⟨39024, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum008 (mem195 Elkies28.K28Q054.datum008 hm1) ⟨39025, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum009 (mem195 Elkies28.K28Q054.datum009 hm2) ⟨39026, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140169

namespace Row140170
local instance : Fact (Nat.Prime 468389) := ⟨Elkies28.K28Q054.datum016.prime⟩
noncomputable def split : SplitData 468389 where
  t0 := Elkies28.K28Q054.datum016.translatedRoot
  t1 := Elkies28.K28Q054.datum017.translatedRoot
  t2 := Elkies28.K28Q054.datum018.translatedRoot
  exponent := Elkies28.K28Q054.datum016.exponent
  root0 := Elkies28.K28Q054.datum016.root
  root1 := Elkies28.K28Q054.datum017.root
  root2 := Elkies28.K28Q054.datum018.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140170)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39033, by decide⟩ ⟨39034, by decide⟩ ⟨39035, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140170) = [(39033, 2), (39034, 2), (39035, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum016 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum017 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum018 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q054.datum016 (mem195 Elkies28.K28Q054.datum016 hm0) ⟨39033, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum017 (mem195 Elkies28.K28Q054.datum017 hm1) ⟨39034, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum018 (mem195 Elkies28.K28Q054.datum018 hm2) ⟨39035, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140170

namespace Row140171
local instance : Fact (Nat.Prime 468463) := ⟨Elkies28.K28Q054.datum020.prime⟩
noncomputable def split : SplitData 468463 where
  t0 := Elkies28.K28Q054.datum020.translatedRoot
  t1 := Elkies28.K28Q054.datum021.translatedRoot
  t2 := Elkies28.K28Q054.datum022.translatedRoot
  exponent := Elkies28.K28Q054.datum020.exponent
  root0 := Elkies28.K28Q054.datum020.root
  root1 := Elkies28.K28Q054.datum021.root
  root2 := Elkies28.K28Q054.datum022.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140171)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39037, by decide⟩ ⟨39038, by decide⟩ ⟨39039, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140171) = [(39037, 2), (39038, 2), (39039, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum020 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum021 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum022 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q054.datum020 (mem195 Elkies28.K28Q054.datum020 hm0) ⟨39037, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum021 (mem195 Elkies28.K28Q054.datum021 hm1) ⟨39038, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum022 (mem195 Elkies28.K28Q054.datum022 hm2) ⟨39039, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140171

namespace Row140172
local instance : Fact (Nat.Prime 468619) := ⟨Elkies28.K28Q054.datum029.prime⟩
noncomputable def split : SplitData 468619 where
  t0 := Elkies28.K28Q054.datum029.translatedRoot
  t1 := Elkies28.K28Q054.datum030.translatedRoot
  t2 := Elkies28.K28Q054.datum031.translatedRoot
  exponent := Elkies28.K28Q054.datum029.exponent
  root0 := Elkies28.K28Q054.datum029.root
  root1 := Elkies28.K28Q054.datum030.root
  root2 := Elkies28.K28Q054.datum031.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140172)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39046, by decide⟩ ⟨39047, by decide⟩ ⟨39048, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140172) = [(39046, 2), (39047, 2), (39048, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum029 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum030 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum031 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q054.datum029 (mem195 Elkies28.K28Q054.datum029 hm0) ⟨39046, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum030 (mem195 Elkies28.K28Q054.datum030 hm1) ⟨39047, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum031 (mem195 Elkies28.K28Q054.datum031 hm2) ⟨39048, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140172

namespace Row140173
local instance : Fact (Nat.Prime 468661) := ⟨Elkies28.K28Q054.datum034.prime⟩
noncomputable def split : SplitData 468661 where
  t0 := Elkies28.K28Q054.datum034.translatedRoot
  t1 := Elkies28.K28Q054.datum035.translatedRoot
  t2 := Elkies28.K28Q054.datum036.translatedRoot
  exponent := Elkies28.K28Q054.datum034.exponent
  root0 := Elkies28.K28Q054.datum034.root
  root1 := Elkies28.K28Q054.datum035.root
  root2 := Elkies28.K28Q054.datum036.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140173)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39051, by decide⟩ ⟨39052, by decide⟩ ⟨39053, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140173) = [(39051, 2), (39052, 2), (39053, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum034 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum035 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum036 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q054.datum034 (mem195 Elkies28.K28Q054.datum034 hm0) ⟨39051, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum035 (mem195 Elkies28.K28Q054.datum035 hm1) ⟨39052, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum036 (mem195 Elkies28.K28Q054.datum036 hm2) ⟨39053, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140173

namespace Row140174
local instance : Fact (Nat.Prime 468703) := ⟨Elkies28.K28Q054.datum040.prime⟩
noncomputable def split : SplitData 468703 where
  t0 := Elkies28.K28Q054.datum040.translatedRoot
  t1 := Elkies28.K28Q054.datum041.translatedRoot
  t2 := Elkies28.K28Q054.datum042.translatedRoot
  exponent := Elkies28.K28Q054.datum040.exponent
  root0 := Elkies28.K28Q054.datum040.root
  root1 := Elkies28.K28Q054.datum041.root
  root2 := Elkies28.K28Q054.datum042.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140174)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39057, by decide⟩ ⟨39058, by decide⟩ ⟨39059, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140174) = [(39057, 2), (39058, 2), (39059, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum040 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum041 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum042 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q054.datum040 (mem195 Elkies28.K28Q054.datum040 hm0) ⟨39057, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum041 (mem195 Elkies28.K28Q054.datum041 hm1) ⟨39058, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum042 (mem195 Elkies28.K28Q054.datum042 hm2) ⟨39059, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140174

namespace Row140175
local instance : Fact (Nat.Prime 468773) := ⟨Elkies28.K28Q054.datum045.prime⟩
noncomputable def split : SplitData 468773 where
  t0 := Elkies28.K28Q054.datum045.translatedRoot
  t1 := Elkies28.K28Q054.datum046.translatedRoot
  t2 := Elkies28.K28Q054.datum047.translatedRoot
  exponent := Elkies28.K28Q054.datum045.exponent
  root0 := Elkies28.K28Q054.datum045.root
  root1 := Elkies28.K28Q054.datum046.root
  root2 := Elkies28.K28Q054.datum047.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140175)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39062, by decide⟩ ⟨39063, by decide⟩ ⟨39064, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140175) = [(39062, 2), (39063, 2), (39064, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum045 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum046 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum047 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q054.datum045 (mem195 Elkies28.K28Q054.datum045 hm0) ⟨39062, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum046 (mem195 Elkies28.K28Q054.datum046 hm1) ⟨39063, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum047 (mem195 Elkies28.K28Q054.datum047 hm2) ⟨39064, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140175

namespace Row140176
local instance : Fact (Nat.Prime 468899) := ⟨Elkies28.K28Q054.datum056.prime⟩
noncomputable def split : SplitData 468899 where
  t0 := Elkies28.K28Q054.datum056.translatedRoot
  t1 := Elkies28.K28Q054.datum057.translatedRoot
  t2 := Elkies28.K28Q054.datum058.translatedRoot
  exponent := Elkies28.K28Q054.datum056.exponent
  root0 := Elkies28.K28Q054.datum056.root
  root1 := Elkies28.K28Q054.datum057.root
  root2 := Elkies28.K28Q054.datum058.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140176)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39073, by decide⟩ ⟨39074, by decide⟩ ⟨39075, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140176) = [(39073, 2), (39074, 2), (39075, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum056 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum057 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum058 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q054.datum056 (mem195 Elkies28.K28Q054.datum056 hm0) ⟨39073, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum057 (mem195 Elkies28.K28Q054.datum057 hm1) ⟨39074, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum058 (mem195 Elkies28.K28Q054.datum058 hm2) ⟨39075, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140176

namespace Row140177
local instance : Fact (Nat.Prime 468913) := ⟨Elkies28.K28Q054.datum059.prime⟩
noncomputable def split : SplitData 468913 where
  t0 := Elkies28.K28Q054.datum059.translatedRoot
  t1 := Elkies28.K28Q054.datum060.translatedRoot
  t2 := Elkies28.K28Q054.datum061.translatedRoot
  exponent := Elkies28.K28Q054.datum059.exponent
  root0 := Elkies28.K28Q054.datum059.root
  root1 := Elkies28.K28Q054.datum060.root
  root2 := Elkies28.K28Q054.datum061.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140177)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39076, by decide⟩ ⟨39077, by decide⟩ ⟨39078, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140177) = [(39076, 2), (39077, 2), (39078, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum059 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum060 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum061 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q054.datum059 (mem195 Elkies28.K28Q054.datum059 hm0) ⟨39076, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum060 (mem195 Elkies28.K28Q054.datum060 hm1) ⟨39077, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum061 (mem195 Elkies28.K28Q054.datum061 hm2) ⟨39078, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140177

namespace Row140178
local instance : Fact (Nat.Prime 468953) := ⟨Elkies28.K28Q054.datum062.prime⟩
noncomputable def split : SplitData 468953 where
  t0 := Elkies28.K28Q054.datum062.translatedRoot
  t1 := Elkies28.K28Q054.datum063.translatedRoot
  t2 := Elkies28.K28Q054.datum064.translatedRoot
  exponent := Elkies28.K28Q054.datum062.exponent
  root0 := Elkies28.K28Q054.datum062.root
  root1 := Elkies28.K28Q054.datum063.root
  root2 := Elkies28.K28Q054.datum064.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140178)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39079, by decide⟩ ⟨39080, by decide⟩ ⟨39081, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140178) = [(39079, 2), (39080, 2), (39081, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum062 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum063 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum064 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q054.datum062 (mem195 Elkies28.K28Q054.datum062 hm0) ⟨39079, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum063 (mem195 Elkies28.K28Q054.datum063 hm1) ⟨39080, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum064 (mem195 Elkies28.K28Q054.datum064 hm2) ⟨39081, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140178

namespace Row140179
local instance : Fact (Nat.Prime 468983) := ⟨Elkies28.K28Q054.datum065.prime⟩
noncomputable def split : SplitData 468983 where
  t0 := Elkies28.K28Q054.datum065.translatedRoot
  t1 := Elkies28.K28Q054.datum066.translatedRoot
  t2 := Elkies28.K28Q054.datum067.translatedRoot
  exponent := Elkies28.K28Q054.datum065.exponent
  root0 := Elkies28.K28Q054.datum065.root
  root1 := Elkies28.K28Q054.datum066.root
  root2 := Elkies28.K28Q054.datum067.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140179)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39082, by decide⟩ ⟨39083, by decide⟩ ⟨39084, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140179) = [(39082, 2), (39083, 2), (39084, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum065 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum066 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum067 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q054.datum065 (mem195 Elkies28.K28Q054.datum065 hm0) ⟨39082, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum066 (mem195 Elkies28.K28Q054.datum066 hm1) ⟨39083, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum067 (mem195 Elkies28.K28Q054.datum067 hm2) ⟨39084, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140179

namespace Row140180
local instance : Fact (Nat.Prime 469009) := ⟨Elkies28.K28Q054.datum068.prime⟩
noncomputable def split : SplitData 469009 where
  t0 := Elkies28.K28Q054.datum068.translatedRoot
  t1 := Elkies28.K28Q054.datum069.translatedRoot
  t2 := Elkies28.K28Q054.datum070.translatedRoot
  exponent := Elkies28.K28Q054.datum068.exponent
  root0 := Elkies28.K28Q054.datum068.root
  root1 := Elkies28.K28Q054.datum069.root
  root2 := Elkies28.K28Q054.datum070.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140180)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39085, by decide⟩ ⟨39086, by decide⟩ ⟨39087, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140180) = [(39085, 2), (39086, 2), (39087, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum068 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum069 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum070 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q054.datum068 (mem195 Elkies28.K28Q054.datum068 hm0) ⟨39085, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum069 (mem195 Elkies28.K28Q054.datum069 hm1) ⟨39086, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum070 (mem195 Elkies28.K28Q054.datum070 hm2) ⟨39087, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140180

namespace Row140181
local instance : Fact (Nat.Prime 469127) := ⟨Elkies28.K28Q054.datum076.prime⟩
noncomputable def split : SplitData 469127 where
  t0 := Elkies28.K28Q054.datum076.translatedRoot
  t1 := Elkies28.K28Q054.datum077.translatedRoot
  t2 := Elkies28.K28Q054.datum078.translatedRoot
  exponent := Elkies28.K28Q054.datum076.exponent
  root0 := Elkies28.K28Q054.datum076.root
  root1 := Elkies28.K28Q054.datum077.root
  root2 := Elkies28.K28Q054.datum078.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140181)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39093, by decide⟩ ⟨39094, by decide⟩ ⟨39095, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140181) = [(39093, 2), (39094, 2), (39095, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum076 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum077 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum078 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q054.datum076 (mem195 Elkies28.K28Q054.datum076 hm0) ⟨39093, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum077 (mem195 Elkies28.K28Q054.datum077 hm1) ⟨39094, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum078 (mem195 Elkies28.K28Q054.datum078 hm2) ⟨39095, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140181

namespace Row140182
local instance : Fact (Nat.Prime 469229) := ⟨Elkies28.K28Q054.datum084.prime⟩
noncomputable def split : SplitData 469229 where
  t0 := Elkies28.K28Q054.datum084.translatedRoot
  t1 := Elkies28.K28Q054.datum085.translatedRoot
  t2 := Elkies28.K28Q054.datum086.translatedRoot
  exponent := Elkies28.K28Q054.datum084.exponent
  root0 := Elkies28.K28Q054.datum084.root
  root1 := Elkies28.K28Q054.datum085.root
  root2 := Elkies28.K28Q054.datum086.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140182)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39101, by decide⟩ ⟨39102, by decide⟩ ⟨39103, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140182) = [(39101, 2), (39102, 2), (39103, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum084 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum085 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum086 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q054.datum084 (mem195 Elkies28.K28Q054.datum084 hm0) ⟨39101, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum085 (mem195 Elkies28.K28Q054.datum085 hm1) ⟨39102, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum086 (mem195 Elkies28.K28Q054.datum086 hm2) ⟨39103, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140182

namespace Row140183
local instance : Fact (Nat.Prime 469303) := ⟨Elkies28.K28Q054.datum091.prime⟩
noncomputable def split : SplitData 469303 where
  t0 := Elkies28.K28Q054.datum091.translatedRoot
  t1 := Elkies28.K28Q054.datum092.translatedRoot
  t2 := Elkies28.K28Q054.datum093.translatedRoot
  exponent := Elkies28.K28Q054.datum091.exponent
  root0 := Elkies28.K28Q054.datum091.root
  root1 := Elkies28.K28Q054.datum092.root
  root2 := Elkies28.K28Q054.datum093.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140183)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39108, by decide⟩ ⟨39109, by decide⟩ ⟨39110, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140183) = [(39108, 2), (39109, 2), (39110, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum091 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum092 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum093 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q054.datum091 (mem195 Elkies28.K28Q054.datum091 hm0) ⟨39108, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum092 (mem195 Elkies28.K28Q054.datum092 hm1) ⟨39109, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum093 (mem195 Elkies28.K28Q054.datum093 hm2) ⟨39110, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140183

namespace Row140184
local instance : Fact (Nat.Prime 469369) := ⟨Elkies28.K28Q054.datum098.prime⟩
noncomputable def split : SplitData 469369 where
  t0 := Elkies28.K28Q054.datum098.translatedRoot
  t1 := Elkies28.K28Q054.datum099.translatedRoot
  t2 := Elkies28.K28Q054.datum100.translatedRoot
  exponent := Elkies28.K28Q054.datum098.exponent
  root0 := Elkies28.K28Q054.datum098.root
  root1 := Elkies28.K28Q054.datum099.root
  root2 := Elkies28.K28Q054.datum100.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140184)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39115, by decide⟩ ⟨39116, by decide⟩ ⟨39117, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140184) = [(39115, 2), (39116, 2), (39117, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum098 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum099 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum100 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q054.datum098 (mem195 Elkies28.K28Q054.datum098 hm0) ⟨39115, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum099 (mem195 Elkies28.K28Q054.datum099 hm1) ⟨39116, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum100 (mem195 Elkies28.K28Q054.datum100 hm2) ⟨39117, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140184

namespace Row140185
local instance : Fact (Nat.Prime 469541) := ⟨Elkies28.K28Q054.datum105.prime⟩
noncomputable def split : SplitData 469541 where
  t0 := Elkies28.K28Q054.datum105.translatedRoot
  t1 := Elkies28.K28Q054.datum106.translatedRoot
  t2 := Elkies28.K28Q054.datum107.translatedRoot
  exponent := Elkies28.K28Q054.datum105.exponent
  root0 := Elkies28.K28Q054.datum105.root
  root1 := Elkies28.K28Q054.datum106.root
  root2 := Elkies28.K28Q054.datum107.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140185)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39122, by decide⟩ ⟨39123, by decide⟩ ⟨39124, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140185) = [(39122, 2), (39123, 2), (39124, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum105 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum106 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum107 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q054.datum105 (mem195 Elkies28.K28Q054.datum105 hm0) ⟨39122, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum106 (mem195 Elkies28.K28Q054.datum106 hm1) ⟨39123, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum107 (mem195 Elkies28.K28Q054.datum107 hm2) ⟨39124, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140185

namespace Row140186
local instance : Fact (Nat.Prime 469673) := ⟨Elkies28.K28Q054.datum112.prime⟩
noncomputable def split : SplitData 469673 where
  t0 := Elkies28.K28Q054.datum112.translatedRoot
  t1 := Elkies28.K28Q054.datum113.translatedRoot
  t2 := Elkies28.K28Q054.datum114.translatedRoot
  exponent := Elkies28.K28Q054.datum112.exponent
  root0 := Elkies28.K28Q054.datum112.root
  root1 := Elkies28.K28Q054.datum113.root
  root2 := Elkies28.K28Q054.datum114.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140186)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39129, by decide⟩ ⟨39130, by decide⟩ ⟨39131, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140186) = [(39129, 2), (39130, 2), (39131, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum112 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum113 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum114 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q054.datum112 (mem195 Elkies28.K28Q054.datum112 hm0) ⟨39129, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum113 (mem195 Elkies28.K28Q054.datum113 hm1) ⟨39130, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum114 (mem195 Elkies28.K28Q054.datum114 hm2) ⟨39131, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140186

namespace Row140187
local instance : Fact (Nat.Prime 469717) := ⟨Elkies28.K28Q054.datum115.prime⟩
noncomputable def split : SplitData 469717 where
  t0 := Elkies28.K28Q054.datum115.translatedRoot
  t1 := Elkies28.K28Q054.datum116.translatedRoot
  t2 := Elkies28.K28Q054.datum117.translatedRoot
  exponent := Elkies28.K28Q054.datum115.exponent
  root0 := Elkies28.K28Q054.datum115.root
  root1 := Elkies28.K28Q054.datum116.root
  root2 := Elkies28.K28Q054.datum117.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140187)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39132, by decide⟩ ⟨39133, by decide⟩ ⟨39134, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140187) = [(39132, 2), (39133, 2), (39134, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum115 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum116 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum117 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q054.datum115 (mem195 Elkies28.K28Q054.datum115 hm0) ⟨39132, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum116 (mem195 Elkies28.K28Q054.datum116 hm1) ⟨39133, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum117 (mem195 Elkies28.K28Q054.datum117 hm2) ⟨39134, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140187

namespace Row140188
local instance : Fact (Nat.Prime 469849) := ⟨Elkies28.K28Q054.datum125.prime⟩
noncomputable def split : SplitData 469849 where
  t0 := Elkies28.K28Q054.datum125.translatedRoot
  t1 := Elkies28.K28Q054.datum126.translatedRoot
  t2 := Elkies28.K28Q054.datum127.translatedRoot
  exponent := Elkies28.K28Q054.datum125.exponent
  root0 := Elkies28.K28Q054.datum125.root
  root1 := Elkies28.K28Q054.datum126.root
  root2 := Elkies28.K28Q054.datum127.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140188)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39142, by decide⟩ ⟨39143, by decide⟩ ⟨39144, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140188) = [(39142, 2), (39143, 2), (39144, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum125 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum126 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum127 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q054.datum125 (mem195 Elkies28.K28Q054.datum125 hm0) ⟨39142, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum126 (mem195 Elkies28.K28Q054.datum126 hm1) ⟨39143, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum127 (mem195 Elkies28.K28Q054.datum127 hm2) ⟨39144, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140188

namespace Row140189
local instance : Fact (Nat.Prime 469877) := ⟨Elkies28.K28Q054.datum128.prime⟩
noncomputable def split : SplitData 469877 where
  t0 := Elkies28.K28Q054.datum128.translatedRoot
  t1 := Elkies28.K28Q054.datum129.translatedRoot
  t2 := Elkies28.K28Q054.datum130.translatedRoot
  exponent := Elkies28.K28Q054.datum128.exponent
  root0 := Elkies28.K28Q054.datum128.root
  root1 := Elkies28.K28Q054.datum129.root
  root2 := Elkies28.K28Q054.datum130.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140189)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39145, by decide⟩ ⟨39146, by decide⟩ ⟨39147, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140189) = [(39145, 2), (39146, 2), (39147, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum128 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum129 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum130 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q054.datum128 (mem195 Elkies28.K28Q054.datum128 hm0) ⟨39145, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum129 (mem195 Elkies28.K28Q054.datum129 hm1) ⟨39146, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum130 (mem195 Elkies28.K28Q054.datum130 hm2) ⟨39147, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140189

namespace Row140190
local instance : Fact (Nat.Prime 469939) := ⟨Elkies28.K28Q054.datum132.prime⟩
noncomputable def split : SplitData 469939 where
  t0 := Elkies28.K28Q054.datum132.translatedRoot
  t1 := Elkies28.K28Q054.datum133.translatedRoot
  t2 := Elkies28.K28Q054.datum134.translatedRoot
  exponent := Elkies28.K28Q054.datum132.exponent
  root0 := Elkies28.K28Q054.datum132.root
  root1 := Elkies28.K28Q054.datum133.root
  root2 := Elkies28.K28Q054.datum134.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140190)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39149, by decide⟩ ⟨39150, by decide⟩ ⟨39151, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140190) = [(39149, 2), (39150, 2), (39151, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum132 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum133 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum134 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q054.datum132 (mem195 Elkies28.K28Q054.datum132 hm0) ⟨39149, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum133 (mem195 Elkies28.K28Q054.datum133 hm1) ⟨39150, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum134 (mem195 Elkies28.K28Q054.datum134 hm2) ⟨39151, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140190

namespace Row140191
local instance : Fact (Nat.Prime 470059) := ⟨Elkies28.K28Q054.datum137.prime⟩
noncomputable def split : SplitData 470059 where
  t0 := Elkies28.K28Q054.datum137.translatedRoot
  t1 := Elkies28.K28Q054.datum138.translatedRoot
  t2 := Elkies28.K28Q054.datum139.translatedRoot
  exponent := Elkies28.K28Q054.datum137.exponent
  root0 := Elkies28.K28Q054.datum137.root
  root1 := Elkies28.K28Q054.datum138.root
  root2 := Elkies28.K28Q054.datum139.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140191)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39154, by decide⟩ ⟨39155, by decide⟩ ⟨39156, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140191) = [(39154, 2), (39155, 2), (39156, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum137 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum138 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum139 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q054.datum137 (mem195 Elkies28.K28Q054.datum137 hm0) ⟨39154, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum138 (mem195 Elkies28.K28Q054.datum138 hm1) ⟨39155, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum139 (mem195 Elkies28.K28Q054.datum139 hm2) ⟨39156, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140191

namespace Row140192
local instance : Fact (Nat.Prime 470081) := ⟨Elkies28.K28Q054.datum140.prime⟩
noncomputable def split : SplitData 470081 where
  t0 := Elkies28.K28Q054.datum140.translatedRoot
  t1 := Elkies28.K28Q054.datum141.translatedRoot
  t2 := Elkies28.K28Q054.datum142.translatedRoot
  exponent := Elkies28.K28Q054.datum140.exponent
  root0 := Elkies28.K28Q054.datum140.root
  root1 := Elkies28.K28Q054.datum141.root
  root2 := Elkies28.K28Q054.datum142.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140192)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39157, by decide⟩ ⟨39158, by decide⟩ ⟨39159, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140192) = [(39157, 2), (39158, 2), (39159, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum140 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum141 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum142 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q054.datum140 (mem195 Elkies28.K28Q054.datum140 hm0) ⟨39157, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum141 (mem195 Elkies28.K28Q054.datum141 hm1) ⟨39158, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum142 (mem195 Elkies28.K28Q054.datum142 hm2) ⟨39159, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140192

namespace Row140193
local instance : Fact (Nat.Prime 470087) := ⟨Elkies28.K28Q054.datum144.prime⟩
noncomputable def split : SplitData 470087 where
  t0 := Elkies28.K28Q054.datum144.translatedRoot
  t1 := Elkies28.K28Q054.datum145.translatedRoot
  t2 := Elkies28.K28Q054.datum146.translatedRoot
  exponent := Elkies28.K28Q054.datum144.exponent
  root0 := Elkies28.K28Q054.datum144.root
  root1 := Elkies28.K28Q054.datum145.root
  root2 := Elkies28.K28Q054.datum146.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140193)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39161, by decide⟩ ⟨39162, by decide⟩ ⟨39163, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140193) = [(39161, 2), (39162, 2), (39163, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum144 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum145 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum146 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q054.datum144 (mem195 Elkies28.K28Q054.datum144 hm0) ⟨39161, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum145 (mem195 Elkies28.K28Q054.datum145 hm1) ⟨39162, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum146 (mem195 Elkies28.K28Q054.datum146 hm2) ⟨39163, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140193

namespace Row140194
local instance : Fact (Nat.Prime 470167) := ⟨Elkies28.K28Q054.datum148.prime⟩
noncomputable def split : SplitData 470167 where
  t0 := Elkies28.K28Q054.datum148.translatedRoot
  t1 := Elkies28.K28Q054.datum149.translatedRoot
  t2 := Elkies28.K28Q054.datum150.translatedRoot
  exponent := Elkies28.K28Q054.datum148.exponent
  root0 := Elkies28.K28Q054.datum148.root
  root1 := Elkies28.K28Q054.datum149.root
  root2 := Elkies28.K28Q054.datum150.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140194)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39165, by decide⟩ ⟨39166, by decide⟩ ⟨39167, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140194) = [(39165, 2), (39166, 2), (39167, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum148 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum149 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum150 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q054.datum148 (mem195 Elkies28.K28Q054.datum148 hm0) ⟨39165, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum149 (mem195 Elkies28.K28Q054.datum149 hm1) ⟨39166, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum150 (mem195 Elkies28.K28Q054.datum150 hm2) ⟨39167, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140194

namespace Row140195
local instance : Fact (Nat.Prime 470179) := ⟨Elkies28.K28Q054.datum151.prime⟩
noncomputable def split : SplitData 470179 where
  t0 := Elkies28.K28Q054.datum151.translatedRoot
  t1 := Elkies28.K28Q054.datum152.translatedRoot
  t2 := Elkies28.K28Q054.datum153.translatedRoot
  exponent := Elkies28.K28Q054.datum151.exponent
  root0 := Elkies28.K28Q054.datum151.root
  root1 := Elkies28.K28Q054.datum152.root
  root2 := Elkies28.K28Q054.datum153.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140195)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39168, by decide⟩ ⟨39169, by decide⟩ ⟨39170, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140195) = [(39168, 2), (39169, 2), (39170, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum151 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum152 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum153 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q054.datum151 (mem195 Elkies28.K28Q054.datum151 hm0) ⟨39168, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum152 (mem195 Elkies28.K28Q054.datum152 hm1) ⟨39169, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum153 (mem195 Elkies28.K28Q054.datum153 hm2) ⟨39170, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140195

namespace Row140196
local instance : Fact (Nat.Prime 470201) := ⟨Elkies28.K28Q054.datum154.prime⟩
noncomputable def split : SplitData 470201 where
  t0 := Elkies28.K28Q054.datum154.translatedRoot
  t1 := Elkies28.K28Q054.datum155.translatedRoot
  t2 := Elkies28.K28Q054.datum156.translatedRoot
  exponent := Elkies28.K28Q054.datum154.exponent
  root0 := Elkies28.K28Q054.datum154.root
  root1 := Elkies28.K28Q054.datum155.root
  root2 := Elkies28.K28Q054.datum156.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140196)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39171, by decide⟩ ⟨39172, by decide⟩ ⟨39173, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140196) = [(39171, 2), (39172, 2), (39173, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum154 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum155 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum156 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q054.datum154 (mem195 Elkies28.K28Q054.datum154 hm0) ⟨39171, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum155 (mem195 Elkies28.K28Q054.datum155 hm1) ⟨39172, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum156 (mem195 Elkies28.K28Q054.datum156 hm2) ⟨39173, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140196

namespace Row140197
local instance : Fact (Nat.Prime 470213) := ⟨Elkies28.K28Q054.datum158.prime⟩
noncomputable def split : SplitData 470213 where
  t0 := Elkies28.K28Q054.datum158.translatedRoot
  t1 := Elkies28.K28Q054.datum159.translatedRoot
  t2 := Elkies28.K28Q054.datum160.translatedRoot
  exponent := Elkies28.K28Q054.datum158.exponent
  root0 := Elkies28.K28Q054.datum158.root
  root1 := Elkies28.K28Q054.datum159.root
  root2 := Elkies28.K28Q054.datum160.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140197)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39175, by decide⟩ ⟨39176, by decide⟩ ⟨39177, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140197) = [(39175, 2), (39176, 2), (39177, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum158 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum159 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum160 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q054.datum158 (mem195 Elkies28.K28Q054.datum158 hm0) ⟨39175, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum159 (mem195 Elkies28.K28Q054.datum159 hm1) ⟨39176, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum160 (mem195 Elkies28.K28Q054.datum160 hm2) ⟨39177, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140197

namespace Row140198
local instance : Fact (Nat.Prime 470227) := ⟨Elkies28.K28Q054.datum161.prime⟩
noncomputable def split : SplitData 470227 where
  t0 := Elkies28.K28Q054.datum161.translatedRoot
  t1 := Elkies28.K28Q054.datum162.translatedRoot
  t2 := Elkies28.K28Q054.datum163.translatedRoot
  exponent := Elkies28.K28Q054.datum161.exponent
  root0 := Elkies28.K28Q054.datum161.root
  root1 := Elkies28.K28Q054.datum162.root
  root2 := Elkies28.K28Q054.datum163.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140198)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39178, by decide⟩ ⟨39179, by decide⟩ ⟨39180, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140198) = [(39178, 2), (39179, 2), (39180, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum161 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum162 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum163 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q054.datum161 (mem195 Elkies28.K28Q054.datum161 hm0) ⟨39178, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum162 (mem195 Elkies28.K28Q054.datum162 hm1) ⟨39179, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum163 (mem195 Elkies28.K28Q054.datum163 hm2) ⟨39180, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140198

namespace Row140199
local instance : Fact (Nat.Prime 470263) := ⟨Elkies28.K28Q054.datum165.prime⟩
noncomputable def split : SplitData 470263 where
  t0 := Elkies28.K28Q054.datum165.translatedRoot
  t1 := Elkies28.K28Q054.datum166.translatedRoot
  t2 := Elkies28.K28Q054.datum167.translatedRoot
  exponent := Elkies28.K28Q054.datum165.exponent
  root0 := Elkies28.K28Q054.datum165.root
  root1 := Elkies28.K28Q054.datum166.root
  root2 := Elkies28.K28Q054.datum167.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140199)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39182, by decide⟩ ⟨39183, by decide⟩ ⟨39184, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140199) = [(39182, 2), (39183, 2), (39184, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum165 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum166 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum167 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q054.datum165 (mem195 Elkies28.K28Q054.datum165 hm0) ⟨39182, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum166 (mem195 Elkies28.K28Q054.datum166 hm1) ⟨39183, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum167 (mem195 Elkies28.K28Q054.datum167 hm2) ⟨39184, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140199

namespace Row140200
local instance : Fact (Nat.Prime 470279) := ⟨Elkies28.K28Q054.datum168.prime⟩
noncomputable def split : SplitData 470279 where
  t0 := Elkies28.K28Q054.datum168.translatedRoot
  t1 := Elkies28.K28Q054.datum169.translatedRoot
  t2 := Elkies28.K28Q054.datum170.translatedRoot
  exponent := Elkies28.K28Q054.datum168.exponent
  root0 := Elkies28.K28Q054.datum168.root
  root1 := Elkies28.K28Q054.datum169.root
  root2 := Elkies28.K28Q054.datum170.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140200)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39185, by decide⟩ ⟨39186, by decide⟩ ⟨39187, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140200) = [(39185, 2), (39186, 2), (39187, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum168 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum169 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum170 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q054.datum168 (mem195 Elkies28.K28Q054.datum168 hm0) ⟨39185, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum169 (mem195 Elkies28.K28Q054.datum169 hm1) ⟨39186, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum170 (mem195 Elkies28.K28Q054.datum170 hm2) ⟨39187, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140200

namespace Row140201
local instance : Fact (Nat.Prime 470297) := ⟨Elkies28.K28Q054.datum171.prime⟩
noncomputable def split : SplitData 470297 where
  t0 := Elkies28.K28Q054.datum171.translatedRoot
  t1 := Elkies28.K28Q054.datum172.translatedRoot
  t2 := Elkies28.K28Q054.datum173.translatedRoot
  exponent := Elkies28.K28Q054.datum171.exponent
  root0 := Elkies28.K28Q054.datum171.root
  root1 := Elkies28.K28Q054.datum172.root
  root2 := Elkies28.K28Q054.datum173.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140201)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39188, by decide⟩ ⟨39189, by decide⟩ ⟨39190, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140201) = [(39188, 2), (39189, 2), (39190, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum171 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum172 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum173 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q054.datum171 (mem195 Elkies28.K28Q054.datum171 hm0) ⟨39188, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum172 (mem195 Elkies28.K28Q054.datum172 hm1) ⟨39189, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum173 (mem195 Elkies28.K28Q054.datum173 hm2) ⟨39190, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140201

namespace Row140202
local instance : Fact (Nat.Prime 470389) := ⟨Elkies28.K28Q054.datum178.prime⟩
noncomputable def split : SplitData 470389 where
  t0 := Elkies28.K28Q054.datum178.translatedRoot
  t1 := Elkies28.K28Q054.datum179.translatedRoot
  t2 := Elkies28.K28Q054.datum180.translatedRoot
  exponent := Elkies28.K28Q054.datum178.exponent
  root0 := Elkies28.K28Q054.datum178.root
  root1 := Elkies28.K28Q054.datum179.root
  root2 := Elkies28.K28Q054.datum180.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140202)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39195, by decide⟩ ⟨39196, by decide⟩ ⟨39197, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140202) = [(39195, 2), (39196, 2), (39197, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum178 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum179 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum180 ∈ Elkies28.K28C195.rawData := by simp [Elkies28.K28C195.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q054.datum178 (mem195 Elkies28.K28Q054.datum178 hm0) ⟨39195, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum179 (mem195 Elkies28.K28Q054.datum179 hm1) ⟨39196, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum180 (mem195 Elkies28.K28Q054.datum180 hm2) ⟨39197, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140202

namespace Row140203
local instance : Fact (Nat.Prime 470521) := ⟨Elkies28.K28Q054.datum189.prime⟩
noncomputable def split : SplitData 470521 where
  t0 := Elkies28.K28Q054.datum189.translatedRoot
  t1 := Elkies28.K28Q054.datum190.translatedRoot
  t2 := Elkies28.K28Q054.datum191.translatedRoot
  exponent := Elkies28.K28Q054.datum189.exponent
  root0 := Elkies28.K28Q054.datum189.root
  root1 := Elkies28.K28Q054.datum190.root
  root2 := Elkies28.K28Q054.datum191.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140203)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39206, by decide⟩ ⟨39207, by decide⟩ ⟨39208, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140203) = [(39206, 2), (39207, 2), (39208, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum189 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum190 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum191 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q054.datum189 (mem196 Elkies28.K28Q054.datum189 hm0) ⟨39206, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum190 (mem196 Elkies28.K28Q054.datum190 hm1) ⟨39207, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum191 (mem196 Elkies28.K28Q054.datum191 hm2) ⟨39208, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140203

namespace Row140204
local instance : Fact (Nat.Prime 470539) := ⟨Elkies28.K28Q054.datum192.prime⟩
noncomputable def split : SplitData 470539 where
  t0 := Elkies28.K28Q054.datum192.translatedRoot
  t1 := Elkies28.K28Q054.datum193.translatedRoot
  t2 := Elkies28.K28Q054.datum194.translatedRoot
  exponent := Elkies28.K28Q054.datum192.exponent
  root0 := Elkies28.K28Q054.datum192.root
  root1 := Elkies28.K28Q054.datum193.root
  root2 := Elkies28.K28Q054.datum194.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140204)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39209, by decide⟩ ⟨39210, by decide⟩ ⟨39211, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140204) = [(39209, 2), (39210, 2), (39211, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum192 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum193 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum194 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q054.datum192 (mem196 Elkies28.K28Q054.datum192 hm0) ⟨39209, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum193 (mem196 Elkies28.K28Q054.datum193 hm1) ⟨39210, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum194 (mem196 Elkies28.K28Q054.datum194 hm2) ⟨39211, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140204

namespace Row140205
local instance : Fact (Nat.Prime 470663) := ⟨Elkies28.K28Q054.datum202.prime⟩
noncomputable def split : SplitData 470663 where
  t0 := Elkies28.K28Q054.datum202.translatedRoot
  t1 := Elkies28.K28Q054.datum203.translatedRoot
  t2 := Elkies28.K28Q054.datum204.translatedRoot
  exponent := Elkies28.K28Q054.datum202.exponent
  root0 := Elkies28.K28Q054.datum202.root
  root1 := Elkies28.K28Q054.datum203.root
  root2 := Elkies28.K28Q054.datum204.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140205)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39219, by decide⟩ ⟨39220, by decide⟩ ⟨39221, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140205) = [(39219, 2), (39220, 2), (39221, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum202 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum203 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum204 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q054.datum202 (mem196 Elkies28.K28Q054.datum202 hm0) ⟨39219, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum203 (mem196 Elkies28.K28Q054.datum203 hm1) ⟨39220, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum204 (mem196 Elkies28.K28Q054.datum204 hm2) ⟨39221, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140205

namespace Row140206
local instance : Fact (Nat.Prime 470711) := ⟨Elkies28.K28Q054.datum206.prime⟩
noncomputable def split : SplitData 470711 where
  t0 := Elkies28.K28Q054.datum206.translatedRoot
  t1 := Elkies28.K28Q054.datum207.translatedRoot
  t2 := Elkies28.K28Q054.datum208.translatedRoot
  exponent := Elkies28.K28Q054.datum206.exponent
  root0 := Elkies28.K28Q054.datum206.root
  root1 := Elkies28.K28Q054.datum207.root
  root2 := Elkies28.K28Q054.datum208.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140206)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39223, by decide⟩ ⟨39224, by decide⟩ ⟨39225, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140206) = [(39223, 2), (39224, 2), (39225, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum206 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum207 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum208 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q054.datum206 (mem196 Elkies28.K28Q054.datum206 hm0) ⟨39223, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum207 (mem196 Elkies28.K28Q054.datum207 hm1) ⟨39224, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum208 (mem196 Elkies28.K28Q054.datum208 hm2) ⟨39225, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140206

namespace Row140207
local instance : Fact (Nat.Prime 470831) := ⟨Elkies28.K28Q054.datum214.prime⟩
noncomputable def split : SplitData 470831 where
  t0 := Elkies28.K28Q054.datum214.translatedRoot
  t1 := Elkies28.K28Q054.datum215.translatedRoot
  t2 := Elkies28.K28Q054.datum216.translatedRoot
  exponent := Elkies28.K28Q054.datum214.exponent
  root0 := Elkies28.K28Q054.datum214.root
  root1 := Elkies28.K28Q054.datum215.root
  root2 := Elkies28.K28Q054.datum216.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140207)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39231, by decide⟩ ⟨39232, by decide⟩ ⟨39233, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140207) = [(39231, 2), (39232, 2), (39233, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum214 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum215 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum216 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q054.datum214 (mem196 Elkies28.K28Q054.datum214 hm0) ⟨39231, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum215 (mem196 Elkies28.K28Q054.datum215 hm1) ⟨39232, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum216 (mem196 Elkies28.K28Q054.datum216 hm2) ⟨39233, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140207

namespace Row140208
local instance : Fact (Nat.Prime 470881) := ⟨Elkies28.K28Q054.datum219.prime⟩
noncomputable def split : SplitData 470881 where
  t0 := Elkies28.K28Q054.datum219.translatedRoot
  t1 := Elkies28.K28Q054.datum220.translatedRoot
  t2 := Elkies28.K28Q054.datum221.translatedRoot
  exponent := Elkies28.K28Q054.datum219.exponent
  root0 := Elkies28.K28Q054.datum219.root
  root1 := Elkies28.K28Q054.datum220.root
  root2 := Elkies28.K28Q054.datum221.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140208)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39236, by decide⟩ ⟨39237, by decide⟩ ⟨39238, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140208) = [(39236, 2), (39237, 2), (39238, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum219 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum220 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum221 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q054.datum219 (mem196 Elkies28.K28Q054.datum219 hm0) ⟨39236, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum220 (mem196 Elkies28.K28Q054.datum220 hm1) ⟨39237, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum221 (mem196 Elkies28.K28Q054.datum221 hm2) ⟨39238, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140208

namespace Row140209
local instance : Fact (Nat.Prime 470891) := ⟨Elkies28.K28Q054.datum223.prime⟩
noncomputable def split : SplitData 470891 where
  t0 := Elkies28.K28Q054.datum223.translatedRoot
  t1 := Elkies28.K28Q054.datum224.translatedRoot
  t2 := Elkies28.K28Q054.datum225.translatedRoot
  exponent := Elkies28.K28Q054.datum223.exponent
  root0 := Elkies28.K28Q054.datum223.root
  root1 := Elkies28.K28Q054.datum224.root
  root2 := Elkies28.K28Q054.datum225.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140209)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39240, by decide⟩ ⟨39241, by decide⟩ ⟨39242, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140209) = [(39240, 2), (39241, 2), (39242, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum223 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum224 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum225 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q054.datum223 (mem196 Elkies28.K28Q054.datum223 hm0) ⟨39240, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum224 (mem196 Elkies28.K28Q054.datum224 hm1) ⟨39241, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum225 (mem196 Elkies28.K28Q054.datum225 hm2) ⟨39242, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140209

namespace Row140210
local instance : Fact (Nat.Prime 471173) := ⟨Elkies28.K28Q054.datum238.prime⟩
noncomputable def split : SplitData 471173 where
  t0 := Elkies28.K28Q054.datum238.translatedRoot
  t1 := Elkies28.K28Q054.datum239.translatedRoot
  t2 := Elkies28.K28Q054.datum240.translatedRoot
  exponent := Elkies28.K28Q054.datum238.exponent
  root0 := Elkies28.K28Q054.datum238.root
  root1 := Elkies28.K28Q054.datum239.root
  root2 := Elkies28.K28Q054.datum240.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140210)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39255, by decide⟩ ⟨39256, by decide⟩ ⟨39257, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140210) = [(39255, 2), (39256, 2), (39257, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum238 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum239 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum240 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q054.datum238 (mem196 Elkies28.K28Q054.datum238 hm0) ⟨39255, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum239 (mem196 Elkies28.K28Q054.datum239 hm1) ⟨39256, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum240 (mem196 Elkies28.K28Q054.datum240 hm2) ⟨39257, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140210

namespace Row140211
local instance : Fact (Nat.Prime 471193) := ⟨Elkies28.K28Q054.datum243.prime⟩
noncomputable def split : SplitData 471193 where
  t0 := Elkies28.K28Q054.datum243.translatedRoot
  t1 := Elkies28.K28Q054.datum244.translatedRoot
  t2 := Elkies28.K28Q054.datum245.translatedRoot
  exponent := Elkies28.K28Q054.datum243.exponent
  root0 := Elkies28.K28Q054.datum243.root
  root1 := Elkies28.K28Q054.datum244.root
  root2 := Elkies28.K28Q054.datum245.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140211)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39260, by decide⟩ ⟨39261, by decide⟩ ⟨39262, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140211) = [(39260, 2), (39261, 2), (39262, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum243 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum244 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum245 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q054.datum243 (mem196 Elkies28.K28Q054.datum243 hm0) ⟨39260, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum244 (mem196 Elkies28.K28Q054.datum244 hm1) ⟨39261, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum245 (mem196 Elkies28.K28Q054.datum245 hm2) ⟨39262, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140211

namespace Row140212
local instance : Fact (Nat.Prime 471391) := ⟨Elkies28.K28Q054.datum254.prime⟩
noncomputable def split : SplitData 471391 where
  t0 := Elkies28.K28Q054.datum254.translatedRoot
  t1 := Elkies28.K28Q054.datum255.translatedRoot
  t2 := Elkies28.K28Q054.datum256.translatedRoot
  exponent := Elkies28.K28Q054.datum254.exponent
  root0 := Elkies28.K28Q054.datum254.root
  root1 := Elkies28.K28Q054.datum255.root
  root2 := Elkies28.K28Q054.datum256.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140212)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39271, by decide⟩ ⟨39272, by decide⟩ ⟨39273, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140212) = [(39271, 2), (39272, 2), (39273, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum254 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum255 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum256 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q054.datum254 (mem196 Elkies28.K28Q054.datum254 hm0) ⟨39271, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum255 (mem196 Elkies28.K28Q054.datum255 hm1) ⟨39272, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum256 (mem196 Elkies28.K28Q054.datum256 hm2) ⟨39273, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140212

namespace Row140213
local instance : Fact (Nat.Prime 471407) := ⟨Elkies28.K28Q054.datum257.prime⟩
noncomputable def split : SplitData 471407 where
  t0 := Elkies28.K28Q054.datum257.translatedRoot
  t1 := Elkies28.K28Q054.datum258.translatedRoot
  t2 := Elkies28.K28Q054.datum259.translatedRoot
  exponent := Elkies28.K28Q054.datum257.exponent
  root0 := Elkies28.K28Q054.datum257.root
  root1 := Elkies28.K28Q054.datum258.root
  root2 := Elkies28.K28Q054.datum259.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140213)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39274, by decide⟩ ⟨39275, by decide⟩ ⟨39276, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140213) = [(39274, 2), (39275, 2), (39276, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum257 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum258 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum259 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q054.datum257 (mem196 Elkies28.K28Q054.datum257 hm0) ⟨39274, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum258 (mem196 Elkies28.K28Q054.datum258 hm1) ⟨39275, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum259 (mem196 Elkies28.K28Q054.datum259 hm2) ⟨39276, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140213

namespace Row140214
local instance : Fact (Nat.Prime 471503) := ⟨Elkies28.K28Q054.datum264.prime⟩
noncomputable def split : SplitData 471503 where
  t0 := Elkies28.K28Q054.datum264.translatedRoot
  t1 := Elkies28.K28Q054.datum265.translatedRoot
  t2 := Elkies28.K28Q054.datum266.translatedRoot
  exponent := Elkies28.K28Q054.datum264.exponent
  root0 := Elkies28.K28Q054.datum264.root
  root1 := Elkies28.K28Q054.datum265.root
  root2 := Elkies28.K28Q054.datum266.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140214)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39281, by decide⟩ ⟨39282, by decide⟩ ⟨39283, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140214) = [(39281, 2), (39282, 2), (39283, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum264 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum265 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum266 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q054.datum264 (mem196 Elkies28.K28Q054.datum264 hm0) ⟨39281, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum265 (mem196 Elkies28.K28Q054.datum265 hm1) ⟨39282, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum266 (mem196 Elkies28.K28Q054.datum266 hm2) ⟨39283, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140214

namespace Row140215
local instance : Fact (Nat.Prime 471539) := ⟨Elkies28.K28Q054.datum269.prime⟩
noncomputable def split : SplitData 471539 where
  t0 := Elkies28.K28Q054.datum269.translatedRoot
  t1 := Elkies28.K28Q054.datum270.translatedRoot
  t2 := Elkies28.K28Q054.datum271.translatedRoot
  exponent := Elkies28.K28Q054.datum269.exponent
  root0 := Elkies28.K28Q054.datum269.root
  root1 := Elkies28.K28Q054.datum270.root
  root2 := Elkies28.K28Q054.datum271.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140215)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39286, by decide⟩ ⟨39287, by decide⟩ ⟨39288, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140215) = [(39286, 2), (39287, 2), (39288, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum269 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum270 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum271 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q054.datum269 (mem196 Elkies28.K28Q054.datum269 hm0) ⟨39286, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum270 (mem196 Elkies28.K28Q054.datum270 hm1) ⟨39287, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum271 (mem196 Elkies28.K28Q054.datum271 hm2) ⟨39288, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140215

namespace Row140216
local instance : Fact (Nat.Prime 471619) := ⟨Elkies28.K28Q054.datum275.prime⟩
noncomputable def split : SplitData 471619 where
  t0 := Elkies28.K28Q054.datum275.translatedRoot
  t1 := Elkies28.K28Q054.datum276.translatedRoot
  t2 := Elkies28.K28Q054.datum277.translatedRoot
  exponent := Elkies28.K28Q054.datum275.exponent
  root0 := Elkies28.K28Q054.datum275.root
  root1 := Elkies28.K28Q054.datum276.root
  root2 := Elkies28.K28Q054.datum277.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140216)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39292, by decide⟩ ⟨39293, by decide⟩ ⟨39294, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140216) = [(39292, 2), (39293, 2), (39294, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum275 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum276 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum277 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q054.datum275 (mem196 Elkies28.K28Q054.datum275 hm0) ⟨39292, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum276 (mem196 Elkies28.K28Q054.datum276 hm1) ⟨39293, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum277 (mem196 Elkies28.K28Q054.datum277 hm2) ⟨39294, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140216

namespace Row140217
local instance : Fact (Nat.Prime 471671) := ⟨Elkies28.K28Q054.datum280.prime⟩
noncomputable def split : SplitData 471671 where
  t0 := Elkies28.K28Q054.datum280.translatedRoot
  t1 := Elkies28.K28Q054.datum281.translatedRoot
  t2 := Elkies28.K28Q054.datum282.translatedRoot
  exponent := Elkies28.K28Q054.datum280.exponent
  root0 := Elkies28.K28Q054.datum280.root
  root1 := Elkies28.K28Q054.datum281.root
  root2 := Elkies28.K28Q054.datum282.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140217)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39297, by decide⟩ ⟨39298, by decide⟩ ⟨39299, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140217) = [(39297, 2), (39298, 2), (39299, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum280 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum281 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum282 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q054.datum280 (mem196 Elkies28.K28Q054.datum280 hm0) ⟨39297, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum281 (mem196 Elkies28.K28Q054.datum281 hm1) ⟨39298, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum282 (mem196 Elkies28.K28Q054.datum282 hm2) ⟨39299, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140217

namespace Row140218
local instance : Fact (Nat.Prime 471749) := ⟨Elkies28.K28Q054.datum285.prime⟩
noncomputable def split : SplitData 471749 where
  t0 := Elkies28.K28Q054.datum285.translatedRoot
  t1 := Elkies28.K28Q054.datum286.translatedRoot
  t2 := Elkies28.K28Q054.datum287.translatedRoot
  exponent := Elkies28.K28Q054.datum285.exponent
  root0 := Elkies28.K28Q054.datum285.root
  root1 := Elkies28.K28Q054.datum286.root
  root2 := Elkies28.K28Q054.datum287.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140218)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39302, by decide⟩ ⟨39303, by decide⟩ ⟨39304, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140218) = [(39302, 2), (39303, 2), (39304, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum285 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum286 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum287 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q054.datum285 (mem196 Elkies28.K28Q054.datum285 hm0) ⟨39302, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum286 (mem196 Elkies28.K28Q054.datum286 hm1) ⟨39303, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum287 (mem196 Elkies28.K28Q054.datum287 hm2) ⟨39304, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140218

namespace Row140219
local instance : Fact (Nat.Prime 471791) := ⟨Elkies28.K28Q054.datum290.prime⟩
noncomputable def split : SplitData 471791 where
  t0 := Elkies28.K28Q054.datum290.translatedRoot
  t1 := Elkies28.K28Q054.datum291.translatedRoot
  t2 := Elkies28.K28Q054.datum292.translatedRoot
  exponent := Elkies28.K28Q054.datum290.exponent
  root0 := Elkies28.K28Q054.datum290.root
  root1 := Elkies28.K28Q054.datum291.root
  root2 := Elkies28.K28Q054.datum292.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140219)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39307, by decide⟩ ⟨39308, by decide⟩ ⟨39309, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140219) = [(39307, 2), (39308, 2), (39309, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum290 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum291 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum292 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q054.datum290 (mem196 Elkies28.K28Q054.datum290 hm0) ⟨39307, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum291 (mem196 Elkies28.K28Q054.datum291 hm1) ⟨39308, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum292 (mem196 Elkies28.K28Q054.datum292 hm2) ⟨39309, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140219

namespace Row140220
local instance : Fact (Nat.Prime 471803) := ⟨Elkies28.K28Q054.datum293.prime⟩
noncomputable def split : SplitData 471803 where
  t0 := Elkies28.K28Q054.datum293.translatedRoot
  t1 := Elkies28.K28Q054.datum294.translatedRoot
  t2 := Elkies28.K28Q054.datum295.translatedRoot
  exponent := Elkies28.K28Q054.datum293.exponent
  root0 := Elkies28.K28Q054.datum293.root
  root1 := Elkies28.K28Q054.datum294.root
  root2 := Elkies28.K28Q054.datum295.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140220)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39310, by decide⟩ ⟨39311, by decide⟩ ⟨39312, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140220) = [(39310, 2), (39311, 2), (39312, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum293 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum294 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum295 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q054.datum293 (mem196 Elkies28.K28Q054.datum293 hm0) ⟨39310, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum294 (mem196 Elkies28.K28Q054.datum294 hm1) ⟨39311, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum295 (mem196 Elkies28.K28Q054.datum295 hm2) ⟨39312, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140220

namespace Row140221
local instance : Fact (Nat.Prime 471817) := ⟨Elkies28.K28Q054.datum296.prime⟩
noncomputable def split : SplitData 471817 where
  t0 := Elkies28.K28Q054.datum296.translatedRoot
  t1 := Elkies28.K28Q054.datum297.translatedRoot
  t2 := Elkies28.K28Q054.datum298.translatedRoot
  exponent := Elkies28.K28Q054.datum296.exponent
  root0 := Elkies28.K28Q054.datum296.root
  root1 := Elkies28.K28Q054.datum297.root
  root2 := Elkies28.K28Q054.datum298.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140221)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39313, by decide⟩ ⟨39314, by decide⟩ ⟨39315, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140221) = [(39313, 2), (39314, 2), (39315, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum296 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum297 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum298 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q054.datum296 (mem196 Elkies28.K28Q054.datum296 hm0) ⟨39313, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum297 (mem196 Elkies28.K28Q054.datum297 hm1) ⟨39314, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum298 (mem196 Elkies28.K28Q054.datum298 hm2) ⟨39315, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140221

namespace Row140222
local instance : Fact (Nat.Prime 471943) := ⟨Elkies28.K28Q054.datum305.prime⟩
noncomputable def split : SplitData 471943 where
  t0 := Elkies28.K28Q054.datum305.translatedRoot
  t1 := Elkies28.K28Q054.datum306.translatedRoot
  t2 := Elkies28.K28Q054.datum307.translatedRoot
  exponent := Elkies28.K28Q054.datum305.exponent
  root0 := Elkies28.K28Q054.datum305.root
  root1 := Elkies28.K28Q054.datum306.root
  root2 := Elkies28.K28Q054.datum307.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140222)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39322, by decide⟩ ⟨39323, by decide⟩ ⟨39324, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140222) = [(39322, 2), (39323, 2), (39324, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum305 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum306 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum307 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q054.datum305 (mem196 Elkies28.K28Q054.datum305 hm0) ⟨39322, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum306 (mem196 Elkies28.K28Q054.datum306 hm1) ⟨39323, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum307 (mem196 Elkies28.K28Q054.datum307 hm2) ⟨39324, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140222

namespace Row140223
local instance : Fact (Nat.Prime 472027) := ⟨Elkies28.K28Q054.datum310.prime⟩
noncomputable def split : SplitData 472027 where
  t0 := Elkies28.K28Q054.datum310.translatedRoot
  t1 := Elkies28.K28Q054.datum311.translatedRoot
  t2 := Elkies28.K28Q054.datum312.translatedRoot
  exponent := Elkies28.K28Q054.datum310.exponent
  root0 := Elkies28.K28Q054.datum310.root
  root1 := Elkies28.K28Q054.datum311.root
  root2 := Elkies28.K28Q054.datum312.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140223)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39327, by decide⟩ ⟨39328, by decide⟩ ⟨39329, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140223) = [(39327, 2), (39328, 2), (39329, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum310 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum311 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum312 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q054.datum310 (mem196 Elkies28.K28Q054.datum310 hm0) ⟨39327, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum311 (mem196 Elkies28.K28Q054.datum311 hm1) ⟨39328, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum312 (mem196 Elkies28.K28Q054.datum312 hm2) ⟨39329, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140223

namespace Row140224
local instance : Fact (Nat.Prime 472051) := ⟨Elkies28.K28Q054.datum313.prime⟩
noncomputable def split : SplitData 472051 where
  t0 := Elkies28.K28Q054.datum313.translatedRoot
  t1 := Elkies28.K28Q054.datum314.translatedRoot
  t2 := Elkies28.K28Q054.datum315.translatedRoot
  exponent := Elkies28.K28Q054.datum313.exponent
  root0 := Elkies28.K28Q054.datum313.root
  root1 := Elkies28.K28Q054.datum314.root
  root2 := Elkies28.K28Q054.datum315.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140224)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39330, by decide⟩ ⟨39331, by decide⟩ ⟨39332, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140224) = [(39330, 2), (39331, 2), (39332, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum313 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum314 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum315 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q054.datum313 (mem196 Elkies28.K28Q054.datum313 hm0) ⟨39330, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum314 (mem196 Elkies28.K28Q054.datum314 hm1) ⟨39331, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum315 (mem196 Elkies28.K28Q054.datum315 hm2) ⟨39332, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140224

namespace Row140225
local instance : Fact (Nat.Prime 472111) := ⟨Elkies28.K28Q054.datum317.prime⟩
noncomputable def split : SplitData 472111 where
  t0 := Elkies28.K28Q054.datum317.translatedRoot
  t1 := Elkies28.K28Q054.datum318.translatedRoot
  t2 := Elkies28.K28Q054.datum319.translatedRoot
  exponent := Elkies28.K28Q054.datum317.exponent
  root0 := Elkies28.K28Q054.datum317.root
  root1 := Elkies28.K28Q054.datum318.root
  root2 := Elkies28.K28Q054.datum319.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140225)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39334, by decide⟩ ⟨39335, by decide⟩ ⟨39336, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140225) = [(39334, 2), (39335, 2), (39336, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum317 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum318 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum319 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q054.datum317 (mem196 Elkies28.K28Q054.datum317 hm0) ⟨39334, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum318 (mem196 Elkies28.K28Q054.datum318 hm1) ⟨39335, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum319 (mem196 Elkies28.K28Q054.datum319 hm2) ⟨39336, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140225

namespace Row140226
local instance : Fact (Nat.Prime 472127) := ⟨Elkies28.K28Q054.datum321.prime⟩
noncomputable def split : SplitData 472127 where
  t0 := Elkies28.K28Q054.datum321.translatedRoot
  t1 := Elkies28.K28Q054.datum322.translatedRoot
  t2 := Elkies28.K28Q054.datum323.translatedRoot
  exponent := Elkies28.K28Q054.datum321.exponent
  root0 := Elkies28.K28Q054.datum321.root
  root1 := Elkies28.K28Q054.datum322.root
  root2 := Elkies28.K28Q054.datum323.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140226)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39338, by decide⟩ ⟨39339, by decide⟩ ⟨39340, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140226) = [(39338, 2), (39339, 2), (39340, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum321 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum322 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum323 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q054.datum321 (mem196 Elkies28.K28Q054.datum321 hm0) ⟨39338, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum322 (mem196 Elkies28.K28Q054.datum322 hm1) ⟨39339, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum323 (mem196 Elkies28.K28Q054.datum323 hm2) ⟨39340, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140226

namespace Row140227
local instance : Fact (Nat.Prime 472133) := ⟨Elkies28.K28Q054.datum324.prime⟩
noncomputable def split : SplitData 472133 where
  t0 := Elkies28.K28Q054.datum324.translatedRoot
  t1 := Elkies28.K28Q054.datum325.translatedRoot
  t2 := Elkies28.K28Q054.datum326.translatedRoot
  exponent := Elkies28.K28Q054.datum324.exponent
  root0 := Elkies28.K28Q054.datum324.root
  root1 := Elkies28.K28Q054.datum325.root
  root2 := Elkies28.K28Q054.datum326.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140227)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39341, by decide⟩ ⟨39342, by decide⟩ ⟨39343, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140227) = [(39341, 2), (39342, 2), (39343, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum324 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum325 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum326 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q054.datum324 (mem196 Elkies28.K28Q054.datum324 hm0) ⟨39341, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum325 (mem196 Elkies28.K28Q054.datum325 hm1) ⟨39342, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum326 (mem196 Elkies28.K28Q054.datum326 hm2) ⟨39343, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140227

namespace Row140228
local instance : Fact (Nat.Prime 472289) := ⟨Elkies28.K28Q054.datum337.prime⟩
noncomputable def split : SplitData 472289 where
  t0 := Elkies28.K28Q054.datum337.translatedRoot
  t1 := Elkies28.K28Q054.datum338.translatedRoot
  t2 := Elkies28.K28Q054.datum339.translatedRoot
  exponent := Elkies28.K28Q054.datum337.exponent
  root0 := Elkies28.K28Q054.datum337.root
  root1 := Elkies28.K28Q054.datum338.root
  root2 := Elkies28.K28Q054.datum339.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140228)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39354, by decide⟩ ⟨39355, by decide⟩ ⟨39356, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140228) = [(39354, 2), (39355, 2), (39356, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum337 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum338 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum339 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q054.datum337 (mem196 Elkies28.K28Q054.datum337 hm0) ⟨39354, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum338 (mem196 Elkies28.K28Q054.datum338 hm1) ⟨39355, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum339 (mem196 Elkies28.K28Q054.datum339 hm2) ⟨39356, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140228

namespace Row140229
local instance : Fact (Nat.Prime 472301) := ⟨Elkies28.K28Q054.datum340.prime⟩
noncomputable def split : SplitData 472301 where
  t0 := Elkies28.K28Q054.datum340.translatedRoot
  t1 := Elkies28.K28Q054.datum341.translatedRoot
  t2 := Elkies28.K28Q054.datum342.translatedRoot
  exponent := Elkies28.K28Q054.datum340.exponent
  root0 := Elkies28.K28Q054.datum340.root
  root1 := Elkies28.K28Q054.datum341.root
  root2 := Elkies28.K28Q054.datum342.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140229)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39357, by decide⟩ ⟨39358, by decide⟩ ⟨39359, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140229) = [(39357, 2), (39358, 2), (39359, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum340 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum341 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum342 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q054.datum340 (mem196 Elkies28.K28Q054.datum340 hm0) ⟨39357, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum341 (mem196 Elkies28.K28Q054.datum341 hm1) ⟨39358, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum342 (mem196 Elkies28.K28Q054.datum342 hm2) ⟨39359, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140229

namespace Row140230
local instance : Fact (Nat.Prime 472309) := ⟨Elkies28.K28Q054.datum343.prime⟩
noncomputable def split : SplitData 472309 where
  t0 := Elkies28.K28Q054.datum343.translatedRoot
  t1 := Elkies28.K28Q054.datum344.translatedRoot
  t2 := Elkies28.K28Q054.datum345.translatedRoot
  exponent := Elkies28.K28Q054.datum343.exponent
  root0 := Elkies28.K28Q054.datum343.root
  root1 := Elkies28.K28Q054.datum344.root
  root2 := Elkies28.K28Q054.datum345.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140230)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39360, by decide⟩ ⟨39361, by decide⟩ ⟨39362, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140230) = [(39360, 2), (39361, 2), (39362, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum343 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum344 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum345 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q054.datum343 (mem196 Elkies28.K28Q054.datum343 hm0) ⟨39360, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum344 (mem196 Elkies28.K28Q054.datum344 hm1) ⟨39361, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum345 (mem196 Elkies28.K28Q054.datum345 hm2) ⟨39362, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140230

namespace Row140231
local instance : Fact (Nat.Prime 472349) := ⟨Elkies28.K28Q054.datum347.prime⟩
noncomputable def split : SplitData 472349 where
  t0 := Elkies28.K28Q054.datum347.translatedRoot
  t1 := Elkies28.K28Q054.datum348.translatedRoot
  t2 := Elkies28.K28Q054.datum349.translatedRoot
  exponent := Elkies28.K28Q054.datum347.exponent
  root0 := Elkies28.K28Q054.datum347.root
  root1 := Elkies28.K28Q054.datum348.root
  root2 := Elkies28.K28Q054.datum349.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140231)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39364, by decide⟩ ⟨39365, by decide⟩ ⟨39366, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140231) = [(39364, 2), (39365, 2), (39366, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum347 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum348 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum349 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q054.datum347 (mem196 Elkies28.K28Q054.datum347 hm0) ⟨39364, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum348 (mem196 Elkies28.K28Q054.datum348 hm1) ⟨39365, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum349 (mem196 Elkies28.K28Q054.datum349 hm2) ⟨39366, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140231

namespace Row140232
local instance : Fact (Nat.Prime 472393) := ⟨Elkies28.K28Q054.datum352.prime⟩
noncomputable def split : SplitData 472393 where
  t0 := Elkies28.K28Q054.datum352.translatedRoot
  t1 := Elkies28.K28Q054.datum353.translatedRoot
  t2 := Elkies28.K28Q054.datum354.translatedRoot
  exponent := Elkies28.K28Q054.datum352.exponent
  root0 := Elkies28.K28Q054.datum352.root
  root1 := Elkies28.K28Q054.datum353.root
  root2 := Elkies28.K28Q054.datum354.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140232)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39369, by decide⟩ ⟨39370, by decide⟩ ⟨39371, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140232) = [(39369, 2), (39370, 2), (39371, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum352 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum353 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum354 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q054.datum352 (mem196 Elkies28.K28Q054.datum352 hm0) ⟨39369, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum353 (mem196 Elkies28.K28Q054.datum353 hm1) ⟨39370, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum354 (mem196 Elkies28.K28Q054.datum354 hm2) ⟨39371, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140232

namespace Row140233
local instance : Fact (Nat.Prime 472457) := ⟨Elkies28.K28Q054.datum356.prime⟩
noncomputable def split : SplitData 472457 where
  t0 := Elkies28.K28Q054.datum356.translatedRoot
  t1 := Elkies28.K28Q054.datum357.translatedRoot
  t2 := Elkies28.K28Q054.datum358.translatedRoot
  exponent := Elkies28.K28Q054.datum356.exponent
  root0 := Elkies28.K28Q054.datum356.root
  root1 := Elkies28.K28Q054.datum357.root
  root2 := Elkies28.K28Q054.datum358.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140233)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39373, by decide⟩ ⟨39374, by decide⟩ ⟨39375, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140233) = [(39373, 2), (39374, 2), (39375, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum356 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum357 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum358 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q054.datum356 (mem196 Elkies28.K28Q054.datum356 hm0) ⟨39373, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum357 (mem196 Elkies28.K28Q054.datum357 hm1) ⟨39374, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum358 (mem196 Elkies28.K28Q054.datum358 hm2) ⟨39375, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140233

namespace Row140234
local instance : Fact (Nat.Prime 472597) := ⟨Elkies28.K28Q054.datum364.prime⟩
noncomputable def split : SplitData 472597 where
  t0 := Elkies28.K28Q054.datum364.translatedRoot
  t1 := Elkies28.K28Q054.datum365.translatedRoot
  t2 := Elkies28.K28Q054.datum366.translatedRoot
  exponent := Elkies28.K28Q054.datum364.exponent
  root0 := Elkies28.K28Q054.datum364.root
  root1 := Elkies28.K28Q054.datum365.root
  root2 := Elkies28.K28Q054.datum366.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140234)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39381, by decide⟩ ⟨39382, by decide⟩ ⟨39383, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140234) = [(39381, 2), (39382, 2), (39383, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum364 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum365 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum366 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q054.datum364 (mem196 Elkies28.K28Q054.datum364 hm0) ⟨39381, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum365 (mem196 Elkies28.K28Q054.datum365 hm1) ⟨39382, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum366 (mem196 Elkies28.K28Q054.datum366 hm2) ⟨39383, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140234

namespace Row140235
local instance : Fact (Nat.Prime 472711) := ⟨Elkies28.K28Q054.datum372.prime⟩
noncomputable def split : SplitData 472711 where
  t0 := Elkies28.K28Q054.datum372.translatedRoot
  t1 := Elkies28.K28Q054.datum373.translatedRoot
  t2 := Elkies28.K28Q054.datum374.translatedRoot
  exponent := Elkies28.K28Q054.datum372.exponent
  root0 := Elkies28.K28Q054.datum372.root
  root1 := Elkies28.K28Q054.datum373.root
  root2 := Elkies28.K28Q054.datum374.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140235)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39389, by decide⟩ ⟨39390, by decide⟩ ⟨39391, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140235) = [(39389, 2), (39390, 2), (39391, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum372 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum373 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum374 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q054.datum372 (mem196 Elkies28.K28Q054.datum372 hm0) ⟨39389, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum373 (mem196 Elkies28.K28Q054.datum373 hm1) ⟨39390, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum374 (mem196 Elkies28.K28Q054.datum374 hm2) ⟨39391, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140235

namespace Row140236
local instance : Fact (Nat.Prime 472763) := ⟨Elkies28.K28Q054.datum376.prime⟩
noncomputable def split : SplitData 472763 where
  t0 := Elkies28.K28Q054.datum376.translatedRoot
  t1 := Elkies28.K28Q054.datum377.translatedRoot
  t2 := Elkies28.K28Q054.datum378.translatedRoot
  exponent := Elkies28.K28Q054.datum376.exponent
  root0 := Elkies28.K28Q054.datum376.root
  root1 := Elkies28.K28Q054.datum377.root
  root2 := Elkies28.K28Q054.datum378.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140236)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39393, by decide⟩ ⟨39394, by decide⟩ ⟨39395, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140236) = [(39393, 2), (39394, 2), (39395, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum376 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum377 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum378 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q054.datum376 (mem196 Elkies28.K28Q054.datum376 hm0) ⟨39393, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum377 (mem196 Elkies28.K28Q054.datum377 hm1) ⟨39394, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum378 (mem196 Elkies28.K28Q054.datum378 hm2) ⟨39395, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140236

namespace Row140237
local instance : Fact (Nat.Prime 472847) := ⟨Elkies28.K28Q054.datum382.prime⟩
noncomputable def split : SplitData 472847 where
  t0 := Elkies28.K28Q054.datum382.translatedRoot
  t1 := Elkies28.K28Q054.datum383.translatedRoot
  t2 := Elkies28.K28Q054.datum384.translatedRoot
  exponent := Elkies28.K28Q054.datum382.exponent
  root0 := Elkies28.K28Q054.datum382.root
  root1 := Elkies28.K28Q054.datum383.root
  root2 := Elkies28.K28Q054.datum384.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140237)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39399, by decide⟩ ⟨39400, by decide⟩ ⟨39401, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140237) = [(39399, 2), (39400, 2), (39401, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum382 ∈ Elkies28.K28C196.rawData := by simp [Elkies28.K28C196.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum383 ∈ Elkies28.K28C197.rawData := by simp [Elkies28.K28C197.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum384 ∈ Elkies28.K28C197.rawData := by simp [Elkies28.K28C197.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q054.datum382 (mem196 Elkies28.K28Q054.datum382 hm0) ⟨39399, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum383 (mem197 Elkies28.K28Q054.datum383 hm1) ⟨39400, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum384 (mem197 Elkies28.K28Q054.datum384 hm2) ⟨39401, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140237

namespace Row140238
local instance : Fact (Nat.Prime 472993) := ⟨Elkies28.K28Q054.datum389.prime⟩
noncomputable def split : SplitData 472993 where
  t0 := Elkies28.K28Q054.datum389.translatedRoot
  t1 := Elkies28.K28Q054.datum390.translatedRoot
  t2 := Elkies28.K28Q054.datum391.translatedRoot
  exponent := Elkies28.K28Q054.datum389.exponent
  root0 := Elkies28.K28Q054.datum389.root
  root1 := Elkies28.K28Q054.datum390.root
  root2 := Elkies28.K28Q054.datum391.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140238)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39406, by decide⟩ ⟨39407, by decide⟩ ⟨39408, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140238) = [(39406, 2), (39407, 2), (39408, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum389 ∈ Elkies28.K28C197.rawData := by simp [Elkies28.K28C197.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum390 ∈ Elkies28.K28C197.rawData := by simp [Elkies28.K28C197.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum391 ∈ Elkies28.K28C197.rawData := by simp [Elkies28.K28C197.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q054.datum389 (mem197 Elkies28.K28Q054.datum389 hm0) ⟨39406, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum390 (mem197 Elkies28.K28Q054.datum390 hm1) ⟨39407, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum391 (mem197 Elkies28.K28Q054.datum391 hm2) ⟨39408, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140238

namespace Row140239
local instance : Fact (Nat.Prime 473147) := ⟨Elkies28.K28Q054.datum398.prime⟩
noncomputable def split : SplitData 473147 where
  t0 := Elkies28.K28Q054.datum398.translatedRoot
  t1 := Elkies28.K28Q054.datum399.translatedRoot
  t2 := Elkies28.K28Q055.datum000.translatedRoot
  exponent := Elkies28.K28Q054.datum398.exponent
  root0 := Elkies28.K28Q054.datum398.root
  root1 := Elkies28.K28Q054.datum399.root
  root2 := Elkies28.K28Q055.datum000.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140239)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39415, by decide⟩ ⟨39416, by decide⟩ ⟨39417, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140239) = [(39415, 2), (39416, 2), (39417, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum398 ∈ Elkies28.K28C197.rawData := by simp [Elkies28.K28C197.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q054.datum399 ∈ Elkies28.K28C197.rawData := by simp [Elkies28.K28C197.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum000 ∈ Elkies28.K28C197.rawData := by simp [Elkies28.K28C197.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q054.datum398 (mem197 Elkies28.K28Q054.datum398 hm0) ⟨39415, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q054.datum399 (mem197 Elkies28.K28Q054.datum399 hm1) ⟨39416, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum000 (mem197 Elkies28.K28Q055.datum000 hm2) ⟨39417, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140239

namespace Row140240
local instance : Fact (Nat.Prime 473167) := ⟨Elkies28.K28Q055.datum002.prime⟩
noncomputable def split : SplitData 473167 where
  t0 := Elkies28.K28Q055.datum002.translatedRoot
  t1 := Elkies28.K28Q055.datum003.translatedRoot
  t2 := Elkies28.K28Q055.datum004.translatedRoot
  exponent := Elkies28.K28Q055.datum002.exponent
  root0 := Elkies28.K28Q055.datum002.root
  root1 := Elkies28.K28Q055.datum003.root
  root2 := Elkies28.K28Q055.datum004.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140240)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39419, by decide⟩ ⟨39420, by decide⟩ ⟨39421, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140240) = [(39419, 2), (39420, 2), (39421, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum002 ∈ Elkies28.K28C197.rawData := by simp [Elkies28.K28C197.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum003 ∈ Elkies28.K28C197.rawData := by simp [Elkies28.K28C197.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum004 ∈ Elkies28.K28C197.rawData := by simp [Elkies28.K28C197.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q055.datum002 (mem197 Elkies28.K28Q055.datum002 hm0) ⟨39419, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum003 (mem197 Elkies28.K28Q055.datum003 hm1) ⟨39420, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum004 (mem197 Elkies28.K28Q055.datum004 hm2) ⟨39421, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140240

namespace Row140241
local instance : Fact (Nat.Prime 473293) := ⟨Elkies28.K28Q055.datum014.prime⟩
noncomputable def split : SplitData 473293 where
  t0 := Elkies28.K28Q055.datum014.translatedRoot
  t1 := Elkies28.K28Q055.datum015.translatedRoot
  t2 := Elkies28.K28Q055.datum016.translatedRoot
  exponent := Elkies28.K28Q055.datum014.exponent
  root0 := Elkies28.K28Q055.datum014.root
  root1 := Elkies28.K28Q055.datum015.root
  root2 := Elkies28.K28Q055.datum016.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140241)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39431, by decide⟩ ⟨39432, by decide⟩ ⟨39433, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140241) = [(39431, 2), (39432, 2), (39433, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum014 ∈ Elkies28.K28C197.rawData := by simp [Elkies28.K28C197.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum015 ∈ Elkies28.K28C197.rawData := by simp [Elkies28.K28C197.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum016 ∈ Elkies28.K28C197.rawData := by simp [Elkies28.K28C197.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q055.datum014 (mem197 Elkies28.K28Q055.datum014 hm0) ⟨39431, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum015 (mem197 Elkies28.K28Q055.datum015 hm1) ⟨39432, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum016 (mem197 Elkies28.K28Q055.datum016 hm2) ⟨39433, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140241

namespace Row140242
local instance : Fact (Nat.Prime 473351) := ⟨Elkies28.K28Q055.datum018.prime⟩
noncomputable def split : SplitData 473351 where
  t0 := Elkies28.K28Q055.datum018.translatedRoot
  t1 := Elkies28.K28Q055.datum019.translatedRoot
  t2 := Elkies28.K28Q055.datum020.translatedRoot
  exponent := Elkies28.K28Q055.datum018.exponent
  root0 := Elkies28.K28Q055.datum018.root
  root1 := Elkies28.K28Q055.datum019.root
  root2 := Elkies28.K28Q055.datum020.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140242)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39435, by decide⟩ ⟨39436, by decide⟩ ⟨39437, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140242) = [(39435, 2), (39436, 2), (39437, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum018 ∈ Elkies28.K28C197.rawData := by simp [Elkies28.K28C197.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum019 ∈ Elkies28.K28C197.rawData := by simp [Elkies28.K28C197.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum020 ∈ Elkies28.K28C197.rawData := by simp [Elkies28.K28C197.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q055.datum018 (mem197 Elkies28.K28Q055.datum018 hm0) ⟨39435, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum019 (mem197 Elkies28.K28Q055.datum019 hm1) ⟨39436, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum020 (mem197 Elkies28.K28Q055.datum020 hm2) ⟨39437, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140242

namespace Row140243
local instance : Fact (Nat.Prime 473443) := ⟨Elkies28.K28Q055.datum023.prime⟩
noncomputable def split : SplitData 473443 where
  t0 := Elkies28.K28Q055.datum023.translatedRoot
  t1 := Elkies28.K28Q055.datum024.translatedRoot
  t2 := Elkies28.K28Q055.datum025.translatedRoot
  exponent := Elkies28.K28Q055.datum023.exponent
  root0 := Elkies28.K28Q055.datum023.root
  root1 := Elkies28.K28Q055.datum024.root
  root2 := Elkies28.K28Q055.datum025.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140243)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39440, by decide⟩ ⟨39441, by decide⟩ ⟨39442, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140243) = [(39440, 2), (39441, 2), (39442, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum023 ∈ Elkies28.K28C197.rawData := by simp [Elkies28.K28C197.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum024 ∈ Elkies28.K28C197.rawData := by simp [Elkies28.K28C197.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum025 ∈ Elkies28.K28C197.rawData := by simp [Elkies28.K28C197.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q055.datum023 (mem197 Elkies28.K28Q055.datum023 hm0) ⟨39440, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum024 (mem197 Elkies28.K28Q055.datum024 hm1) ⟨39441, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum025 (mem197 Elkies28.K28Q055.datum025 hm2) ⟨39442, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140243

namespace Row140244
local instance : Fact (Nat.Prime 473647) := ⟨Elkies28.K28Q055.datum039.prime⟩
noncomputable def split : SplitData 473647 where
  t0 := Elkies28.K28Q055.datum039.translatedRoot
  t1 := Elkies28.K28Q055.datum040.translatedRoot
  t2 := Elkies28.K28Q055.datum041.translatedRoot
  exponent := Elkies28.K28Q055.datum039.exponent
  root0 := Elkies28.K28Q055.datum039.root
  root1 := Elkies28.K28Q055.datum040.root
  root2 := Elkies28.K28Q055.datum041.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140244)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39456, by decide⟩ ⟨39457, by decide⟩ ⟨39458, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140244) = [(39456, 2), (39457, 2), (39458, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum039 ∈ Elkies28.K28C197.rawData := by simp [Elkies28.K28C197.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum040 ∈ Elkies28.K28C197.rawData := by simp [Elkies28.K28C197.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum041 ∈ Elkies28.K28C197.rawData := by simp [Elkies28.K28C197.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q055.datum039 (mem197 Elkies28.K28Q055.datum039 hm0) ⟨39456, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum040 (mem197 Elkies28.K28Q055.datum040 hm1) ⟨39457, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum041 (mem197 Elkies28.K28Q055.datum041 hm2) ⟨39458, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140244

namespace Row140245
local instance : Fact (Nat.Prime 474101) := ⟨Elkies28.K28Q055.datum059.prime⟩
noncomputable def split : SplitData 474101 where
  t0 := Elkies28.K28Q055.datum059.translatedRoot
  t1 := Elkies28.K28Q055.datum060.translatedRoot
  t2 := Elkies28.K28Q055.datum061.translatedRoot
  exponent := Elkies28.K28Q055.datum059.exponent
  root0 := Elkies28.K28Q055.datum059.root
  root1 := Elkies28.K28Q055.datum060.root
  root2 := Elkies28.K28Q055.datum061.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140245)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39476, by decide⟩ ⟨39477, by decide⟩ ⟨39478, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140245) = [(39476, 2), (39477, 2), (39478, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum059 ∈ Elkies28.K28C197.rawData := by simp [Elkies28.K28C197.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum060 ∈ Elkies28.K28C197.rawData := by simp [Elkies28.K28C197.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum061 ∈ Elkies28.K28C197.rawData := by simp [Elkies28.K28C197.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q055.datum059 (mem197 Elkies28.K28Q055.datum059 hm0) ⟨39476, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum060 (mem197 Elkies28.K28Q055.datum060 hm1) ⟨39477, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum061 (mem197 Elkies28.K28Q055.datum061 hm2) ⟨39478, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140245

namespace Row140246
local instance : Fact (Nat.Prime 474211) := ⟨Elkies28.K28Q055.datum067.prime⟩
noncomputable def split : SplitData 474211 where
  t0 := Elkies28.K28Q055.datum067.translatedRoot
  t1 := Elkies28.K28Q055.datum068.translatedRoot
  t2 := Elkies28.K28Q055.datum069.translatedRoot
  exponent := Elkies28.K28Q055.datum067.exponent
  root0 := Elkies28.K28Q055.datum067.root
  root1 := Elkies28.K28Q055.datum068.root
  root2 := Elkies28.K28Q055.datum069.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140246)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39484, by decide⟩ ⟨39485, by decide⟩ ⟨39486, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140246) = [(39484, 2), (39485, 2), (39486, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum067 ∈ Elkies28.K28C197.rawData := by simp [Elkies28.K28C197.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum068 ∈ Elkies28.K28C197.rawData := by simp [Elkies28.K28C197.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum069 ∈ Elkies28.K28C197.rawData := by simp [Elkies28.K28C197.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q055.datum067 (mem197 Elkies28.K28Q055.datum067 hm0) ⟨39484, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum068 (mem197 Elkies28.K28Q055.datum068 hm1) ⟨39485, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum069 (mem197 Elkies28.K28Q055.datum069 hm2) ⟨39486, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140246

namespace Row140247
local instance : Fact (Nat.Prime 474343) := ⟨Elkies28.K28Q055.datum073.prime⟩
noncomputable def split : SplitData 474343 where
  t0 := Elkies28.K28Q055.datum073.translatedRoot
  t1 := Elkies28.K28Q055.datum074.translatedRoot
  t2 := Elkies28.K28Q055.datum075.translatedRoot
  exponent := Elkies28.K28Q055.datum073.exponent
  root0 := Elkies28.K28Q055.datum073.root
  root1 := Elkies28.K28Q055.datum074.root
  root2 := Elkies28.K28Q055.datum075.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140247)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨39490, by decide⟩ ⟨39491, by decide⟩ ⟨39492, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140247) = [(39490, 2), (39491, 2), (39492, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum073 ∈ Elkies28.K28C197.rawData := by simp [Elkies28.K28C197.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum074 ∈ Elkies28.K28C197.rawData := by simp [Elkies28.K28C197.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q055.datum075 ∈ Elkies28.K28C197.rawData := by simp [Elkies28.K28C197.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q055.datum073 (mem197 Elkies28.K28Q055.datum073 hm0) ⟨39490, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum074 (mem197 Elkies28.K28Q055.datum074 hm1) ⟨39491, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q055.datum075 (mem197 Elkies28.K28Q055.datum075 hm2) ⟨39492, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140247

def part000 : List (Fin 149155) := [rowFin 140148, rowFin 140149, rowFin 140150, rowFin 140151, rowFin 140152, rowFin 140153, rowFin 140154, rowFin 140155, rowFin 140156, rowFin 140157]

def part001 : List (Fin 149155) := [rowFin 140158, rowFin 140159, rowFin 140160, rowFin 140161, rowFin 140162, rowFin 140163, rowFin 140164, rowFin 140165, rowFin 140166, rowFin 140167]

def part002 : List (Fin 149155) := [rowFin 140168, rowFin 140169, rowFin 140170, rowFin 140171, rowFin 140172, rowFin 140173, rowFin 140174, rowFin 140175, rowFin 140176, rowFin 140177]

def part003 : List (Fin 149155) := [rowFin 140178, rowFin 140179, rowFin 140180, rowFin 140181, rowFin 140182, rowFin 140183, rowFin 140184, rowFin 140185, rowFin 140186, rowFin 140187]

def part004 : List (Fin 149155) := [rowFin 140188, rowFin 140189, rowFin 140190, rowFin 140191, rowFin 140192, rowFin 140193, rowFin 140194, rowFin 140195, rowFin 140196, rowFin 140197]

def part005 : List (Fin 149155) := [rowFin 140198, rowFin 140199, rowFin 140200, rowFin 140201, rowFin 140202, rowFin 140203, rowFin 140204, rowFin 140205, rowFin 140206, rowFin 140207]

def part006 : List (Fin 149155) := [rowFin 140208, rowFin 140209, rowFin 140210, rowFin 140211, rowFin 140212, rowFin 140213, rowFin 140214, rowFin 140215, rowFin 140216, rowFin 140217]

def part007 : List (Fin 149155) := [rowFin 140218, rowFin 140219, rowFin 140220, rowFin 140221, rowFin 140222, rowFin 140223, rowFin 140224, rowFin 140225, rowFin 140226, rowFin 140227]

def part008 : List (Fin 149155) := [rowFin 140228, rowFin 140229, rowFin 140230, rowFin 140231, rowFin 140232, rowFin 140233, rowFin 140234, rowFin 140235, rowFin 140236, rowFin 140237]

def part009 : List (Fin 149155) := [rowFin 140238, rowFin 140239, rowFin 140240, rowFin 140241, rowFin 140242, rowFin 140243, rowFin 140244, rowFin 140245, rowFin 140246, rowFin 140247]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140148.done (And.intro Row140149.done (And.intro Row140150.done (And.intro Row140151.done (And.intro Row140152.done (And.intro Row140153.done (And.intro Row140154.done (And.intro Row140155.done (And.intro Row140156.done (Row140157.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140158.done (And.intro Row140159.done (And.intro Row140160.done (And.intro Row140161.done (And.intro Row140162.done (And.intro Row140163.done (And.intro Row140164.done (And.intro Row140165.done (And.intro Row140166.done (Row140167.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140168.done (And.intro Row140169.done (And.intro Row140170.done (And.intro Row140171.done (And.intro Row140172.done (And.intro Row140173.done (And.intro Row140174.done (And.intro Row140175.done (And.intro Row140176.done (Row140177.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140178.done (And.intro Row140179.done (And.intro Row140180.done (And.intro Row140181.done (And.intro Row140182.done (And.intro Row140183.done (And.intro Row140184.done (And.intro Row140185.done (And.intro Row140186.done (Row140187.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140188.done (And.intro Row140189.done (And.intro Row140190.done (And.intro Row140191.done (And.intro Row140192.done (And.intro Row140193.done (And.intro Row140194.done (And.intro Row140195.done (And.intro Row140196.done (Row140197.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140198.done (And.intro Row140199.done (And.intro Row140200.done (And.intro Row140201.done (And.intro Row140202.done (And.intro Row140203.done (And.intro Row140204.done (And.intro Row140205.done (And.intro Row140206.done (Row140207.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140208.done (And.intro Row140209.done (And.intro Row140210.done (And.intro Row140211.done (And.intro Row140212.done (And.intro Row140213.done (And.intro Row140214.done (And.intro Row140215.done (And.intro Row140216.done (Row140217.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140218.done (And.intro Row140219.done (And.intro Row140220.done (And.intro Row140221.done (And.intro Row140222.done (And.intro Row140223.done (And.intro Row140224.done (And.intro Row140225.done (And.intro Row140226.done (Row140227.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140228.done (And.intro Row140229.done (And.intro Row140230.done (And.intro Row140231.done (And.intro Row140232.done (And.intro Row140233.done (And.intro Row140234.done (And.intro Row140235.done (And.intro Row140236.done (Row140237.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140238.done (And.intro Row140239.done (And.intro Row140240.done (And.intro Row140241.done (And.intro Row140242.done (And.intro Row140243.done (And.intro Row140244.done (And.intro Row140245.done (And.intro Row140246.done (Row140247.done)))))))))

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
end Elkies28.ScalarShards.G066
