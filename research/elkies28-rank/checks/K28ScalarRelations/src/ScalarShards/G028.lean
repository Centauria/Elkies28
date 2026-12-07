import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28R080
import roots.K28R081
import roots.K28R082
import roots.K28R083

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G028
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem080 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C080.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N001.rawData,
    Elkies28.K28T00N010.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))))))))))))))))))))

private lemma mem081 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C081.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N001.rawData,
    Elkies28.K28T00N010.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))))))

private lemma mem082 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C082.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N001.rawData,
    Elkies28.K28T00N010.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))))))

private lemma mem083 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C083.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N001.rawData,
    Elkies28.K28T00N010.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))))

namespace Row136348
local instance : Fact (Nat.Prime 177007) := ⟨Elkies28.K28R080.datum168.prime⟩
noncomputable def split : SplitData 177007 where
  t0 := Elkies28.K28R080.datum168.translatedRoot
  t1 := Elkies28.K28R080.datum169.translatedRoot
  t2 := Elkies28.K28R080.datum170.translatedRoot
  exponent := Elkies28.K28R080.datum168.exponent
  root0 := Elkies28.K28R080.datum168.root
  root1 := Elkies28.K28R080.datum169.root
  root2 := Elkies28.K28R080.datum170.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136348)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16185, by decide⟩ ⟨16186, by decide⟩ ⟨16187, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136348) = [(16185, 2), (16186, 2), (16187, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum168 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum169 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum170 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R080.datum168 (mem080 Elkies28.K28R080.datum168 hm0) ⟨16185, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R080.datum169 (mem080 Elkies28.K28R080.datum169 hm1) ⟨16186, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R080.datum170 (mem080 Elkies28.K28R080.datum170 hm2) ⟨16187, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136348

namespace Row136349
local instance : Fact (Nat.Prime 177109) := ⟨Elkies28.K28R080.datum171.prime⟩
noncomputable def split : SplitData 177109 where
  t0 := Elkies28.K28R080.datum171.translatedRoot
  t1 := Elkies28.K28R080.datum172.translatedRoot
  t2 := Elkies28.K28R080.datum173.translatedRoot
  exponent := Elkies28.K28R080.datum171.exponent
  root0 := Elkies28.K28R080.datum171.root
  root1 := Elkies28.K28R080.datum172.root
  root2 := Elkies28.K28R080.datum173.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136349)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16188, by decide⟩ ⟨16189, by decide⟩ ⟨16190, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136349) = [(16188, 2), (16189, 2), (16190, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum171 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum172 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum173 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R080.datum171 (mem080 Elkies28.K28R080.datum171 hm0) ⟨16188, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R080.datum172 (mem080 Elkies28.K28R080.datum172 hm1) ⟨16189, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R080.datum173 (mem080 Elkies28.K28R080.datum173 hm2) ⟨16190, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136349

namespace Row136350
local instance : Fact (Nat.Prime 177269) := ⟨Elkies28.K28R080.datum182.prime⟩
noncomputable def split : SplitData 177269 where
  t0 := Elkies28.K28R080.datum182.translatedRoot
  t1 := Elkies28.K28R080.datum183.translatedRoot
  t2 := Elkies28.K28R080.datum184.translatedRoot
  exponent := Elkies28.K28R080.datum182.exponent
  root0 := Elkies28.K28R080.datum182.root
  root1 := Elkies28.K28R080.datum183.root
  root2 := Elkies28.K28R080.datum184.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136350)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16199, by decide⟩ ⟨16200, by decide⟩ ⟨16201, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136350) = [(16199, 2), (16200, 2), (16201, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum182 ∈ Elkies28.K28C080.rawData := by simp [Elkies28.K28C080.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum183 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum184 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R080.datum182 (mem080 Elkies28.K28R080.datum182 hm0) ⟨16199, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R080.datum183 (mem081 Elkies28.K28R080.datum183 hm1) ⟨16200, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R080.datum184 (mem081 Elkies28.K28R080.datum184 hm2) ⟨16201, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136350

namespace Row136351
local instance : Fact (Nat.Prime 177301) := ⟨Elkies28.K28R080.datum186.prime⟩
noncomputable def split : SplitData 177301 where
  t0 := Elkies28.K28R080.datum186.translatedRoot
  t1 := Elkies28.K28R080.datum187.translatedRoot
  t2 := Elkies28.K28R080.datum188.translatedRoot
  exponent := Elkies28.K28R080.datum186.exponent
  root0 := Elkies28.K28R080.datum186.root
  root1 := Elkies28.K28R080.datum187.root
  root2 := Elkies28.K28R080.datum188.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136351)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16203, by decide⟩ ⟨16204, by decide⟩ ⟨16205, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136351) = [(16203, 2), (16204, 2), (16205, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum186 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum187 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum188 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R080.datum186 (mem081 Elkies28.K28R080.datum186 hm0) ⟨16203, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R080.datum187 (mem081 Elkies28.K28R080.datum187 hm1) ⟨16204, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R080.datum188 (mem081 Elkies28.K28R080.datum188 hm2) ⟨16205, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136351

namespace Row136352
local instance : Fact (Nat.Prime 177323) := ⟨Elkies28.K28R080.datum189.prime⟩
noncomputable def split : SplitData 177323 where
  t0 := Elkies28.K28R080.datum189.translatedRoot
  t1 := Elkies28.K28R080.datum190.translatedRoot
  t2 := Elkies28.K28R080.datum191.translatedRoot
  exponent := Elkies28.K28R080.datum189.exponent
  root0 := Elkies28.K28R080.datum189.root
  root1 := Elkies28.K28R080.datum190.root
  root2 := Elkies28.K28R080.datum191.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136352)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16206, by decide⟩ ⟨16207, by decide⟩ ⟨16208, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136352) = [(16206, 2), (16207, 2), (16208, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum189 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum190 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum191 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R080.datum189 (mem081 Elkies28.K28R080.datum189 hm0) ⟨16206, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R080.datum190 (mem081 Elkies28.K28R080.datum190 hm1) ⟨16207, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R080.datum191 (mem081 Elkies28.K28R080.datum191 hm2) ⟨16208, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136352

namespace Row136353
local instance : Fact (Nat.Prime 177409) := ⟨Elkies28.K28R080.datum193.prime⟩
noncomputable def split : SplitData 177409 where
  t0 := Elkies28.K28R080.datum193.translatedRoot
  t1 := Elkies28.K28R080.datum194.translatedRoot
  t2 := Elkies28.K28R080.datum195.translatedRoot
  exponent := Elkies28.K28R080.datum193.exponent
  root0 := Elkies28.K28R080.datum193.root
  root1 := Elkies28.K28R080.datum194.root
  root2 := Elkies28.K28R080.datum195.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136353)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16210, by decide⟩ ⟨16211, by decide⟩ ⟨16212, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136353) = [(16210, 2), (16211, 2), (16212, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum193 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum194 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum195 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R080.datum193 (mem081 Elkies28.K28R080.datum193 hm0) ⟨16210, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R080.datum194 (mem081 Elkies28.K28R080.datum194 hm1) ⟨16211, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R080.datum195 (mem081 Elkies28.K28R080.datum195 hm2) ⟨16212, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136353

namespace Row136354
local instance : Fact (Nat.Prime 177467) := ⟨Elkies28.K28R080.datum197.prime⟩
noncomputable def split : SplitData 177467 where
  t0 := Elkies28.K28R080.datum197.translatedRoot
  t1 := Elkies28.K28R080.datum198.translatedRoot
  t2 := Elkies28.K28R080.datum199.translatedRoot
  exponent := Elkies28.K28R080.datum197.exponent
  root0 := Elkies28.K28R080.datum197.root
  root1 := Elkies28.K28R080.datum198.root
  root2 := Elkies28.K28R080.datum199.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136354)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16214, by decide⟩ ⟨16215, by decide⟩ ⟨16216, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136354) = [(16214, 2), (16215, 2), (16216, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum197 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum198 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum199 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R080.datum197 (mem081 Elkies28.K28R080.datum197 hm0) ⟨16214, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R080.datum198 (mem081 Elkies28.K28R080.datum198 hm1) ⟨16215, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R080.datum199 (mem081 Elkies28.K28R080.datum199 hm2) ⟨16216, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136354

namespace Row136355
local instance : Fact (Nat.Prime 177473) := ⟨Elkies28.K28R081.datum000.prime⟩
noncomputable def split : SplitData 177473 where
  t0 := Elkies28.K28R081.datum000.translatedRoot
  t1 := Elkies28.K28R081.datum001.translatedRoot
  t2 := Elkies28.K28R081.datum002.translatedRoot
  exponent := Elkies28.K28R081.datum000.exponent
  root0 := Elkies28.K28R081.datum000.root
  root1 := Elkies28.K28R081.datum001.root
  root2 := Elkies28.K28R081.datum002.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136355)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16217, by decide⟩ ⟨16218, by decide⟩ ⟨16219, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136355) = [(16217, 2), (16218, 2), (16219, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum000 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum001 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum002 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R081.datum000 (mem081 Elkies28.K28R081.datum000 hm0) ⟨16217, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R081.datum001 (mem081 Elkies28.K28R081.datum001 hm1) ⟨16218, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R081.datum002 (mem081 Elkies28.K28R081.datum002 hm2) ⟨16219, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136355

namespace Row136356
local instance : Fact (Nat.Prime 177481) := ⟨Elkies28.K28R081.datum003.prime⟩
noncomputable def split : SplitData 177481 where
  t0 := Elkies28.K28R081.datum003.translatedRoot
  t1 := Elkies28.K28R081.datum004.translatedRoot
  t2 := Elkies28.K28R081.datum005.translatedRoot
  exponent := Elkies28.K28R081.datum003.exponent
  root0 := Elkies28.K28R081.datum003.root
  root1 := Elkies28.K28R081.datum004.root
  root2 := Elkies28.K28R081.datum005.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136356)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16220, by decide⟩ ⟨16221, by decide⟩ ⟨16222, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136356) = [(16220, 2), (16221, 2), (16222, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum003 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum004 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum005 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R081.datum003 (mem081 Elkies28.K28R081.datum003 hm0) ⟨16220, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R081.datum004 (mem081 Elkies28.K28R081.datum004 hm1) ⟨16221, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R081.datum005 (mem081 Elkies28.K28R081.datum005 hm2) ⟨16222, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136356

namespace Row136357
local instance : Fact (Nat.Prime 177589) := ⟨Elkies28.K28R081.datum008.prime⟩
noncomputable def split : SplitData 177589 where
  t0 := Elkies28.K28R081.datum008.translatedRoot
  t1 := Elkies28.K28R081.datum009.translatedRoot
  t2 := Elkies28.K28R081.datum010.translatedRoot
  exponent := Elkies28.K28R081.datum008.exponent
  root0 := Elkies28.K28R081.datum008.root
  root1 := Elkies28.K28R081.datum009.root
  root2 := Elkies28.K28R081.datum010.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136357)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16225, by decide⟩ ⟨16226, by decide⟩ ⟨16227, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136357) = [(16225, 2), (16226, 2), (16227, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum008 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum009 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum010 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R081.datum008 (mem081 Elkies28.K28R081.datum008 hm0) ⟨16225, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R081.datum009 (mem081 Elkies28.K28R081.datum009 hm1) ⟨16226, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R081.datum010 (mem081 Elkies28.K28R081.datum010 hm2) ⟨16227, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136357

namespace Row136358
local instance : Fact (Nat.Prime 177647) := ⟨Elkies28.K28R081.datum012.prime⟩
noncomputable def split : SplitData 177647 where
  t0 := Elkies28.K28R081.datum012.translatedRoot
  t1 := Elkies28.K28R081.datum013.translatedRoot
  t2 := Elkies28.K28R081.datum014.translatedRoot
  exponent := Elkies28.K28R081.datum012.exponent
  root0 := Elkies28.K28R081.datum012.root
  root1 := Elkies28.K28R081.datum013.root
  root2 := Elkies28.K28R081.datum014.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136358)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16229, by decide⟩ ⟨16230, by decide⟩ ⟨16231, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136358) = [(16229, 2), (16230, 2), (16231, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum012 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum013 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum014 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R081.datum012 (mem081 Elkies28.K28R081.datum012 hm0) ⟨16229, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R081.datum013 (mem081 Elkies28.K28R081.datum013 hm1) ⟨16230, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R081.datum014 (mem081 Elkies28.K28R081.datum014 hm2) ⟨16231, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136358

namespace Row136359
local instance : Fact (Nat.Prime 177691) := ⟨Elkies28.K28R081.datum017.prime⟩
noncomputable def split : SplitData 177691 where
  t0 := Elkies28.K28R081.datum017.translatedRoot
  t1 := Elkies28.K28R081.datum018.translatedRoot
  t2 := Elkies28.K28R081.datum019.translatedRoot
  exponent := Elkies28.K28R081.datum017.exponent
  root0 := Elkies28.K28R081.datum017.root
  root1 := Elkies28.K28R081.datum018.root
  root2 := Elkies28.K28R081.datum019.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136359)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16234, by decide⟩ ⟨16235, by decide⟩ ⟨16236, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136359) = [(16234, 2), (16235, 2), (16236, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum017 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum018 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum019 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R081.datum017 (mem081 Elkies28.K28R081.datum017 hm0) ⟨16234, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R081.datum018 (mem081 Elkies28.K28R081.datum018 hm1) ⟨16235, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R081.datum019 (mem081 Elkies28.K28R081.datum019 hm2) ⟨16236, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136359

namespace Row136360
local instance : Fact (Nat.Prime 177743) := ⟨Elkies28.K28R081.datum021.prime⟩
noncomputable def split : SplitData 177743 where
  t0 := Elkies28.K28R081.datum021.translatedRoot
  t1 := Elkies28.K28R081.datum022.translatedRoot
  t2 := Elkies28.K28R081.datum023.translatedRoot
  exponent := Elkies28.K28R081.datum021.exponent
  root0 := Elkies28.K28R081.datum021.root
  root1 := Elkies28.K28R081.datum022.root
  root2 := Elkies28.K28R081.datum023.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136360)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16238, by decide⟩ ⟨16239, by decide⟩ ⟨16240, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136360) = [(16238, 2), (16239, 2), (16240, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum021 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum022 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum023 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R081.datum021 (mem081 Elkies28.K28R081.datum021 hm0) ⟨16238, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R081.datum022 (mem081 Elkies28.K28R081.datum022 hm1) ⟨16239, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R081.datum023 (mem081 Elkies28.K28R081.datum023 hm2) ⟨16240, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136360

namespace Row136361
local instance : Fact (Nat.Prime 177949) := ⟨Elkies28.K28R081.datum035.prime⟩
noncomputable def split : SplitData 177949 where
  t0 := Elkies28.K28R081.datum035.translatedRoot
  t1 := Elkies28.K28R081.datum036.translatedRoot
  t2 := Elkies28.K28R081.datum037.translatedRoot
  exponent := Elkies28.K28R081.datum035.exponent
  root0 := Elkies28.K28R081.datum035.root
  root1 := Elkies28.K28R081.datum036.root
  root2 := Elkies28.K28R081.datum037.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136361)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16252, by decide⟩ ⟨16253, by decide⟩ ⟨16254, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136361) = [(16252, 2), (16253, 2), (16254, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum035 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum036 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum037 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R081.datum035 (mem081 Elkies28.K28R081.datum035 hm0) ⟨16252, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R081.datum036 (mem081 Elkies28.K28R081.datum036 hm1) ⟨16253, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R081.datum037 (mem081 Elkies28.K28R081.datum037 hm2) ⟨16254, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136361

namespace Row136362
local instance : Fact (Nat.Prime 178091) := ⟨Elkies28.K28R081.datum041.prime⟩
noncomputable def split : SplitData 178091 where
  t0 := Elkies28.K28R081.datum041.translatedRoot
  t1 := Elkies28.K28R081.datum042.translatedRoot
  t2 := Elkies28.K28R081.datum043.translatedRoot
  exponent := Elkies28.K28R081.datum041.exponent
  root0 := Elkies28.K28R081.datum041.root
  root1 := Elkies28.K28R081.datum042.root
  root2 := Elkies28.K28R081.datum043.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136362)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16258, by decide⟩ ⟨16259, by decide⟩ ⟨16260, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136362) = [(16258, 2), (16259, 2), (16260, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum041 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum042 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum043 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R081.datum041 (mem081 Elkies28.K28R081.datum041 hm0) ⟨16258, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R081.datum042 (mem081 Elkies28.K28R081.datum042 hm1) ⟨16259, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R081.datum043 (mem081 Elkies28.K28R081.datum043 hm2) ⟨16260, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136362

namespace Row136363
local instance : Fact (Nat.Prime 178093) := ⟨Elkies28.K28R081.datum044.prime⟩
noncomputable def split : SplitData 178093 where
  t0 := Elkies28.K28R081.datum044.translatedRoot
  t1 := Elkies28.K28R081.datum045.translatedRoot
  t2 := Elkies28.K28R081.datum046.translatedRoot
  exponent := Elkies28.K28R081.datum044.exponent
  root0 := Elkies28.K28R081.datum044.root
  root1 := Elkies28.K28R081.datum045.root
  root2 := Elkies28.K28R081.datum046.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136363)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16261, by decide⟩ ⟨16262, by decide⟩ ⟨16263, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136363) = [(16261, 2), (16262, 2), (16263, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum044 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum045 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum046 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R081.datum044 (mem081 Elkies28.K28R081.datum044 hm0) ⟨16261, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R081.datum045 (mem081 Elkies28.K28R081.datum045 hm1) ⟨16262, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R081.datum046 (mem081 Elkies28.K28R081.datum046 hm2) ⟨16263, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136363

namespace Row136364
local instance : Fact (Nat.Prime 178247) := ⟨Elkies28.K28R081.datum053.prime⟩
noncomputable def split : SplitData 178247 where
  t0 := Elkies28.K28R081.datum053.translatedRoot
  t1 := Elkies28.K28R081.datum054.translatedRoot
  t2 := Elkies28.K28R081.datum055.translatedRoot
  exponent := Elkies28.K28R081.datum053.exponent
  root0 := Elkies28.K28R081.datum053.root
  root1 := Elkies28.K28R081.datum054.root
  root2 := Elkies28.K28R081.datum055.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136364)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16270, by decide⟩ ⟨16271, by decide⟩ ⟨16272, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136364) = [(16270, 2), (16271, 2), (16272, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum053 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum054 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum055 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R081.datum053 (mem081 Elkies28.K28R081.datum053 hm0) ⟨16270, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R081.datum054 (mem081 Elkies28.K28R081.datum054 hm1) ⟨16271, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R081.datum055 (mem081 Elkies28.K28R081.datum055 hm2) ⟨16272, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136364

namespace Row136365
local instance : Fact (Nat.Prime 178259) := ⟨Elkies28.K28R081.datum056.prime⟩
noncomputable def split : SplitData 178259 where
  t0 := Elkies28.K28R081.datum056.translatedRoot
  t1 := Elkies28.K28R081.datum057.translatedRoot
  t2 := Elkies28.K28R081.datum058.translatedRoot
  exponent := Elkies28.K28R081.datum056.exponent
  root0 := Elkies28.K28R081.datum056.root
  root1 := Elkies28.K28R081.datum057.root
  root2 := Elkies28.K28R081.datum058.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136365)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16273, by decide⟩ ⟨16274, by decide⟩ ⟨16275, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136365) = [(16273, 2), (16274, 2), (16275, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum056 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum057 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum058 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R081.datum056 (mem081 Elkies28.K28R081.datum056 hm0) ⟨16273, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R081.datum057 (mem081 Elkies28.K28R081.datum057 hm1) ⟨16274, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R081.datum058 (mem081 Elkies28.K28R081.datum058 hm2) ⟨16275, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136365

namespace Row136366
local instance : Fact (Nat.Prime 178351) := ⟨Elkies28.K28R081.datum063.prime⟩
noncomputable def split : SplitData 178351 where
  t0 := Elkies28.K28R081.datum063.translatedRoot
  t1 := Elkies28.K28R081.datum064.translatedRoot
  t2 := Elkies28.K28R081.datum065.translatedRoot
  exponent := Elkies28.K28R081.datum063.exponent
  root0 := Elkies28.K28R081.datum063.root
  root1 := Elkies28.K28R081.datum064.root
  root2 := Elkies28.K28R081.datum065.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136366)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16280, by decide⟩ ⟨16281, by decide⟩ ⟨16282, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136366) = [(16280, 2), (16281, 2), (16282, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum063 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum064 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum065 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R081.datum063 (mem081 Elkies28.K28R081.datum063 hm0) ⟨16280, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R081.datum064 (mem081 Elkies28.K28R081.datum064 hm1) ⟨16281, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R081.datum065 (mem081 Elkies28.K28R081.datum065 hm2) ⟨16282, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136366

namespace Row136367
local instance : Fact (Nat.Prime 178397) := ⟨Elkies28.K28R081.datum066.prime⟩
noncomputable def split : SplitData 178397 where
  t0 := Elkies28.K28R081.datum066.translatedRoot
  t1 := Elkies28.K28R081.datum067.translatedRoot
  t2 := Elkies28.K28R081.datum068.translatedRoot
  exponent := Elkies28.K28R081.datum066.exponent
  root0 := Elkies28.K28R081.datum066.root
  root1 := Elkies28.K28R081.datum067.root
  root2 := Elkies28.K28R081.datum068.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136367)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16283, by decide⟩ ⟨16284, by decide⟩ ⟨16285, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136367) = [(16283, 2), (16284, 2), (16285, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum066 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum067 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum068 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R081.datum066 (mem081 Elkies28.K28R081.datum066 hm0) ⟨16283, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R081.datum067 (mem081 Elkies28.K28R081.datum067 hm1) ⟨16284, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R081.datum068 (mem081 Elkies28.K28R081.datum068 hm2) ⟨16285, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136367

namespace Row136368
local instance : Fact (Nat.Prime 178513) := ⟨Elkies28.K28R081.datum077.prime⟩
noncomputable def split : SplitData 178513 where
  t0 := Elkies28.K28R081.datum077.translatedRoot
  t1 := Elkies28.K28R081.datum078.translatedRoot
  t2 := Elkies28.K28R081.datum079.translatedRoot
  exponent := Elkies28.K28R081.datum077.exponent
  root0 := Elkies28.K28R081.datum077.root
  root1 := Elkies28.K28R081.datum078.root
  root2 := Elkies28.K28R081.datum079.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136368)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16294, by decide⟩ ⟨16295, by decide⟩ ⟨16296, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136368) = [(16294, 2), (16295, 2), (16296, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum077 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum078 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum079 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R081.datum077 (mem081 Elkies28.K28R081.datum077 hm0) ⟨16294, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R081.datum078 (mem081 Elkies28.K28R081.datum078 hm1) ⟨16295, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R081.datum079 (mem081 Elkies28.K28R081.datum079 hm2) ⟨16296, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136368

namespace Row136369
local instance : Fact (Nat.Prime 178603) := ⟨Elkies28.K28R081.datum082.prime⟩
noncomputable def split : SplitData 178603 where
  t0 := Elkies28.K28R081.datum082.translatedRoot
  t1 := Elkies28.K28R081.datum083.translatedRoot
  t2 := Elkies28.K28R081.datum084.translatedRoot
  exponent := Elkies28.K28R081.datum082.exponent
  root0 := Elkies28.K28R081.datum082.root
  root1 := Elkies28.K28R081.datum083.root
  root2 := Elkies28.K28R081.datum084.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136369)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16299, by decide⟩ ⟨16300, by decide⟩ ⟨16301, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136369) = [(16299, 2), (16300, 2), (16301, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum082 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum083 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum084 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R081.datum082 (mem081 Elkies28.K28R081.datum082 hm0) ⟨16299, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R081.datum083 (mem081 Elkies28.K28R081.datum083 hm1) ⟨16300, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R081.datum084 (mem081 Elkies28.K28R081.datum084 hm2) ⟨16301, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136369

namespace Row136370
local instance : Fact (Nat.Prime 178757) := ⟨Elkies28.K28R081.datum091.prime⟩
noncomputable def split : SplitData 178757 where
  t0 := Elkies28.K28R081.datum091.translatedRoot
  t1 := Elkies28.K28R081.datum092.translatedRoot
  t2 := Elkies28.K28R081.datum093.translatedRoot
  exponent := Elkies28.K28R081.datum091.exponent
  root0 := Elkies28.K28R081.datum091.root
  root1 := Elkies28.K28R081.datum092.root
  root2 := Elkies28.K28R081.datum093.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136370)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16308, by decide⟩ ⟨16309, by decide⟩ ⟨16310, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136370) = [(16308, 2), (16309, 2), (16310, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum091 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum092 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum093 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R081.datum091 (mem081 Elkies28.K28R081.datum091 hm0) ⟨16308, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R081.datum092 (mem081 Elkies28.K28R081.datum092 hm1) ⟨16309, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R081.datum093 (mem081 Elkies28.K28R081.datum093 hm2) ⟨16310, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136370

namespace Row136371
local instance : Fact (Nat.Prime 178793) := ⟨Elkies28.K28R081.datum095.prime⟩
noncomputable def split : SplitData 178793 where
  t0 := Elkies28.K28R081.datum095.translatedRoot
  t1 := Elkies28.K28R081.datum096.translatedRoot
  t2 := Elkies28.K28R081.datum097.translatedRoot
  exponent := Elkies28.K28R081.datum095.exponent
  root0 := Elkies28.K28R081.datum095.root
  root1 := Elkies28.K28R081.datum096.root
  root2 := Elkies28.K28R081.datum097.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136371)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16312, by decide⟩ ⟨16313, by decide⟩ ⟨16314, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136371) = [(16312, 2), (16313, 2), (16314, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum095 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum096 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum097 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R081.datum095 (mem081 Elkies28.K28R081.datum095 hm0) ⟨16312, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R081.datum096 (mem081 Elkies28.K28R081.datum096 hm1) ⟨16313, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R081.datum097 (mem081 Elkies28.K28R081.datum097 hm2) ⟨16314, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136371

namespace Row136372
local instance : Fact (Nat.Prime 178799) := ⟨Elkies28.K28R081.datum098.prime⟩
noncomputable def split : SplitData 178799 where
  t0 := Elkies28.K28R081.datum098.translatedRoot
  t1 := Elkies28.K28R081.datum099.translatedRoot
  t2 := Elkies28.K28R081.datum100.translatedRoot
  exponent := Elkies28.K28R081.datum098.exponent
  root0 := Elkies28.K28R081.datum098.root
  root1 := Elkies28.K28R081.datum099.root
  root2 := Elkies28.K28R081.datum100.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136372)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16315, by decide⟩ ⟨16316, by decide⟩ ⟨16317, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136372) = [(16315, 2), (16316, 2), (16317, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum098 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum099 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum100 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R081.datum098 (mem081 Elkies28.K28R081.datum098 hm0) ⟨16315, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R081.datum099 (mem081 Elkies28.K28R081.datum099 hm1) ⟨16316, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R081.datum100 (mem081 Elkies28.K28R081.datum100 hm2) ⟨16317, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136372

namespace Row136373
local instance : Fact (Nat.Prime 178807) := ⟨Elkies28.K28R081.datum101.prime⟩
noncomputable def split : SplitData 178807 where
  t0 := Elkies28.K28R081.datum101.translatedRoot
  t1 := Elkies28.K28R081.datum102.translatedRoot
  t2 := Elkies28.K28R081.datum103.translatedRoot
  exponent := Elkies28.K28R081.datum101.exponent
  root0 := Elkies28.K28R081.datum101.root
  root1 := Elkies28.K28R081.datum102.root
  root2 := Elkies28.K28R081.datum103.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136373)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16318, by decide⟩ ⟨16319, by decide⟩ ⟨16320, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136373) = [(16318, 2), (16319, 2), (16320, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum101 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum102 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum103 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R081.datum101 (mem081 Elkies28.K28R081.datum101 hm0) ⟨16318, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R081.datum102 (mem081 Elkies28.K28R081.datum102 hm1) ⟨16319, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R081.datum103 (mem081 Elkies28.K28R081.datum103 hm2) ⟨16320, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136373

namespace Row136374
local instance : Fact (Nat.Prime 178831) := ⟨Elkies28.K28R081.datum105.prime⟩
noncomputable def split : SplitData 178831 where
  t0 := Elkies28.K28R081.datum105.translatedRoot
  t1 := Elkies28.K28R081.datum106.translatedRoot
  t2 := Elkies28.K28R081.datum107.translatedRoot
  exponent := Elkies28.K28R081.datum105.exponent
  root0 := Elkies28.K28R081.datum105.root
  root1 := Elkies28.K28R081.datum106.root
  root2 := Elkies28.K28R081.datum107.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136374)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16322, by decide⟩ ⟨16323, by decide⟩ ⟨16324, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136374) = [(16322, 2), (16323, 2), (16324, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum105 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum106 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum107 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R081.datum105 (mem081 Elkies28.K28R081.datum105 hm0) ⟨16322, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R081.datum106 (mem081 Elkies28.K28R081.datum106 hm1) ⟨16323, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R081.datum107 (mem081 Elkies28.K28R081.datum107 hm2) ⟨16324, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136374

namespace Row136375
local instance : Fact (Nat.Prime 178877) := ⟨Elkies28.K28R081.datum110.prime⟩
noncomputable def split : SplitData 178877 where
  t0 := Elkies28.K28R081.datum110.translatedRoot
  t1 := Elkies28.K28R081.datum111.translatedRoot
  t2 := Elkies28.K28R081.datum112.translatedRoot
  exponent := Elkies28.K28R081.datum110.exponent
  root0 := Elkies28.K28R081.datum110.root
  root1 := Elkies28.K28R081.datum111.root
  root2 := Elkies28.K28R081.datum112.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136375)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16327, by decide⟩ ⟨16328, by decide⟩ ⟨16329, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136375) = [(16327, 2), (16328, 2), (16329, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum110 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum111 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum112 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R081.datum110 (mem081 Elkies28.K28R081.datum110 hm0) ⟨16327, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R081.datum111 (mem081 Elkies28.K28R081.datum111 hm1) ⟨16328, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R081.datum112 (mem081 Elkies28.K28R081.datum112 hm2) ⟨16329, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136375

namespace Row136376
local instance : Fact (Nat.Prime 178931) := ⟨Elkies28.K28R081.datum117.prime⟩
noncomputable def split : SplitData 178931 where
  t0 := Elkies28.K28R081.datum117.translatedRoot
  t1 := Elkies28.K28R081.datum118.translatedRoot
  t2 := Elkies28.K28R081.datum119.translatedRoot
  exponent := Elkies28.K28R081.datum117.exponent
  root0 := Elkies28.K28R081.datum117.root
  root1 := Elkies28.K28R081.datum118.root
  root2 := Elkies28.K28R081.datum119.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136376)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16334, by decide⟩ ⟨16335, by decide⟩ ⟨16336, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136376) = [(16334, 2), (16335, 2), (16336, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum117 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum118 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum119 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R081.datum117 (mem081 Elkies28.K28R081.datum117 hm0) ⟨16334, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R081.datum118 (mem081 Elkies28.K28R081.datum118 hm1) ⟨16335, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R081.datum119 (mem081 Elkies28.K28R081.datum119 hm2) ⟨16336, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136376

namespace Row136377
local instance : Fact (Nat.Prime 178939) := ⟨Elkies28.K28R081.datum121.prime⟩
noncomputable def split : SplitData 178939 where
  t0 := Elkies28.K28R081.datum121.translatedRoot
  t1 := Elkies28.K28R081.datum122.translatedRoot
  t2 := Elkies28.K28R081.datum123.translatedRoot
  exponent := Elkies28.K28R081.datum121.exponent
  root0 := Elkies28.K28R081.datum121.root
  root1 := Elkies28.K28R081.datum122.root
  root2 := Elkies28.K28R081.datum123.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136377)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16338, by decide⟩ ⟨16339, by decide⟩ ⟨16340, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136377) = [(16338, 2), (16339, 2), (16340, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum121 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum122 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum123 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R081.datum121 (mem081 Elkies28.K28R081.datum121 hm0) ⟨16338, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R081.datum122 (mem081 Elkies28.K28R081.datum122 hm1) ⟨16339, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R081.datum123 (mem081 Elkies28.K28R081.datum123 hm2) ⟨16340, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136377

namespace Row136378
local instance : Fact (Nat.Prime 179051) := ⟨Elkies28.K28R081.datum126.prime⟩
noncomputable def split : SplitData 179051 where
  t0 := Elkies28.K28R081.datum126.translatedRoot
  t1 := Elkies28.K28R081.datum127.translatedRoot
  t2 := Elkies28.K28R081.datum128.translatedRoot
  exponent := Elkies28.K28R081.datum126.exponent
  root0 := Elkies28.K28R081.datum126.root
  root1 := Elkies28.K28R081.datum127.root
  root2 := Elkies28.K28R081.datum128.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136378)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16343, by decide⟩ ⟨16344, by decide⟩ ⟨16345, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136378) = [(16343, 2), (16344, 2), (16345, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum126 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum127 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum128 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R081.datum126 (mem081 Elkies28.K28R081.datum126 hm0) ⟨16343, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R081.datum127 (mem081 Elkies28.K28R081.datum127 hm1) ⟨16344, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R081.datum128 (mem081 Elkies28.K28R081.datum128 hm2) ⟨16345, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136378

namespace Row136379
local instance : Fact (Nat.Prime 179143) := ⟨Elkies28.K28R081.datum131.prime⟩
noncomputable def split : SplitData 179143 where
  t0 := Elkies28.K28R081.datum131.translatedRoot
  t1 := Elkies28.K28R081.datum132.translatedRoot
  t2 := Elkies28.K28R081.datum133.translatedRoot
  exponent := Elkies28.K28R081.datum131.exponent
  root0 := Elkies28.K28R081.datum131.root
  root1 := Elkies28.K28R081.datum132.root
  root2 := Elkies28.K28R081.datum133.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136379)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16348, by decide⟩ ⟨16349, by decide⟩ ⟨16350, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136379) = [(16348, 2), (16349, 2), (16350, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum131 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum132 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum133 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R081.datum131 (mem081 Elkies28.K28R081.datum131 hm0) ⟨16348, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R081.datum132 (mem081 Elkies28.K28R081.datum132 hm1) ⟨16349, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R081.datum133 (mem081 Elkies28.K28R081.datum133 hm2) ⟨16350, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136379

namespace Row136380
local instance : Fact (Nat.Prime 179173) := ⟨Elkies28.K28R081.datum135.prime⟩
noncomputable def split : SplitData 179173 where
  t0 := Elkies28.K28R081.datum135.translatedRoot
  t1 := Elkies28.K28R081.datum136.translatedRoot
  t2 := Elkies28.K28R081.datum137.translatedRoot
  exponent := Elkies28.K28R081.datum135.exponent
  root0 := Elkies28.K28R081.datum135.root
  root1 := Elkies28.K28R081.datum136.root
  root2 := Elkies28.K28R081.datum137.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136380)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16352, by decide⟩ ⟨16353, by decide⟩ ⟨16354, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136380) = [(16352, 2), (16353, 2), (16354, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum135 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum136 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum137 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R081.datum135 (mem081 Elkies28.K28R081.datum135 hm0) ⟨16352, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R081.datum136 (mem081 Elkies28.K28R081.datum136 hm1) ⟨16353, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R081.datum137 (mem081 Elkies28.K28R081.datum137 hm2) ⟨16354, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136380

namespace Row136381
local instance : Fact (Nat.Prime 179411) := ⟨Elkies28.K28R081.datum147.prime⟩
noncomputable def split : SplitData 179411 where
  t0 := Elkies28.K28R081.datum147.translatedRoot
  t1 := Elkies28.K28R081.datum148.translatedRoot
  t2 := Elkies28.K28R081.datum149.translatedRoot
  exponent := Elkies28.K28R081.datum147.exponent
  root0 := Elkies28.K28R081.datum147.root
  root1 := Elkies28.K28R081.datum148.root
  root2 := Elkies28.K28R081.datum149.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136381)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16364, by decide⟩ ⟨16365, by decide⟩ ⟨16366, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136381) = [(16364, 2), (16365, 2), (16366, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum147 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum148 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum149 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R081.datum147 (mem081 Elkies28.K28R081.datum147 hm0) ⟨16364, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R081.datum148 (mem081 Elkies28.K28R081.datum148 hm1) ⟨16365, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R081.datum149 (mem081 Elkies28.K28R081.datum149 hm2) ⟨16366, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136381

namespace Row136382
local instance : Fact (Nat.Prime 179471) := ⟨Elkies28.K28R081.datum151.prime⟩
noncomputable def split : SplitData 179471 where
  t0 := Elkies28.K28R081.datum151.translatedRoot
  t1 := Elkies28.K28R081.datum152.translatedRoot
  t2 := Elkies28.K28R081.datum153.translatedRoot
  exponent := Elkies28.K28R081.datum151.exponent
  root0 := Elkies28.K28R081.datum151.root
  root1 := Elkies28.K28R081.datum152.root
  root2 := Elkies28.K28R081.datum153.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136382)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16368, by decide⟩ ⟨16369, by decide⟩ ⟨16370, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136382) = [(16368, 2), (16369, 2), (16370, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum151 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum152 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum153 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R081.datum151 (mem081 Elkies28.K28R081.datum151 hm0) ⟨16368, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R081.datum152 (mem081 Elkies28.K28R081.datum152 hm1) ⟨16369, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R081.datum153 (mem081 Elkies28.K28R081.datum153 hm2) ⟨16370, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136382

namespace Row136383
local instance : Fact (Nat.Prime 179573) := ⟨Elkies28.K28R081.datum160.prime⟩
noncomputable def split : SplitData 179573 where
  t0 := Elkies28.K28R081.datum160.translatedRoot
  t1 := Elkies28.K28R081.datum161.translatedRoot
  t2 := Elkies28.K28R081.datum162.translatedRoot
  exponent := Elkies28.K28R081.datum160.exponent
  root0 := Elkies28.K28R081.datum160.root
  root1 := Elkies28.K28R081.datum161.root
  root2 := Elkies28.K28R081.datum162.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136383)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16377, by decide⟩ ⟨16378, by decide⟩ ⟨16379, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136383) = [(16377, 2), (16378, 2), (16379, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum160 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum161 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum162 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R081.datum160 (mem081 Elkies28.K28R081.datum160 hm0) ⟨16377, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R081.datum161 (mem081 Elkies28.K28R081.datum161 hm1) ⟨16378, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R081.datum162 (mem081 Elkies28.K28R081.datum162 hm2) ⟨16379, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136383

namespace Row136384
local instance : Fact (Nat.Prime 179651) := ⟨Elkies28.K28R081.datum165.prime⟩
noncomputable def split : SplitData 179651 where
  t0 := Elkies28.K28R081.datum165.translatedRoot
  t1 := Elkies28.K28R081.datum166.translatedRoot
  t2 := Elkies28.K28R081.datum167.translatedRoot
  exponent := Elkies28.K28R081.datum165.exponent
  root0 := Elkies28.K28R081.datum165.root
  root1 := Elkies28.K28R081.datum166.root
  root2 := Elkies28.K28R081.datum167.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136384)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16382, by decide⟩ ⟨16383, by decide⟩ ⟨16384, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136384) = [(16382, 2), (16383, 2), (16384, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum165 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum166 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum167 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R081.datum165 (mem081 Elkies28.K28R081.datum165 hm0) ⟨16382, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R081.datum166 (mem081 Elkies28.K28R081.datum166 hm1) ⟨16383, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R081.datum167 (mem081 Elkies28.K28R081.datum167 hm2) ⟨16384, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136384

namespace Row136385
local instance : Fact (Nat.Prime 179657) := ⟨Elkies28.K28R081.datum168.prime⟩
noncomputable def split : SplitData 179657 where
  t0 := Elkies28.K28R081.datum168.translatedRoot
  t1 := Elkies28.K28R081.datum169.translatedRoot
  t2 := Elkies28.K28R081.datum170.translatedRoot
  exponent := Elkies28.K28R081.datum168.exponent
  root0 := Elkies28.K28R081.datum168.root
  root1 := Elkies28.K28R081.datum169.root
  root2 := Elkies28.K28R081.datum170.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136385)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16385, by decide⟩ ⟨16386, by decide⟩ ⟨16387, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136385) = [(16385, 2), (16386, 2), (16387, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum168 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum169 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum170 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R081.datum168 (mem081 Elkies28.K28R081.datum168 hm0) ⟨16385, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R081.datum169 (mem081 Elkies28.K28R081.datum169 hm1) ⟨16386, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R081.datum170 (mem081 Elkies28.K28R081.datum170 hm2) ⟨16387, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136385

namespace Row136386
local instance : Fact (Nat.Prime 179671) := ⟨Elkies28.K28R081.datum171.prime⟩
noncomputable def split : SplitData 179671 where
  t0 := Elkies28.K28R081.datum171.translatedRoot
  t1 := Elkies28.K28R081.datum172.translatedRoot
  t2 := Elkies28.K28R081.datum173.translatedRoot
  exponent := Elkies28.K28R081.datum171.exponent
  root0 := Elkies28.K28R081.datum171.root
  root1 := Elkies28.K28R081.datum172.root
  root2 := Elkies28.K28R081.datum173.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136386)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16388, by decide⟩ ⟨16389, by decide⟩ ⟨16390, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136386) = [(16388, 2), (16389, 2), (16390, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum171 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum172 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum173 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R081.datum171 (mem081 Elkies28.K28R081.datum171 hm0) ⟨16388, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R081.datum172 (mem081 Elkies28.K28R081.datum172 hm1) ⟨16389, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R081.datum173 (mem081 Elkies28.K28R081.datum173 hm2) ⟨16390, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136386

namespace Row136387
local instance : Fact (Nat.Prime 179689) := ⟨Elkies28.K28R081.datum174.prime⟩
noncomputable def split : SplitData 179689 where
  t0 := Elkies28.K28R081.datum174.translatedRoot
  t1 := Elkies28.K28R081.datum175.translatedRoot
  t2 := Elkies28.K28R081.datum176.translatedRoot
  exponent := Elkies28.K28R081.datum174.exponent
  root0 := Elkies28.K28R081.datum174.root
  root1 := Elkies28.K28R081.datum175.root
  root2 := Elkies28.K28R081.datum176.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136387)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16391, by decide⟩ ⟨16392, by decide⟩ ⟨16393, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136387) = [(16391, 2), (16392, 2), (16393, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum174 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum175 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum176 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R081.datum174 (mem081 Elkies28.K28R081.datum174 hm0) ⟨16391, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R081.datum175 (mem081 Elkies28.K28R081.datum175 hm1) ⟨16392, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R081.datum176 (mem081 Elkies28.K28R081.datum176 hm2) ⟨16393, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136387

namespace Row136388
local instance : Fact (Nat.Prime 179749) := ⟨Elkies28.K28R081.datum180.prime⟩
noncomputable def split : SplitData 179749 where
  t0 := Elkies28.K28R081.datum180.translatedRoot
  t1 := Elkies28.K28R081.datum181.translatedRoot
  t2 := Elkies28.K28R081.datum182.translatedRoot
  exponent := Elkies28.K28R081.datum180.exponent
  root0 := Elkies28.K28R081.datum180.root
  root1 := Elkies28.K28R081.datum181.root
  root2 := Elkies28.K28R081.datum182.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136388)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16397, by decide⟩ ⟨16398, by decide⟩ ⟨16399, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136388) = [(16397, 2), (16398, 2), (16399, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum180 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum181 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum182 ∈ Elkies28.K28C081.rawData := by simp [Elkies28.K28C081.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R081.datum180 (mem081 Elkies28.K28R081.datum180 hm0) ⟨16397, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R081.datum181 (mem081 Elkies28.K28R081.datum181 hm1) ⟨16398, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R081.datum182 (mem081 Elkies28.K28R081.datum182 hm2) ⟨16399, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136388

namespace Row136389
local instance : Fact (Nat.Prime 179779) := ⟨Elkies28.K28R081.datum183.prime⟩
noncomputable def split : SplitData 179779 where
  t0 := Elkies28.K28R081.datum183.translatedRoot
  t1 := Elkies28.K28R081.datum184.translatedRoot
  t2 := Elkies28.K28R081.datum185.translatedRoot
  exponent := Elkies28.K28R081.datum183.exponent
  root0 := Elkies28.K28R081.datum183.root
  root1 := Elkies28.K28R081.datum184.root
  root2 := Elkies28.K28R081.datum185.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136389)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16400, by decide⟩ ⟨16401, by decide⟩ ⟨16402, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136389) = [(16400, 2), (16401, 2), (16402, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum183 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum184 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum185 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R081.datum183 (mem082 Elkies28.K28R081.datum183 hm0) ⟨16400, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R081.datum184 (mem082 Elkies28.K28R081.datum184 hm1) ⟨16401, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R081.datum185 (mem082 Elkies28.K28R081.datum185 hm2) ⟨16402, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136389

namespace Row136390
local instance : Fact (Nat.Prime 179849) := ⟨Elkies28.K28R081.datum192.prime⟩
noncomputable def split : SplitData 179849 where
  t0 := Elkies28.K28R081.datum192.translatedRoot
  t1 := Elkies28.K28R081.datum193.translatedRoot
  t2 := Elkies28.K28R081.datum194.translatedRoot
  exponent := Elkies28.K28R081.datum192.exponent
  root0 := Elkies28.K28R081.datum192.root
  root1 := Elkies28.K28R081.datum193.root
  root2 := Elkies28.K28R081.datum194.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136390)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16409, by decide⟩ ⟨16410, by decide⟩ ⟨16411, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136390) = [(16409, 2), (16410, 2), (16411, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum192 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum193 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R081.datum194 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R081.datum192 (mem082 Elkies28.K28R081.datum192 hm0) ⟨16409, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R081.datum193 (mem082 Elkies28.K28R081.datum193 hm1) ⟨16410, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R081.datum194 (mem082 Elkies28.K28R081.datum194 hm2) ⟨16411, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136390

namespace Row136391
local instance : Fact (Nat.Prime 179953) := ⟨Elkies28.K28R082.datum001.prime⟩
noncomputable def split : SplitData 179953 where
  t0 := Elkies28.K28R082.datum001.translatedRoot
  t1 := Elkies28.K28R082.datum002.translatedRoot
  t2 := Elkies28.K28R082.datum003.translatedRoot
  exponent := Elkies28.K28R082.datum001.exponent
  root0 := Elkies28.K28R082.datum001.root
  root1 := Elkies28.K28R082.datum002.root
  root2 := Elkies28.K28R082.datum003.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136391)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16418, by decide⟩ ⟨16419, by decide⟩ ⟨16420, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136391) = [(16418, 2), (16419, 2), (16420, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum001 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum002 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum003 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R082.datum001 (mem082 Elkies28.K28R082.datum001 hm0) ⟨16418, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R082.datum002 (mem082 Elkies28.K28R082.datum002 hm1) ⟨16419, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R082.datum003 (mem082 Elkies28.K28R082.datum003 hm2) ⟨16420, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136391

namespace Row136392
local instance : Fact (Nat.Prime 179969) := ⟨Elkies28.K28R082.datum005.prime⟩
noncomputable def split : SplitData 179969 where
  t0 := Elkies28.K28R082.datum005.translatedRoot
  t1 := Elkies28.K28R082.datum006.translatedRoot
  t2 := Elkies28.K28R082.datum007.translatedRoot
  exponent := Elkies28.K28R082.datum005.exponent
  root0 := Elkies28.K28R082.datum005.root
  root1 := Elkies28.K28R082.datum006.root
  root2 := Elkies28.K28R082.datum007.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136392)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16422, by decide⟩ ⟨16423, by decide⟩ ⟨16424, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136392) = [(16422, 2), (16423, 2), (16424, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum005 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum006 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum007 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R082.datum005 (mem082 Elkies28.K28R082.datum005 hm0) ⟨16422, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R082.datum006 (mem082 Elkies28.K28R082.datum006 hm1) ⟨16423, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R082.datum007 (mem082 Elkies28.K28R082.datum007 hm2) ⟨16424, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136392

namespace Row136393
local instance : Fact (Nat.Prime 180001) := ⟨Elkies28.K28R082.datum008.prime⟩
noncomputable def split : SplitData 180001 where
  t0 := Elkies28.K28R082.datum008.translatedRoot
  t1 := Elkies28.K28R082.datum009.translatedRoot
  t2 := Elkies28.K28R082.datum010.translatedRoot
  exponent := Elkies28.K28R082.datum008.exponent
  root0 := Elkies28.K28R082.datum008.root
  root1 := Elkies28.K28R082.datum009.root
  root2 := Elkies28.K28R082.datum010.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136393)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16425, by decide⟩ ⟨16426, by decide⟩ ⟨16427, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136393) = [(16425, 2), (16426, 2), (16427, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum008 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum009 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum010 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R082.datum008 (mem082 Elkies28.K28R082.datum008 hm0) ⟨16425, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R082.datum009 (mem082 Elkies28.K28R082.datum009 hm1) ⟨16426, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R082.datum010 (mem082 Elkies28.K28R082.datum010 hm2) ⟨16427, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136393

namespace Row136394
local instance : Fact (Nat.Prime 180073) := ⟨Elkies28.K28R082.datum012.prime⟩
noncomputable def split : SplitData 180073 where
  t0 := Elkies28.K28R082.datum012.translatedRoot
  t1 := Elkies28.K28R082.datum013.translatedRoot
  t2 := Elkies28.K28R082.datum014.translatedRoot
  exponent := Elkies28.K28R082.datum012.exponent
  root0 := Elkies28.K28R082.datum012.root
  root1 := Elkies28.K28R082.datum013.root
  root2 := Elkies28.K28R082.datum014.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136394)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16429, by decide⟩ ⟨16430, by decide⟩ ⟨16431, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136394) = [(16429, 2), (16430, 2), (16431, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum012 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum013 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum014 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R082.datum012 (mem082 Elkies28.K28R082.datum012 hm0) ⟨16429, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R082.datum013 (mem082 Elkies28.K28R082.datum013 hm1) ⟨16430, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R082.datum014 (mem082 Elkies28.K28R082.datum014 hm2) ⟨16431, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136394

namespace Row136395
local instance : Fact (Nat.Prime 180161) := ⟨Elkies28.K28R082.datum016.prime⟩
noncomputable def split : SplitData 180161 where
  t0 := Elkies28.K28R082.datum016.translatedRoot
  t1 := Elkies28.K28R082.datum017.translatedRoot
  t2 := Elkies28.K28R082.datum018.translatedRoot
  exponent := Elkies28.K28R082.datum016.exponent
  root0 := Elkies28.K28R082.datum016.root
  root1 := Elkies28.K28R082.datum017.root
  root2 := Elkies28.K28R082.datum018.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136395)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16433, by decide⟩ ⟨16434, by decide⟩ ⟨16435, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136395) = [(16433, 2), (16434, 2), (16435, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum016 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum017 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum018 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R082.datum016 (mem082 Elkies28.K28R082.datum016 hm0) ⟨16433, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R082.datum017 (mem082 Elkies28.K28R082.datum017 hm1) ⟨16434, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R082.datum018 (mem082 Elkies28.K28R082.datum018 hm2) ⟨16435, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136395

namespace Row136396
local instance : Fact (Nat.Prime 180179) := ⟨Elkies28.K28R082.datum019.prime⟩
noncomputable def split : SplitData 180179 where
  t0 := Elkies28.K28R082.datum019.translatedRoot
  t1 := Elkies28.K28R082.datum020.translatedRoot
  t2 := Elkies28.K28R082.datum021.translatedRoot
  exponent := Elkies28.K28R082.datum019.exponent
  root0 := Elkies28.K28R082.datum019.root
  root1 := Elkies28.K28R082.datum020.root
  root2 := Elkies28.K28R082.datum021.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136396)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16436, by decide⟩ ⟨16437, by decide⟩ ⟨16438, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136396) = [(16436, 2), (16437, 2), (16438, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum019 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum020 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum021 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R082.datum019 (mem082 Elkies28.K28R082.datum019 hm0) ⟨16436, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R082.datum020 (mem082 Elkies28.K28R082.datum020 hm1) ⟨16437, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R082.datum021 (mem082 Elkies28.K28R082.datum021 hm2) ⟨16438, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136396

namespace Row136397
local instance : Fact (Nat.Prime 180317) := ⟨Elkies28.K28R082.datum034.prime⟩
noncomputable def split : SplitData 180317 where
  t0 := Elkies28.K28R082.datum034.translatedRoot
  t1 := Elkies28.K28R082.datum035.translatedRoot
  t2 := Elkies28.K28R082.datum036.translatedRoot
  exponent := Elkies28.K28R082.datum034.exponent
  root0 := Elkies28.K28R082.datum034.root
  root1 := Elkies28.K28R082.datum035.root
  root2 := Elkies28.K28R082.datum036.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136397)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16451, by decide⟩ ⟨16452, by decide⟩ ⟨16453, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136397) = [(16451, 2), (16452, 2), (16453, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum034 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum035 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum036 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R082.datum034 (mem082 Elkies28.K28R082.datum034 hm0) ⟨16451, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R082.datum035 (mem082 Elkies28.K28R082.datum035 hm1) ⟨16452, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R082.datum036 (mem082 Elkies28.K28R082.datum036 hm2) ⟨16453, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136397

namespace Row136398
local instance : Fact (Nat.Prime 180533) := ⟨Elkies28.K28R082.datum046.prime⟩
noncomputable def split : SplitData 180533 where
  t0 := Elkies28.K28R082.datum046.translatedRoot
  t1 := Elkies28.K28R082.datum047.translatedRoot
  t2 := Elkies28.K28R082.datum048.translatedRoot
  exponent := Elkies28.K28R082.datum046.exponent
  root0 := Elkies28.K28R082.datum046.root
  root1 := Elkies28.K28R082.datum047.root
  root2 := Elkies28.K28R082.datum048.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136398)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16463, by decide⟩ ⟨16464, by decide⟩ ⟨16465, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136398) = [(16463, 2), (16464, 2), (16465, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum046 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum047 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum048 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R082.datum046 (mem082 Elkies28.K28R082.datum046 hm0) ⟨16463, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R082.datum047 (mem082 Elkies28.K28R082.datum047 hm1) ⟨16464, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R082.datum048 (mem082 Elkies28.K28R082.datum048 hm2) ⟨16465, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136398

namespace Row136399
local instance : Fact (Nat.Prime 180569) := ⟨Elkies28.K28R082.datum050.prime⟩
noncomputable def split : SplitData 180569 where
  t0 := Elkies28.K28R082.datum050.translatedRoot
  t1 := Elkies28.K28R082.datum051.translatedRoot
  t2 := Elkies28.K28R082.datum052.translatedRoot
  exponent := Elkies28.K28R082.datum050.exponent
  root0 := Elkies28.K28R082.datum050.root
  root1 := Elkies28.K28R082.datum051.root
  root2 := Elkies28.K28R082.datum052.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136399)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16467, by decide⟩ ⟨16468, by decide⟩ ⟨16469, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136399) = [(16467, 2), (16468, 2), (16469, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum050 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum051 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum052 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R082.datum050 (mem082 Elkies28.K28R082.datum050 hm0) ⟨16467, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R082.datum051 (mem082 Elkies28.K28R082.datum051 hm1) ⟨16468, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R082.datum052 (mem082 Elkies28.K28R082.datum052 hm2) ⟨16469, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136399

namespace Row136400
local instance : Fact (Nat.Prime 180617) := ⟨Elkies28.K28R082.datum053.prime⟩
noncomputable def split : SplitData 180617 where
  t0 := Elkies28.K28R082.datum053.translatedRoot
  t1 := Elkies28.K28R082.datum054.translatedRoot
  t2 := Elkies28.K28R082.datum055.translatedRoot
  exponent := Elkies28.K28R082.datum053.exponent
  root0 := Elkies28.K28R082.datum053.root
  root1 := Elkies28.K28R082.datum054.root
  root2 := Elkies28.K28R082.datum055.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136400)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16470, by decide⟩ ⟨16471, by decide⟩ ⟨16472, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136400) = [(16470, 2), (16471, 2), (16472, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum053 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum054 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum055 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R082.datum053 (mem082 Elkies28.K28R082.datum053 hm0) ⟨16470, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R082.datum054 (mem082 Elkies28.K28R082.datum054 hm1) ⟨16471, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R082.datum055 (mem082 Elkies28.K28R082.datum055 hm2) ⟨16472, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136400

namespace Row136401
local instance : Fact (Nat.Prime 180623) := ⟨Elkies28.K28R082.datum056.prime⟩
noncomputable def split : SplitData 180623 where
  t0 := Elkies28.K28R082.datum056.translatedRoot
  t1 := Elkies28.K28R082.datum057.translatedRoot
  t2 := Elkies28.K28R082.datum058.translatedRoot
  exponent := Elkies28.K28R082.datum056.exponent
  root0 := Elkies28.K28R082.datum056.root
  root1 := Elkies28.K28R082.datum057.root
  root2 := Elkies28.K28R082.datum058.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136401)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16473, by decide⟩ ⟨16474, by decide⟩ ⟨16475, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136401) = [(16473, 2), (16474, 2), (16475, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum056 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum057 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum058 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R082.datum056 (mem082 Elkies28.K28R082.datum056 hm0) ⟨16473, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R082.datum057 (mem082 Elkies28.K28R082.datum057 hm1) ⟨16474, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R082.datum058 (mem082 Elkies28.K28R082.datum058 hm2) ⟨16475, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136401

namespace Row136402
local instance : Fact (Nat.Prime 180779) := ⟨Elkies28.K28R082.datum063.prime⟩
noncomputable def split : SplitData 180779 where
  t0 := Elkies28.K28R082.datum063.translatedRoot
  t1 := Elkies28.K28R082.datum064.translatedRoot
  t2 := Elkies28.K28R082.datum065.translatedRoot
  exponent := Elkies28.K28R082.datum063.exponent
  root0 := Elkies28.K28R082.datum063.root
  root1 := Elkies28.K28R082.datum064.root
  root2 := Elkies28.K28R082.datum065.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136402)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16480, by decide⟩ ⟨16481, by decide⟩ ⟨16482, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136402) = [(16480, 2), (16481, 2), (16482, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum063 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum064 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum065 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R082.datum063 (mem082 Elkies28.K28R082.datum063 hm0) ⟨16480, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R082.datum064 (mem082 Elkies28.K28R082.datum064 hm1) ⟨16481, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R082.datum065 (mem082 Elkies28.K28R082.datum065 hm2) ⟨16482, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136402

namespace Row136403
local instance : Fact (Nat.Prime 180793) := ⟨Elkies28.K28R082.datum066.prime⟩
noncomputable def split : SplitData 180793 where
  t0 := Elkies28.K28R082.datum066.translatedRoot
  t1 := Elkies28.K28R082.datum067.translatedRoot
  t2 := Elkies28.K28R082.datum068.translatedRoot
  exponent := Elkies28.K28R082.datum066.exponent
  root0 := Elkies28.K28R082.datum066.root
  root1 := Elkies28.K28R082.datum067.root
  root2 := Elkies28.K28R082.datum068.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136403)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16483, by decide⟩ ⟨16484, by decide⟩ ⟨16485, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136403) = [(16483, 2), (16484, 2), (16485, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum066 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum067 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum068 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R082.datum066 (mem082 Elkies28.K28R082.datum066 hm0) ⟨16483, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R082.datum067 (mem082 Elkies28.K28R082.datum067 hm1) ⟨16484, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R082.datum068 (mem082 Elkies28.K28R082.datum068 hm2) ⟨16485, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136403

namespace Row136404
local instance : Fact (Nat.Prime 181193) := ⟨Elkies28.K28R082.datum081.prime⟩
noncomputable def split : SplitData 181193 where
  t0 := Elkies28.K28R082.datum081.translatedRoot
  t1 := Elkies28.K28R082.datum082.translatedRoot
  t2 := Elkies28.K28R082.datum083.translatedRoot
  exponent := Elkies28.K28R082.datum081.exponent
  root0 := Elkies28.K28R082.datum081.root
  root1 := Elkies28.K28R082.datum082.root
  root2 := Elkies28.K28R082.datum083.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136404)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16498, by decide⟩ ⟨16499, by decide⟩ ⟨16500, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136404) = [(16498, 2), (16499, 2), (16500, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum081 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum082 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum083 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R082.datum081 (mem082 Elkies28.K28R082.datum081 hm0) ⟨16498, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R082.datum082 (mem082 Elkies28.K28R082.datum082 hm1) ⟨16499, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R082.datum083 (mem082 Elkies28.K28R082.datum083 hm2) ⟨16500, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136404

namespace Row136405
local instance : Fact (Nat.Prime 181211) := ⟨Elkies28.K28R082.datum084.prime⟩
noncomputable def split : SplitData 181211 where
  t0 := Elkies28.K28R082.datum084.translatedRoot
  t1 := Elkies28.K28R082.datum085.translatedRoot
  t2 := Elkies28.K28R082.datum086.translatedRoot
  exponent := Elkies28.K28R082.datum084.exponent
  root0 := Elkies28.K28R082.datum084.root
  root1 := Elkies28.K28R082.datum085.root
  root2 := Elkies28.K28R082.datum086.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136405)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16501, by decide⟩ ⟨16502, by decide⟩ ⟨16503, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136405) = [(16501, 2), (16502, 2), (16503, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum084 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum085 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum086 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R082.datum084 (mem082 Elkies28.K28R082.datum084 hm0) ⟨16501, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R082.datum085 (mem082 Elkies28.K28R082.datum085 hm1) ⟨16502, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R082.datum086 (mem082 Elkies28.K28R082.datum086 hm2) ⟨16503, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136405

namespace Row136406
local instance : Fact (Nat.Prime 181243) := ⟨Elkies28.K28R082.datum088.prime⟩
noncomputable def split : SplitData 181243 where
  t0 := Elkies28.K28R082.datum088.translatedRoot
  t1 := Elkies28.K28R082.datum089.translatedRoot
  t2 := Elkies28.K28R082.datum090.translatedRoot
  exponent := Elkies28.K28R082.datum088.exponent
  root0 := Elkies28.K28R082.datum088.root
  root1 := Elkies28.K28R082.datum089.root
  root2 := Elkies28.K28R082.datum090.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136406)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16505, by decide⟩ ⟨16506, by decide⟩ ⟨16507, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136406) = [(16505, 2), (16506, 2), (16507, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum088 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum089 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum090 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R082.datum088 (mem082 Elkies28.K28R082.datum088 hm0) ⟨16505, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R082.datum089 (mem082 Elkies28.K28R082.datum089 hm1) ⟨16506, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R082.datum090 (mem082 Elkies28.K28R082.datum090 hm2) ⟨16507, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136406

namespace Row136407
local instance : Fact (Nat.Prime 181301) := ⟨Elkies28.K28R082.datum094.prime⟩
noncomputable def split : SplitData 181301 where
  t0 := Elkies28.K28R082.datum094.translatedRoot
  t1 := Elkies28.K28R082.datum095.translatedRoot
  t2 := Elkies28.K28R082.datum096.translatedRoot
  exponent := Elkies28.K28R082.datum094.exponent
  root0 := Elkies28.K28R082.datum094.root
  root1 := Elkies28.K28R082.datum095.root
  root2 := Elkies28.K28R082.datum096.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136407)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16511, by decide⟩ ⟨16512, by decide⟩ ⟨16513, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136407) = [(16511, 2), (16512, 2), (16513, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum094 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum095 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum096 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R082.datum094 (mem082 Elkies28.K28R082.datum094 hm0) ⟨16511, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R082.datum095 (mem082 Elkies28.K28R082.datum095 hm1) ⟨16512, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R082.datum096 (mem082 Elkies28.K28R082.datum096 hm2) ⟨16513, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136407

namespace Row136408
local instance : Fact (Nat.Prime 181361) := ⟨Elkies28.K28R082.datum097.prime⟩
noncomputable def split : SplitData 181361 where
  t0 := Elkies28.K28R082.datum097.translatedRoot
  t1 := Elkies28.K28R082.datum098.translatedRoot
  t2 := Elkies28.K28R082.datum099.translatedRoot
  exponent := Elkies28.K28R082.datum097.exponent
  root0 := Elkies28.K28R082.datum097.root
  root1 := Elkies28.K28R082.datum098.root
  root2 := Elkies28.K28R082.datum099.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136408)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16514, by decide⟩ ⟨16515, by decide⟩ ⟨16516, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136408) = [(16514, 2), (16515, 2), (16516, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum097 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum098 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum099 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R082.datum097 (mem082 Elkies28.K28R082.datum097 hm0) ⟨16514, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R082.datum098 (mem082 Elkies28.K28R082.datum098 hm1) ⟨16515, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R082.datum099 (mem082 Elkies28.K28R082.datum099 hm2) ⟨16516, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136408

namespace Row136409
local instance : Fact (Nat.Prime 181459) := ⟨Elkies28.K28R082.datum104.prime⟩
noncomputable def split : SplitData 181459 where
  t0 := Elkies28.K28R082.datum104.translatedRoot
  t1 := Elkies28.K28R082.datum105.translatedRoot
  t2 := Elkies28.K28R082.datum106.translatedRoot
  exponent := Elkies28.K28R082.datum104.exponent
  root0 := Elkies28.K28R082.datum104.root
  root1 := Elkies28.K28R082.datum105.root
  root2 := Elkies28.K28R082.datum106.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136409)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16521, by decide⟩ ⟨16522, by decide⟩ ⟨16523, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136409) = [(16521, 2), (16522, 2), (16523, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum104 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum105 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum106 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R082.datum104 (mem082 Elkies28.K28R082.datum104 hm0) ⟨16521, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R082.datum105 (mem082 Elkies28.K28R082.datum105 hm1) ⟨16522, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R082.datum106 (mem082 Elkies28.K28R082.datum106 hm2) ⟨16523, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136409

namespace Row136410
local instance : Fact (Nat.Prime 181523) := ⟨Elkies28.K28R082.datum108.prime⟩
noncomputable def split : SplitData 181523 where
  t0 := Elkies28.K28R082.datum108.translatedRoot
  t1 := Elkies28.K28R082.datum109.translatedRoot
  t2 := Elkies28.K28R082.datum110.translatedRoot
  exponent := Elkies28.K28R082.datum108.exponent
  root0 := Elkies28.K28R082.datum108.root
  root1 := Elkies28.K28R082.datum109.root
  root2 := Elkies28.K28R082.datum110.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136410)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16525, by decide⟩ ⟨16526, by decide⟩ ⟨16527, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136410) = [(16525, 2), (16526, 2), (16527, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum108 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum109 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum110 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R082.datum108 (mem082 Elkies28.K28R082.datum108 hm0) ⟨16525, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R082.datum109 (mem082 Elkies28.K28R082.datum109 hm1) ⟨16526, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R082.datum110 (mem082 Elkies28.K28R082.datum110 hm2) ⟨16527, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136410

namespace Row136411
local instance : Fact (Nat.Prime 181609) := ⟨Elkies28.K28R082.datum114.prime⟩
noncomputable def split : SplitData 181609 where
  t0 := Elkies28.K28R082.datum114.translatedRoot
  t1 := Elkies28.K28R082.datum115.translatedRoot
  t2 := Elkies28.K28R082.datum116.translatedRoot
  exponent := Elkies28.K28R082.datum114.exponent
  root0 := Elkies28.K28R082.datum114.root
  root1 := Elkies28.K28R082.datum115.root
  root2 := Elkies28.K28R082.datum116.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136411)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16531, by decide⟩ ⟨16532, by decide⟩ ⟨16533, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136411) = [(16531, 2), (16532, 2), (16533, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum114 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum115 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum116 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R082.datum114 (mem082 Elkies28.K28R082.datum114 hm0) ⟨16531, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R082.datum115 (mem082 Elkies28.K28R082.datum115 hm1) ⟨16532, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R082.datum116 (mem082 Elkies28.K28R082.datum116 hm2) ⟨16533, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136411

namespace Row136412
local instance : Fact (Nat.Prime 181669) := ⟨Elkies28.K28R082.datum120.prime⟩
noncomputable def split : SplitData 181669 where
  t0 := Elkies28.K28R082.datum120.translatedRoot
  t1 := Elkies28.K28R082.datum121.translatedRoot
  t2 := Elkies28.K28R082.datum122.translatedRoot
  exponent := Elkies28.K28R082.datum120.exponent
  root0 := Elkies28.K28R082.datum120.root
  root1 := Elkies28.K28R082.datum121.root
  root2 := Elkies28.K28R082.datum122.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136412)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16537, by decide⟩ ⟨16538, by decide⟩ ⟨16539, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136412) = [(16537, 2), (16538, 2), (16539, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum120 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum121 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum122 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R082.datum120 (mem082 Elkies28.K28R082.datum120 hm0) ⟨16537, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R082.datum121 (mem082 Elkies28.K28R082.datum121 hm1) ⟨16538, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R082.datum122 (mem082 Elkies28.K28R082.datum122 hm2) ⟨16539, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136412

namespace Row136413
local instance : Fact (Nat.Prime 181721) := ⟨Elkies28.K28R082.datum125.prime⟩
noncomputable def split : SplitData 181721 where
  t0 := Elkies28.K28R082.datum125.translatedRoot
  t1 := Elkies28.K28R082.datum126.translatedRoot
  t2 := Elkies28.K28R082.datum127.translatedRoot
  exponent := Elkies28.K28R082.datum125.exponent
  root0 := Elkies28.K28R082.datum125.root
  root1 := Elkies28.K28R082.datum126.root
  root2 := Elkies28.K28R082.datum127.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136413)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16542, by decide⟩ ⟨16543, by decide⟩ ⟨16544, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136413) = [(16542, 2), (16543, 2), (16544, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum125 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum126 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum127 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R082.datum125 (mem082 Elkies28.K28R082.datum125 hm0) ⟨16542, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R082.datum126 (mem082 Elkies28.K28R082.datum126 hm1) ⟨16543, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R082.datum127 (mem082 Elkies28.K28R082.datum127 hm2) ⟨16544, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136413

namespace Row136414
local instance : Fact (Nat.Prime 181751) := ⟨Elkies28.K28R082.datum129.prime⟩
noncomputable def split : SplitData 181751 where
  t0 := Elkies28.K28R082.datum129.translatedRoot
  t1 := Elkies28.K28R082.datum130.translatedRoot
  t2 := Elkies28.K28R082.datum131.translatedRoot
  exponent := Elkies28.K28R082.datum129.exponent
  root0 := Elkies28.K28R082.datum129.root
  root1 := Elkies28.K28R082.datum130.root
  root2 := Elkies28.K28R082.datum131.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136414)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16546, by decide⟩ ⟨16547, by decide⟩ ⟨16548, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136414) = [(16546, 2), (16547, 2), (16548, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum129 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum130 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum131 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R082.datum129 (mem082 Elkies28.K28R082.datum129 hm0) ⟨16546, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R082.datum130 (mem082 Elkies28.K28R082.datum130 hm1) ⟨16547, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R082.datum131 (mem082 Elkies28.K28R082.datum131 hm2) ⟨16548, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136414

namespace Row136415
local instance : Fact (Nat.Prime 181757) := ⟨Elkies28.K28R082.datum132.prime⟩
noncomputable def split : SplitData 181757 where
  t0 := Elkies28.K28R082.datum132.translatedRoot
  t1 := Elkies28.K28R082.datum133.translatedRoot
  t2 := Elkies28.K28R082.datum134.translatedRoot
  exponent := Elkies28.K28R082.datum132.exponent
  root0 := Elkies28.K28R082.datum132.root
  root1 := Elkies28.K28R082.datum133.root
  root2 := Elkies28.K28R082.datum134.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136415)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16549, by decide⟩ ⟨16550, by decide⟩ ⟨16551, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136415) = [(16549, 2), (16550, 2), (16551, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum132 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum133 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum134 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R082.datum132 (mem082 Elkies28.K28R082.datum132 hm0) ⟨16549, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R082.datum133 (mem082 Elkies28.K28R082.datum133 hm1) ⟨16550, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R082.datum134 (mem082 Elkies28.K28R082.datum134 hm2) ⟨16551, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136415

namespace Row136416
local instance : Fact (Nat.Prime 181813) := ⟨Elkies28.K28R082.datum135.prime⟩
noncomputable def split : SplitData 181813 where
  t0 := Elkies28.K28R082.datum135.translatedRoot
  t1 := Elkies28.K28R082.datum136.translatedRoot
  t2 := Elkies28.K28R082.datum137.translatedRoot
  exponent := Elkies28.K28R082.datum135.exponent
  root0 := Elkies28.K28R082.datum135.root
  root1 := Elkies28.K28R082.datum136.root
  root2 := Elkies28.K28R082.datum137.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136416)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16552, by decide⟩ ⟨16553, by decide⟩ ⟨16554, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136416) = [(16552, 2), (16553, 2), (16554, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum135 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum136 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum137 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R082.datum135 (mem082 Elkies28.K28R082.datum135 hm0) ⟨16552, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R082.datum136 (mem082 Elkies28.K28R082.datum136 hm1) ⟨16553, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R082.datum137 (mem082 Elkies28.K28R082.datum137 hm2) ⟨16554, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136416

namespace Row136417
local instance : Fact (Nat.Prime 182057) := ⟨Elkies28.K28R082.datum154.prime⟩
noncomputable def split : SplitData 182057 where
  t0 := Elkies28.K28R082.datum154.translatedRoot
  t1 := Elkies28.K28R082.datum155.translatedRoot
  t2 := Elkies28.K28R082.datum156.translatedRoot
  exponent := Elkies28.K28R082.datum154.exponent
  root0 := Elkies28.K28R082.datum154.root
  root1 := Elkies28.K28R082.datum155.root
  root2 := Elkies28.K28R082.datum156.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136417)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16571, by decide⟩ ⟨16572, by decide⟩ ⟨16573, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136417) = [(16571, 2), (16572, 2), (16573, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum154 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum155 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum156 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R082.datum154 (mem082 Elkies28.K28R082.datum154 hm0) ⟨16571, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R082.datum155 (mem082 Elkies28.K28R082.datum155 hm1) ⟨16572, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R082.datum156 (mem082 Elkies28.K28R082.datum156 hm2) ⟨16573, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136417

namespace Row136418
local instance : Fact (Nat.Prime 182059) := ⟨Elkies28.K28R082.datum157.prime⟩
noncomputable def split : SplitData 182059 where
  t0 := Elkies28.K28R082.datum157.translatedRoot
  t1 := Elkies28.K28R082.datum158.translatedRoot
  t2 := Elkies28.K28R082.datum159.translatedRoot
  exponent := Elkies28.K28R082.datum157.exponent
  root0 := Elkies28.K28R082.datum157.root
  root1 := Elkies28.K28R082.datum158.root
  root2 := Elkies28.K28R082.datum159.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136418)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16574, by decide⟩ ⟨16575, by decide⟩ ⟨16576, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136418) = [(16574, 2), (16575, 2), (16576, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum157 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum158 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum159 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R082.datum157 (mem082 Elkies28.K28R082.datum157 hm0) ⟨16574, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R082.datum158 (mem082 Elkies28.K28R082.datum158 hm1) ⟨16575, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R082.datum159 (mem082 Elkies28.K28R082.datum159 hm2) ⟨16576, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136418

namespace Row136419
local instance : Fact (Nat.Prime 182177) := ⟨Elkies28.K28R082.datum167.prime⟩
noncomputable def split : SplitData 182177 where
  t0 := Elkies28.K28R082.datum167.translatedRoot
  t1 := Elkies28.K28R082.datum168.translatedRoot
  t2 := Elkies28.K28R082.datum169.translatedRoot
  exponent := Elkies28.K28R082.datum167.exponent
  root0 := Elkies28.K28R082.datum167.root
  root1 := Elkies28.K28R082.datum168.root
  root2 := Elkies28.K28R082.datum169.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136419)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16584, by decide⟩ ⟨16585, by decide⟩ ⟨16586, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136419) = [(16584, 2), (16585, 2), (16586, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum167 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum168 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum169 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R082.datum167 (mem082 Elkies28.K28R082.datum167 hm0) ⟨16584, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R082.datum168 (mem082 Elkies28.K28R082.datum168 hm1) ⟨16585, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R082.datum169 (mem082 Elkies28.K28R082.datum169 hm2) ⟨16586, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136419

namespace Row136420
local instance : Fact (Nat.Prime 182417) := ⟨Elkies28.K28R082.datum179.prime⟩
noncomputable def split : SplitData 182417 where
  t0 := Elkies28.K28R082.datum179.translatedRoot
  t1 := Elkies28.K28R082.datum180.translatedRoot
  t2 := Elkies28.K28R082.datum181.translatedRoot
  exponent := Elkies28.K28R082.datum179.exponent
  root0 := Elkies28.K28R082.datum179.root
  root1 := Elkies28.K28R082.datum180.root
  root2 := Elkies28.K28R082.datum181.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136420)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16596, by decide⟩ ⟨16597, by decide⟩ ⟨16598, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136420) = [(16596, 2), (16597, 2), (16598, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum179 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum180 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum181 ∈ Elkies28.K28C082.rawData := by simp [Elkies28.K28C082.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R082.datum179 (mem082 Elkies28.K28R082.datum179 hm0) ⟨16596, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R082.datum180 (mem082 Elkies28.K28R082.datum180 hm1) ⟨16597, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R082.datum181 (mem082 Elkies28.K28R082.datum181 hm2) ⟨16598, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136420

namespace Row136421
local instance : Fact (Nat.Prime 182443) := ⟨Elkies28.K28R082.datum183.prime⟩
noncomputable def split : SplitData 182443 where
  t0 := Elkies28.K28R082.datum183.translatedRoot
  t1 := Elkies28.K28R082.datum184.translatedRoot
  t2 := Elkies28.K28R082.datum185.translatedRoot
  exponent := Elkies28.K28R082.datum183.exponent
  root0 := Elkies28.K28R082.datum183.root
  root1 := Elkies28.K28R082.datum184.root
  root2 := Elkies28.K28R082.datum185.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136421)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16600, by decide⟩ ⟨16601, by decide⟩ ⟨16602, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136421) = [(16600, 2), (16601, 2), (16602, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum183 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum184 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum185 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R082.datum183 (mem083 Elkies28.K28R082.datum183 hm0) ⟨16600, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R082.datum184 (mem083 Elkies28.K28R082.datum184 hm1) ⟨16601, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R082.datum185 (mem083 Elkies28.K28R082.datum185 hm2) ⟨16602, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136421

namespace Row136422
local instance : Fact (Nat.Prime 182453) := ⟨Elkies28.K28R082.datum186.prime⟩
noncomputable def split : SplitData 182453 where
  t0 := Elkies28.K28R082.datum186.translatedRoot
  t1 := Elkies28.K28R082.datum187.translatedRoot
  t2 := Elkies28.K28R082.datum188.translatedRoot
  exponent := Elkies28.K28R082.datum186.exponent
  root0 := Elkies28.K28R082.datum186.root
  root1 := Elkies28.K28R082.datum187.root
  root2 := Elkies28.K28R082.datum188.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136422)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16603, by decide⟩ ⟨16604, by decide⟩ ⟨16605, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136422) = [(16603, 2), (16604, 2), (16605, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum186 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum187 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum188 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R082.datum186 (mem083 Elkies28.K28R082.datum186 hm0) ⟨16603, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R082.datum187 (mem083 Elkies28.K28R082.datum187 hm1) ⟨16604, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R082.datum188 (mem083 Elkies28.K28R082.datum188 hm2) ⟨16605, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136422

namespace Row136423
local instance : Fact (Nat.Prime 182489) := ⟨Elkies28.K28R082.datum190.prime⟩
noncomputable def split : SplitData 182489 where
  t0 := Elkies28.K28R082.datum190.translatedRoot
  t1 := Elkies28.K28R082.datum191.translatedRoot
  t2 := Elkies28.K28R082.datum192.translatedRoot
  exponent := Elkies28.K28R082.datum190.exponent
  root0 := Elkies28.K28R082.datum190.root
  root1 := Elkies28.K28R082.datum191.root
  root2 := Elkies28.K28R082.datum192.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136423)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16607, by decide⟩ ⟨16608, by decide⟩ ⟨16609, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136423) = [(16607, 2), (16608, 2), (16609, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum190 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum191 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum192 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R082.datum190 (mem083 Elkies28.K28R082.datum190 hm0) ⟨16607, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R082.datum191 (mem083 Elkies28.K28R082.datum191 hm1) ⟨16608, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R082.datum192 (mem083 Elkies28.K28R082.datum192 hm2) ⟨16609, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136423

namespace Row136424
local instance : Fact (Nat.Prime 182627) := ⟨Elkies28.K28R082.datum199.prime⟩
noncomputable def split : SplitData 182627 where
  t0 := Elkies28.K28R082.datum199.translatedRoot
  t1 := Elkies28.K28R083.datum000.translatedRoot
  t2 := Elkies28.K28R083.datum001.translatedRoot
  exponent := Elkies28.K28R082.datum199.exponent
  root0 := Elkies28.K28R082.datum199.root
  root1 := Elkies28.K28R083.datum000.root
  root2 := Elkies28.K28R083.datum001.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136424)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16616, by decide⟩ ⟨16617, by decide⟩ ⟨16618, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136424) = [(16616, 2), (16617, 2), (16618, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R082.datum199 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum000 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum001 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R082.datum199 (mem083 Elkies28.K28R082.datum199 hm0) ⟨16616, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R083.datum000 (mem083 Elkies28.K28R083.datum000 hm1) ⟨16617, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R083.datum001 (mem083 Elkies28.K28R083.datum001 hm2) ⟨16618, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136424

namespace Row136425
local instance : Fact (Nat.Prime 182657) := ⟨Elkies28.K28R083.datum003.prime⟩
noncomputable def split : SplitData 182657 where
  t0 := Elkies28.K28R083.datum003.translatedRoot
  t1 := Elkies28.K28R083.datum004.translatedRoot
  t2 := Elkies28.K28R083.datum005.translatedRoot
  exponent := Elkies28.K28R083.datum003.exponent
  root0 := Elkies28.K28R083.datum003.root
  root1 := Elkies28.K28R083.datum004.root
  root2 := Elkies28.K28R083.datum005.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136425)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16620, by decide⟩ ⟨16621, by decide⟩ ⟨16622, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136425) = [(16620, 2), (16621, 2), (16622, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum003 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum004 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum005 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R083.datum003 (mem083 Elkies28.K28R083.datum003 hm0) ⟨16620, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R083.datum004 (mem083 Elkies28.K28R083.datum004 hm1) ⟨16621, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R083.datum005 (mem083 Elkies28.K28R083.datum005 hm2) ⟨16622, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136425

namespace Row136426
local instance : Fact (Nat.Prime 182803) := ⟨Elkies28.K28R083.datum015.prime⟩
noncomputable def split : SplitData 182803 where
  t0 := Elkies28.K28R083.datum015.translatedRoot
  t1 := Elkies28.K28R083.datum016.translatedRoot
  t2 := Elkies28.K28R083.datum017.translatedRoot
  exponent := Elkies28.K28R083.datum015.exponent
  root0 := Elkies28.K28R083.datum015.root
  root1 := Elkies28.K28R083.datum016.root
  root2 := Elkies28.K28R083.datum017.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136426)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16632, by decide⟩ ⟨16633, by decide⟩ ⟨16634, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136426) = [(16632, 2), (16633, 2), (16634, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum015 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum016 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum017 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R083.datum015 (mem083 Elkies28.K28R083.datum015 hm0) ⟨16632, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R083.datum016 (mem083 Elkies28.K28R083.datum016 hm1) ⟨16633, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R083.datum017 (mem083 Elkies28.K28R083.datum017 hm2) ⟨16634, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136426

namespace Row136427
local instance : Fact (Nat.Prime 182899) := ⟨Elkies28.K28R083.datum021.prime⟩
noncomputable def split : SplitData 182899 where
  t0 := Elkies28.K28R083.datum021.translatedRoot
  t1 := Elkies28.K28R083.datum022.translatedRoot
  t2 := Elkies28.K28R083.datum023.translatedRoot
  exponent := Elkies28.K28R083.datum021.exponent
  root0 := Elkies28.K28R083.datum021.root
  root1 := Elkies28.K28R083.datum022.root
  root2 := Elkies28.K28R083.datum023.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136427)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16638, by decide⟩ ⟨16639, by decide⟩ ⟨16640, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136427) = [(16638, 2), (16639, 2), (16640, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum021 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum022 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum023 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R083.datum021 (mem083 Elkies28.K28R083.datum021 hm0) ⟨16638, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R083.datum022 (mem083 Elkies28.K28R083.datum022 hm1) ⟨16639, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R083.datum023 (mem083 Elkies28.K28R083.datum023 hm2) ⟨16640, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136427

namespace Row136428
local instance : Fact (Nat.Prime 182921) := ⟨Elkies28.K28R083.datum024.prime⟩
noncomputable def split : SplitData 182921 where
  t0 := Elkies28.K28R083.datum024.translatedRoot
  t1 := Elkies28.K28R083.datum025.translatedRoot
  t2 := Elkies28.K28R083.datum026.translatedRoot
  exponent := Elkies28.K28R083.datum024.exponent
  root0 := Elkies28.K28R083.datum024.root
  root1 := Elkies28.K28R083.datum025.root
  root2 := Elkies28.K28R083.datum026.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136428)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16641, by decide⟩ ⟨16642, by decide⟩ ⟨16643, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136428) = [(16641, 2), (16642, 2), (16643, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum024 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum025 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum026 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R083.datum024 (mem083 Elkies28.K28R083.datum024 hm0) ⟨16641, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R083.datum025 (mem083 Elkies28.K28R083.datum025 hm1) ⟨16642, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R083.datum026 (mem083 Elkies28.K28R083.datum026 hm2) ⟨16643, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136428

namespace Row136429
local instance : Fact (Nat.Prime 182927) := ⟨Elkies28.K28R083.datum027.prime⟩
noncomputable def split : SplitData 182927 where
  t0 := Elkies28.K28R083.datum027.translatedRoot
  t1 := Elkies28.K28R083.datum028.translatedRoot
  t2 := Elkies28.K28R083.datum029.translatedRoot
  exponent := Elkies28.K28R083.datum027.exponent
  root0 := Elkies28.K28R083.datum027.root
  root1 := Elkies28.K28R083.datum028.root
  root2 := Elkies28.K28R083.datum029.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136429)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16644, by decide⟩ ⟨16645, by decide⟩ ⟨16646, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136429) = [(16644, 2), (16645, 2), (16646, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum027 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum028 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum029 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R083.datum027 (mem083 Elkies28.K28R083.datum027 hm0) ⟨16644, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R083.datum028 (mem083 Elkies28.K28R083.datum028 hm1) ⟨16645, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R083.datum029 (mem083 Elkies28.K28R083.datum029 hm2) ⟨16646, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136429

namespace Row136430
local instance : Fact (Nat.Prime 183091) := ⟨Elkies28.K28R083.datum040.prime⟩
noncomputable def split : SplitData 183091 where
  t0 := Elkies28.K28R083.datum040.translatedRoot
  t1 := Elkies28.K28R083.datum041.translatedRoot
  t2 := Elkies28.K28R083.datum042.translatedRoot
  exponent := Elkies28.K28R083.datum040.exponent
  root0 := Elkies28.K28R083.datum040.root
  root1 := Elkies28.K28R083.datum041.root
  root2 := Elkies28.K28R083.datum042.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136430)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16657, by decide⟩ ⟨16658, by decide⟩ ⟨16659, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136430) = [(16657, 2), (16658, 2), (16659, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum040 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum041 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum042 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R083.datum040 (mem083 Elkies28.K28R083.datum040 hm0) ⟨16657, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R083.datum041 (mem083 Elkies28.K28R083.datum041 hm1) ⟨16658, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R083.datum042 (mem083 Elkies28.K28R083.datum042 hm2) ⟨16659, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136430

namespace Row136431
local instance : Fact (Nat.Prime 183119) := ⟨Elkies28.K28R083.datum043.prime⟩
noncomputable def split : SplitData 183119 where
  t0 := Elkies28.K28R083.datum043.translatedRoot
  t1 := Elkies28.K28R083.datum044.translatedRoot
  t2 := Elkies28.K28R083.datum045.translatedRoot
  exponent := Elkies28.K28R083.datum043.exponent
  root0 := Elkies28.K28R083.datum043.root
  root1 := Elkies28.K28R083.datum044.root
  root2 := Elkies28.K28R083.datum045.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136431)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16660, by decide⟩ ⟨16661, by decide⟩ ⟨16662, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136431) = [(16660, 2), (16661, 2), (16662, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum043 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum044 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum045 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R083.datum043 (mem083 Elkies28.K28R083.datum043 hm0) ⟨16660, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R083.datum044 (mem083 Elkies28.K28R083.datum044 hm1) ⟨16661, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R083.datum045 (mem083 Elkies28.K28R083.datum045 hm2) ⟨16662, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136431

namespace Row136432
local instance : Fact (Nat.Prime 183263) := ⟨Elkies28.K28R083.datum048.prime⟩
noncomputable def split : SplitData 183263 where
  t0 := Elkies28.K28R083.datum048.translatedRoot
  t1 := Elkies28.K28R083.datum049.translatedRoot
  t2 := Elkies28.K28R083.datum050.translatedRoot
  exponent := Elkies28.K28R083.datum048.exponent
  root0 := Elkies28.K28R083.datum048.root
  root1 := Elkies28.K28R083.datum049.root
  root2 := Elkies28.K28R083.datum050.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136432)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16665, by decide⟩ ⟨16666, by decide⟩ ⟨16667, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136432) = [(16665, 2), (16666, 2), (16667, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum048 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum049 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum050 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R083.datum048 (mem083 Elkies28.K28R083.datum048 hm0) ⟨16665, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R083.datum049 (mem083 Elkies28.K28R083.datum049 hm1) ⟨16666, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R083.datum050 (mem083 Elkies28.K28R083.datum050 hm2) ⟨16667, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136432

namespace Row136433
local instance : Fact (Nat.Prime 183437) := ⟨Elkies28.K28R083.datum063.prime⟩
noncomputable def split : SplitData 183437 where
  t0 := Elkies28.K28R083.datum063.translatedRoot
  t1 := Elkies28.K28R083.datum064.translatedRoot
  t2 := Elkies28.K28R083.datum065.translatedRoot
  exponent := Elkies28.K28R083.datum063.exponent
  root0 := Elkies28.K28R083.datum063.root
  root1 := Elkies28.K28R083.datum064.root
  root2 := Elkies28.K28R083.datum065.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136433)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16680, by decide⟩ ⟨16681, by decide⟩ ⟨16682, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136433) = [(16680, 2), (16681, 2), (16682, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum063 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum064 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum065 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R083.datum063 (mem083 Elkies28.K28R083.datum063 hm0) ⟨16680, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R083.datum064 (mem083 Elkies28.K28R083.datum064 hm1) ⟨16681, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R083.datum065 (mem083 Elkies28.K28R083.datum065 hm2) ⟨16682, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136433

namespace Row136434
local instance : Fact (Nat.Prime 183509) := ⟨Elkies28.K28R083.datum072.prime⟩
noncomputable def split : SplitData 183509 where
  t0 := Elkies28.K28R083.datum072.translatedRoot
  t1 := Elkies28.K28R083.datum073.translatedRoot
  t2 := Elkies28.K28R083.datum074.translatedRoot
  exponent := Elkies28.K28R083.datum072.exponent
  root0 := Elkies28.K28R083.datum072.root
  root1 := Elkies28.K28R083.datum073.root
  root2 := Elkies28.K28R083.datum074.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136434)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16689, by decide⟩ ⟨16690, by decide⟩ ⟨16691, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136434) = [(16689, 2), (16690, 2), (16691, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum072 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum073 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum074 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R083.datum072 (mem083 Elkies28.K28R083.datum072 hm0) ⟨16689, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R083.datum073 (mem083 Elkies28.K28R083.datum073 hm1) ⟨16690, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R083.datum074 (mem083 Elkies28.K28R083.datum074 hm2) ⟨16691, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136434

namespace Row136435
local instance : Fact (Nat.Prime 183511) := ⟨Elkies28.K28R083.datum075.prime⟩
noncomputable def split : SplitData 183511 where
  t0 := Elkies28.K28R083.datum075.translatedRoot
  t1 := Elkies28.K28R083.datum076.translatedRoot
  t2 := Elkies28.K28R083.datum077.translatedRoot
  exponent := Elkies28.K28R083.datum075.exponent
  root0 := Elkies28.K28R083.datum075.root
  root1 := Elkies28.K28R083.datum076.root
  root2 := Elkies28.K28R083.datum077.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136435)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16692, by decide⟩ ⟨16693, by decide⟩ ⟨16694, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136435) = [(16692, 2), (16693, 2), (16694, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum075 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum076 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum077 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R083.datum075 (mem083 Elkies28.K28R083.datum075 hm0) ⟨16692, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R083.datum076 (mem083 Elkies28.K28R083.datum076 hm1) ⟨16693, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R083.datum077 (mem083 Elkies28.K28R083.datum077 hm2) ⟨16694, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136435

namespace Row136436
local instance : Fact (Nat.Prime 183523) := ⟨Elkies28.K28R083.datum078.prime⟩
noncomputable def split : SplitData 183523 where
  t0 := Elkies28.K28R083.datum078.translatedRoot
  t1 := Elkies28.K28R083.datum079.translatedRoot
  t2 := Elkies28.K28R083.datum080.translatedRoot
  exponent := Elkies28.K28R083.datum078.exponent
  root0 := Elkies28.K28R083.datum078.root
  root1 := Elkies28.K28R083.datum079.root
  root2 := Elkies28.K28R083.datum080.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136436)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16695, by decide⟩ ⟨16696, by decide⟩ ⟨16697, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136436) = [(16695, 2), (16696, 2), (16697, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum078 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum079 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum080 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R083.datum078 (mem083 Elkies28.K28R083.datum078 hm0) ⟨16695, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R083.datum079 (mem083 Elkies28.K28R083.datum079 hm1) ⟨16696, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R083.datum080 (mem083 Elkies28.K28R083.datum080 hm2) ⟨16697, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136436

namespace Row136437
local instance : Fact (Nat.Prime 183571) := ⟨Elkies28.K28R083.datum082.prime⟩
noncomputable def split : SplitData 183571 where
  t0 := Elkies28.K28R083.datum082.translatedRoot
  t1 := Elkies28.K28R083.datum083.translatedRoot
  t2 := Elkies28.K28R083.datum084.translatedRoot
  exponent := Elkies28.K28R083.datum082.exponent
  root0 := Elkies28.K28R083.datum082.root
  root1 := Elkies28.K28R083.datum083.root
  root2 := Elkies28.K28R083.datum084.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136437)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16699, by decide⟩ ⟨16700, by decide⟩ ⟨16701, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136437) = [(16699, 2), (16700, 2), (16701, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum082 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum083 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum084 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R083.datum082 (mem083 Elkies28.K28R083.datum082 hm0) ⟨16699, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R083.datum083 (mem083 Elkies28.K28R083.datum083 hm1) ⟨16700, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R083.datum084 (mem083 Elkies28.K28R083.datum084 hm2) ⟨16701, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136437

namespace Row136438
local instance : Fact (Nat.Prime 183637) := ⟨Elkies28.K28R083.datum087.prime⟩
noncomputable def split : SplitData 183637 where
  t0 := Elkies28.K28R083.datum087.translatedRoot
  t1 := Elkies28.K28R083.datum088.translatedRoot
  t2 := Elkies28.K28R083.datum089.translatedRoot
  exponent := Elkies28.K28R083.datum087.exponent
  root0 := Elkies28.K28R083.datum087.root
  root1 := Elkies28.K28R083.datum088.root
  root2 := Elkies28.K28R083.datum089.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136438)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16704, by decide⟩ ⟨16705, by decide⟩ ⟨16706, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136438) = [(16704, 2), (16705, 2), (16706, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum087 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum088 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum089 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R083.datum087 (mem083 Elkies28.K28R083.datum087 hm0) ⟨16704, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R083.datum088 (mem083 Elkies28.K28R083.datum088 hm1) ⟨16705, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R083.datum089 (mem083 Elkies28.K28R083.datum089 hm2) ⟨16706, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136438

namespace Row136439
local instance : Fact (Nat.Prime 183661) := ⟨Elkies28.K28R083.datum090.prime⟩
noncomputable def split : SplitData 183661 where
  t0 := Elkies28.K28R083.datum090.translatedRoot
  t1 := Elkies28.K28R083.datum091.translatedRoot
  t2 := Elkies28.K28R083.datum092.translatedRoot
  exponent := Elkies28.K28R083.datum090.exponent
  root0 := Elkies28.K28R083.datum090.root
  root1 := Elkies28.K28R083.datum091.root
  root2 := Elkies28.K28R083.datum092.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136439)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16707, by decide⟩ ⟨16708, by decide⟩ ⟨16709, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136439) = [(16707, 2), (16708, 2), (16709, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum090 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum091 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum092 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R083.datum090 (mem083 Elkies28.K28R083.datum090 hm0) ⟨16707, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R083.datum091 (mem083 Elkies28.K28R083.datum091 hm1) ⟨16708, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R083.datum092 (mem083 Elkies28.K28R083.datum092 hm2) ⟨16709, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136439

namespace Row136440
local instance : Fact (Nat.Prime 183691) := ⟨Elkies28.K28R083.datum093.prime⟩
noncomputable def split : SplitData 183691 where
  t0 := Elkies28.K28R083.datum093.translatedRoot
  t1 := Elkies28.K28R083.datum094.translatedRoot
  t2 := Elkies28.K28R083.datum095.translatedRoot
  exponent := Elkies28.K28R083.datum093.exponent
  root0 := Elkies28.K28R083.datum093.root
  root1 := Elkies28.K28R083.datum094.root
  root2 := Elkies28.K28R083.datum095.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136440)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16710, by decide⟩ ⟨16711, by decide⟩ ⟨16712, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136440) = [(16710, 2), (16711, 2), (16712, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum093 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum094 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum095 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R083.datum093 (mem083 Elkies28.K28R083.datum093 hm0) ⟨16710, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R083.datum094 (mem083 Elkies28.K28R083.datum094 hm1) ⟨16711, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R083.datum095 (mem083 Elkies28.K28R083.datum095 hm2) ⟨16712, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136440

namespace Row136441
local instance : Fact (Nat.Prime 183709) := ⟨Elkies28.K28R083.datum098.prime⟩
noncomputable def split : SplitData 183709 where
  t0 := Elkies28.K28R083.datum098.translatedRoot
  t1 := Elkies28.K28R083.datum099.translatedRoot
  t2 := Elkies28.K28R083.datum100.translatedRoot
  exponent := Elkies28.K28R083.datum098.exponent
  root0 := Elkies28.K28R083.datum098.root
  root1 := Elkies28.K28R083.datum099.root
  root2 := Elkies28.K28R083.datum100.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136441)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16715, by decide⟩ ⟨16716, by decide⟩ ⟨16717, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136441) = [(16715, 2), (16716, 2), (16717, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum098 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum099 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum100 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R083.datum098 (mem083 Elkies28.K28R083.datum098 hm0) ⟨16715, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R083.datum099 (mem083 Elkies28.K28R083.datum099 hm1) ⟨16716, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R083.datum100 (mem083 Elkies28.K28R083.datum100 hm2) ⟨16717, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136441

namespace Row136442
local instance : Fact (Nat.Prime 183809) := ⟨Elkies28.K28R083.datum104.prime⟩
noncomputable def split : SplitData 183809 where
  t0 := Elkies28.K28R083.datum104.translatedRoot
  t1 := Elkies28.K28R083.datum105.translatedRoot
  t2 := Elkies28.K28R083.datum106.translatedRoot
  exponent := Elkies28.K28R083.datum104.exponent
  root0 := Elkies28.K28R083.datum104.root
  root1 := Elkies28.K28R083.datum105.root
  root2 := Elkies28.K28R083.datum106.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136442)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16721, by decide⟩ ⟨16722, by decide⟩ ⟨16723, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136442) = [(16721, 2), (16722, 2), (16723, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum104 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum105 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum106 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R083.datum104 (mem083 Elkies28.K28R083.datum104 hm0) ⟨16721, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R083.datum105 (mem083 Elkies28.K28R083.datum105 hm1) ⟨16722, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R083.datum106 (mem083 Elkies28.K28R083.datum106 hm2) ⟨16723, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136442

namespace Row136443
local instance : Fact (Nat.Prime 183917) := ⟨Elkies28.K28R083.datum112.prime⟩
noncomputable def split : SplitData 183917 where
  t0 := Elkies28.K28R083.datum112.translatedRoot
  t1 := Elkies28.K28R083.datum113.translatedRoot
  t2 := Elkies28.K28R083.datum114.translatedRoot
  exponent := Elkies28.K28R083.datum112.exponent
  root0 := Elkies28.K28R083.datum112.root
  root1 := Elkies28.K28R083.datum113.root
  root2 := Elkies28.K28R083.datum114.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136443)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16729, by decide⟩ ⟨16730, by decide⟩ ⟨16731, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136443) = [(16729, 2), (16730, 2), (16731, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum112 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum113 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum114 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R083.datum112 (mem083 Elkies28.K28R083.datum112 hm0) ⟨16729, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R083.datum113 (mem083 Elkies28.K28R083.datum113 hm1) ⟨16730, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R083.datum114 (mem083 Elkies28.K28R083.datum114 hm2) ⟨16731, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136443

namespace Row136444
local instance : Fact (Nat.Prime 184003) := ⟨Elkies28.K28R083.datum119.prime⟩
noncomputable def split : SplitData 184003 where
  t0 := Elkies28.K28R083.datum119.translatedRoot
  t1 := Elkies28.K28R083.datum120.translatedRoot
  t2 := Elkies28.K28R083.datum121.translatedRoot
  exponent := Elkies28.K28R083.datum119.exponent
  root0 := Elkies28.K28R083.datum119.root
  root1 := Elkies28.K28R083.datum120.root
  root2 := Elkies28.K28R083.datum121.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136444)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16736, by decide⟩ ⟨16737, by decide⟩ ⟨16738, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136444) = [(16736, 2), (16737, 2), (16738, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum119 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum120 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum121 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R083.datum119 (mem083 Elkies28.K28R083.datum119 hm0) ⟨16736, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R083.datum120 (mem083 Elkies28.K28R083.datum120 hm1) ⟨16737, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R083.datum121 (mem083 Elkies28.K28R083.datum121 hm2) ⟨16738, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136444

namespace Row136445
local instance : Fact (Nat.Prime 184043) := ⟨Elkies28.K28R083.datum125.prime⟩
noncomputable def split : SplitData 184043 where
  t0 := Elkies28.K28R083.datum125.translatedRoot
  t1 := Elkies28.K28R083.datum126.translatedRoot
  t2 := Elkies28.K28R083.datum127.translatedRoot
  exponent := Elkies28.K28R083.datum125.exponent
  root0 := Elkies28.K28R083.datum125.root
  root1 := Elkies28.K28R083.datum126.root
  root2 := Elkies28.K28R083.datum127.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136445)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16742, by decide⟩ ⟨16743, by decide⟩ ⟨16744, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136445) = [(16742, 2), (16743, 2), (16744, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum125 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum126 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum127 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R083.datum125 (mem083 Elkies28.K28R083.datum125 hm0) ⟨16742, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R083.datum126 (mem083 Elkies28.K28R083.datum126 hm1) ⟨16743, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R083.datum127 (mem083 Elkies28.K28R083.datum127 hm2) ⟨16744, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136445

namespace Row136446
local instance : Fact (Nat.Prime 184081) := ⟨Elkies28.K28R083.datum129.prime⟩
noncomputable def split : SplitData 184081 where
  t0 := Elkies28.K28R083.datum129.translatedRoot
  t1 := Elkies28.K28R083.datum130.translatedRoot
  t2 := Elkies28.K28R083.datum131.translatedRoot
  exponent := Elkies28.K28R083.datum129.exponent
  root0 := Elkies28.K28R083.datum129.root
  root1 := Elkies28.K28R083.datum130.root
  root2 := Elkies28.K28R083.datum131.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136446)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16746, by decide⟩ ⟨16747, by decide⟩ ⟨16748, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136446) = [(16746, 2), (16747, 2), (16748, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum129 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum130 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum131 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R083.datum129 (mem083 Elkies28.K28R083.datum129 hm0) ⟨16746, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R083.datum130 (mem083 Elkies28.K28R083.datum130 hm1) ⟨16747, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R083.datum131 (mem083 Elkies28.K28R083.datum131 hm2) ⟨16748, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136446

namespace Row136447
local instance : Fact (Nat.Prime 184279) := ⟨Elkies28.K28R083.datum138.prime⟩
noncomputable def split : SplitData 184279 where
  t0 := Elkies28.K28R083.datum138.translatedRoot
  t1 := Elkies28.K28R083.datum139.translatedRoot
  t2 := Elkies28.K28R083.datum140.translatedRoot
  exponent := Elkies28.K28R083.datum138.exponent
  root0 := Elkies28.K28R083.datum138.root
  root1 := Elkies28.K28R083.datum139.root
  root2 := Elkies28.K28R083.datum140.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136447)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16755, by decide⟩ ⟨16756, by decide⟩ ⟨16757, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136447) = [(16755, 2), (16756, 2), (16757, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum138 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum139 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum140 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R083.datum138 (mem083 Elkies28.K28R083.datum138 hm0) ⟨16755, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R083.datum139 (mem083 Elkies28.K28R083.datum139 hm1) ⟨16756, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R083.datum140 (mem083 Elkies28.K28R083.datum140 hm2) ⟨16757, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136447

def part000 : List (Fin 149155) := [rowFin 136348, rowFin 136349, rowFin 136350, rowFin 136351, rowFin 136352, rowFin 136353, rowFin 136354, rowFin 136355, rowFin 136356, rowFin 136357]

def part001 : List (Fin 149155) := [rowFin 136358, rowFin 136359, rowFin 136360, rowFin 136361, rowFin 136362, rowFin 136363, rowFin 136364, rowFin 136365, rowFin 136366, rowFin 136367]

def part002 : List (Fin 149155) := [rowFin 136368, rowFin 136369, rowFin 136370, rowFin 136371, rowFin 136372, rowFin 136373, rowFin 136374, rowFin 136375, rowFin 136376, rowFin 136377]

def part003 : List (Fin 149155) := [rowFin 136378, rowFin 136379, rowFin 136380, rowFin 136381, rowFin 136382, rowFin 136383, rowFin 136384, rowFin 136385, rowFin 136386, rowFin 136387]

def part004 : List (Fin 149155) := [rowFin 136388, rowFin 136389, rowFin 136390, rowFin 136391, rowFin 136392, rowFin 136393, rowFin 136394, rowFin 136395, rowFin 136396, rowFin 136397]

def part005 : List (Fin 149155) := [rowFin 136398, rowFin 136399, rowFin 136400, rowFin 136401, rowFin 136402, rowFin 136403, rowFin 136404, rowFin 136405, rowFin 136406, rowFin 136407]

def part006 : List (Fin 149155) := [rowFin 136408, rowFin 136409, rowFin 136410, rowFin 136411, rowFin 136412, rowFin 136413, rowFin 136414, rowFin 136415, rowFin 136416, rowFin 136417]

def part007 : List (Fin 149155) := [rowFin 136418, rowFin 136419, rowFin 136420, rowFin 136421, rowFin 136422, rowFin 136423, rowFin 136424, rowFin 136425, rowFin 136426, rowFin 136427]

def part008 : List (Fin 149155) := [rowFin 136428, rowFin 136429, rowFin 136430, rowFin 136431, rowFin 136432, rowFin 136433, rowFin 136434, rowFin 136435, rowFin 136436, rowFin 136437]

def part009 : List (Fin 149155) := [rowFin 136438, rowFin 136439, rowFin 136440, rowFin 136441, rowFin 136442, rowFin 136443, rowFin 136444, rowFin 136445, rowFin 136446, rowFin 136447]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136348.done (And.intro Row136349.done (And.intro Row136350.done (And.intro Row136351.done (And.intro Row136352.done (And.intro Row136353.done (And.intro Row136354.done (And.intro Row136355.done (And.intro Row136356.done (Row136357.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136358.done (And.intro Row136359.done (And.intro Row136360.done (And.intro Row136361.done (And.intro Row136362.done (And.intro Row136363.done (And.intro Row136364.done (And.intro Row136365.done (And.intro Row136366.done (Row136367.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136368.done (And.intro Row136369.done (And.intro Row136370.done (And.intro Row136371.done (And.intro Row136372.done (And.intro Row136373.done (And.intro Row136374.done (And.intro Row136375.done (And.intro Row136376.done (Row136377.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136378.done (And.intro Row136379.done (And.intro Row136380.done (And.intro Row136381.done (And.intro Row136382.done (And.intro Row136383.done (And.intro Row136384.done (And.intro Row136385.done (And.intro Row136386.done (Row136387.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136388.done (And.intro Row136389.done (And.intro Row136390.done (And.intro Row136391.done (And.intro Row136392.done (And.intro Row136393.done (And.intro Row136394.done (And.intro Row136395.done (And.intro Row136396.done (Row136397.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136398.done (And.intro Row136399.done (And.intro Row136400.done (And.intro Row136401.done (And.intro Row136402.done (And.intro Row136403.done (And.intro Row136404.done (And.intro Row136405.done (And.intro Row136406.done (Row136407.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136408.done (And.intro Row136409.done (And.intro Row136410.done (And.intro Row136411.done (And.intro Row136412.done (And.intro Row136413.done (And.intro Row136414.done (And.intro Row136415.done (And.intro Row136416.done (Row136417.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136418.done (And.intro Row136419.done (And.intro Row136420.done (And.intro Row136421.done (And.intro Row136422.done (And.intro Row136423.done (And.intro Row136424.done (And.intro Row136425.done (And.intro Row136426.done (Row136427.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136428.done (And.intro Row136429.done (And.intro Row136430.done (And.intro Row136431.done (And.intro Row136432.done (And.intro Row136433.done (And.intro Row136434.done (And.intro Row136435.done (And.intro Row136436.done (Row136437.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136438.done (And.intro Row136439.done (And.intro Row136440.done (And.intro Row136441.done (And.intro Row136442.done (And.intro Row136443.done (And.intro Row136444.done (And.intro Row136445.done (And.intro Row136446.done (Row136447.done)))))))))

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
end Elkies28.ScalarShards.G028
