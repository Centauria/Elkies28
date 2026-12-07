import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Q026
import roots.K28Q027
import roots.K28Q028

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G048
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem140 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C140.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N002.rawData,
    Elkies28.K28T00N017.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))))

private lemma mem141 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C141.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N002.rawData,
    Elkies28.K28T00N017.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))

private lemma mem142 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C142.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N002.rawData,
    Elkies28.K28T00N017.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr h))))))))))))))))))

private lemma mem143 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C143.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N002.rawData,
    Elkies28.K28T00N017.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr h)))))))))))))))))

private lemma mem144 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C144.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N002.rawData,
    Elkies28.K28T00N018.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))))))))))))))))))

namespace Row138348
local instance : Fact (Nat.Prime 326663) := ⟨Elkies28.K28Q026.datum334.prime⟩
noncomputable def split : SplitData 326663 where
  t0 := Elkies28.K28Q026.datum334.translatedRoot
  t1 := Elkies28.K28Q026.datum335.translatedRoot
  t2 := Elkies28.K28Q026.datum336.translatedRoot
  exponent := Elkies28.K28Q026.datum334.exponent
  root0 := Elkies28.K28Q026.datum334.root
  root1 := Elkies28.K28Q026.datum335.root
  root2 := Elkies28.K28Q026.datum336.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138348)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28151, by decide⟩ ⟨28152, by decide⟩ ⟨28153, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138348) = [(28151, 2), (28152, 2), (28153, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum334 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum335 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum336 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q026.datum334 (mem140 Elkies28.K28Q026.datum334 hm0) ⟨28151, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum335 (mem140 Elkies28.K28Q026.datum335 hm1) ⟨28152, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum336 (mem140 Elkies28.K28Q026.datum336 hm2) ⟨28153, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138348

namespace Row138349
local instance : Fact (Nat.Prime 326831) := ⟨Elkies28.K28Q026.datum343.prime⟩
noncomputable def split : SplitData 326831 where
  t0 := Elkies28.K28Q026.datum343.translatedRoot
  t1 := Elkies28.K28Q026.datum344.translatedRoot
  t2 := Elkies28.K28Q026.datum345.translatedRoot
  exponent := Elkies28.K28Q026.datum343.exponent
  root0 := Elkies28.K28Q026.datum343.root
  root1 := Elkies28.K28Q026.datum344.root
  root2 := Elkies28.K28Q026.datum345.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138349)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28160, by decide⟩ ⟨28161, by decide⟩ ⟨28162, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138349) = [(28160, 2), (28161, 2), (28162, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum343 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum344 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum345 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q026.datum343 (mem140 Elkies28.K28Q026.datum343 hm0) ⟨28160, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum344 (mem140 Elkies28.K28Q026.datum344 hm1) ⟨28161, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum345 (mem140 Elkies28.K28Q026.datum345 hm2) ⟨28162, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138349

namespace Row138350
local instance : Fact (Nat.Prime 326869) := ⟨Elkies28.K28Q026.datum348.prime⟩
noncomputable def split : SplitData 326869 where
  t0 := Elkies28.K28Q026.datum348.translatedRoot
  t1 := Elkies28.K28Q026.datum349.translatedRoot
  t2 := Elkies28.K28Q026.datum350.translatedRoot
  exponent := Elkies28.K28Q026.datum348.exponent
  root0 := Elkies28.K28Q026.datum348.root
  root1 := Elkies28.K28Q026.datum349.root
  root2 := Elkies28.K28Q026.datum350.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138350)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28165, by decide⟩ ⟨28166, by decide⟩ ⟨28167, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138350) = [(28165, 2), (28166, 2), (28167, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum348 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum349 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum350 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q026.datum348 (mem140 Elkies28.K28Q026.datum348 hm0) ⟨28165, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum349 (mem140 Elkies28.K28Q026.datum349 hm1) ⟨28166, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum350 (mem140 Elkies28.K28Q026.datum350 hm2) ⟨28167, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138350

namespace Row138351
local instance : Fact (Nat.Prime 326939) := ⟨Elkies28.K28Q026.datum354.prime⟩
noncomputable def split : SplitData 326939 where
  t0 := Elkies28.K28Q026.datum354.translatedRoot
  t1 := Elkies28.K28Q026.datum355.translatedRoot
  t2 := Elkies28.K28Q026.datum356.translatedRoot
  exponent := Elkies28.K28Q026.datum354.exponent
  root0 := Elkies28.K28Q026.datum354.root
  root1 := Elkies28.K28Q026.datum355.root
  root2 := Elkies28.K28Q026.datum356.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138351)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28171, by decide⟩ ⟨28172, by decide⟩ ⟨28173, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138351) = [(28171, 2), (28172, 2), (28173, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum354 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum355 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum356 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q026.datum354 (mem140 Elkies28.K28Q026.datum354 hm0) ⟨28171, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum355 (mem140 Elkies28.K28Q026.datum355 hm1) ⟨28172, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum356 (mem140 Elkies28.K28Q026.datum356 hm2) ⟨28173, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138351

namespace Row138352
local instance : Fact (Nat.Prime 326941) := ⟨Elkies28.K28Q026.datum357.prime⟩
noncomputable def split : SplitData 326941 where
  t0 := Elkies28.K28Q026.datum357.translatedRoot
  t1 := Elkies28.K28Q026.datum358.translatedRoot
  t2 := Elkies28.K28Q026.datum359.translatedRoot
  exponent := Elkies28.K28Q026.datum357.exponent
  root0 := Elkies28.K28Q026.datum357.root
  root1 := Elkies28.K28Q026.datum358.root
  root2 := Elkies28.K28Q026.datum359.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138352)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28174, by decide⟩ ⟨28175, by decide⟩ ⟨28176, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138352) = [(28174, 2), (28175, 2), (28176, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum357 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum358 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum359 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q026.datum357 (mem140 Elkies28.K28Q026.datum357 hm0) ⟨28174, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum358 (mem140 Elkies28.K28Q026.datum358 hm1) ⟨28175, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum359 (mem140 Elkies28.K28Q026.datum359 hm2) ⟨28176, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138352

namespace Row138353
local instance : Fact (Nat.Prime 327001) := ⟨Elkies28.K28Q026.datum365.prime⟩
noncomputable def split : SplitData 327001 where
  t0 := Elkies28.K28Q026.datum365.translatedRoot
  t1 := Elkies28.K28Q026.datum366.translatedRoot
  t2 := Elkies28.K28Q026.datum367.translatedRoot
  exponent := Elkies28.K28Q026.datum365.exponent
  root0 := Elkies28.K28Q026.datum365.root
  root1 := Elkies28.K28Q026.datum366.root
  root2 := Elkies28.K28Q026.datum367.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138353)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28182, by decide⟩ ⟨28183, by decide⟩ ⟨28184, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138353) = [(28182, 2), (28183, 2), (28184, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum365 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum366 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum367 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q026.datum365 (mem140 Elkies28.K28Q026.datum365 hm0) ⟨28182, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum366 (mem140 Elkies28.K28Q026.datum366 hm1) ⟨28183, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum367 (mem140 Elkies28.K28Q026.datum367 hm2) ⟨28184, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138353

namespace Row138354
local instance : Fact (Nat.Prime 327023) := ⟨Elkies28.K28Q026.datum370.prime⟩
noncomputable def split : SplitData 327023 where
  t0 := Elkies28.K28Q026.datum370.translatedRoot
  t1 := Elkies28.K28Q026.datum371.translatedRoot
  t2 := Elkies28.K28Q026.datum372.translatedRoot
  exponent := Elkies28.K28Q026.datum370.exponent
  root0 := Elkies28.K28Q026.datum370.root
  root1 := Elkies28.K28Q026.datum371.root
  root2 := Elkies28.K28Q026.datum372.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138354)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28187, by decide⟩ ⟨28188, by decide⟩ ⟨28189, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138354) = [(28187, 2), (28188, 2), (28189, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum370 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum371 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum372 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q026.datum370 (mem140 Elkies28.K28Q026.datum370 hm0) ⟨28187, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum371 (mem140 Elkies28.K28Q026.datum371 hm1) ⟨28188, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum372 (mem140 Elkies28.K28Q026.datum372 hm2) ⟨28189, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138354

namespace Row138355
local instance : Fact (Nat.Prime 327179) := ⟨Elkies28.K28Q026.datum375.prime⟩
noncomputable def split : SplitData 327179 where
  t0 := Elkies28.K28Q026.datum375.translatedRoot
  t1 := Elkies28.K28Q026.datum376.translatedRoot
  t2 := Elkies28.K28Q026.datum377.translatedRoot
  exponent := Elkies28.K28Q026.datum375.exponent
  root0 := Elkies28.K28Q026.datum375.root
  root1 := Elkies28.K28Q026.datum376.root
  root2 := Elkies28.K28Q026.datum377.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138355)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28192, by decide⟩ ⟨28193, by decide⟩ ⟨28194, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138355) = [(28192, 2), (28193, 2), (28194, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum375 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum376 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum377 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q026.datum375 (mem140 Elkies28.K28Q026.datum375 hm0) ⟨28192, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum376 (mem140 Elkies28.K28Q026.datum376 hm1) ⟨28193, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum377 (mem140 Elkies28.K28Q026.datum377 hm2) ⟨28194, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138355

namespace Row138356
local instance : Fact (Nat.Prime 327251) := ⟨Elkies28.K28Q026.datum381.prime⟩
noncomputable def split : SplitData 327251 where
  t0 := Elkies28.K28Q026.datum381.translatedRoot
  t1 := Elkies28.K28Q026.datum382.translatedRoot
  t2 := Elkies28.K28Q026.datum383.translatedRoot
  exponent := Elkies28.K28Q026.datum381.exponent
  root0 := Elkies28.K28Q026.datum381.root
  root1 := Elkies28.K28Q026.datum382.root
  root2 := Elkies28.K28Q026.datum383.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138356)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28198, by decide⟩ ⟨28199, by decide⟩ ⟨28200, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138356) = [(28198, 2), (28199, 2), (28200, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum381 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum382 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum383 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q026.datum381 (mem140 Elkies28.K28Q026.datum381 hm0) ⟨28198, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum382 (mem140 Elkies28.K28Q026.datum382 hm1) ⟨28199, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum383 (mem141 Elkies28.K28Q026.datum383 hm2) ⟨28200, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138356

namespace Row138357
local instance : Fact (Nat.Prime 327311) := ⟨Elkies28.K28Q026.datum387.prime⟩
noncomputable def split : SplitData 327311 where
  t0 := Elkies28.K28Q026.datum387.translatedRoot
  t1 := Elkies28.K28Q026.datum388.translatedRoot
  t2 := Elkies28.K28Q026.datum389.translatedRoot
  exponent := Elkies28.K28Q026.datum387.exponent
  root0 := Elkies28.K28Q026.datum387.root
  root1 := Elkies28.K28Q026.datum388.root
  root2 := Elkies28.K28Q026.datum389.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138357)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28204, by decide⟩ ⟨28205, by decide⟩ ⟨28206, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138357) = [(28204, 2), (28205, 2), (28206, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum387 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum388 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum389 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q026.datum387 (mem141 Elkies28.K28Q026.datum387 hm0) ⟨28204, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum388 (mem141 Elkies28.K28Q026.datum388 hm1) ⟨28205, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum389 (mem141 Elkies28.K28Q026.datum389 hm2) ⟨28206, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138357

namespace Row138358
local instance : Fact (Nat.Prime 327319) := ⟨Elkies28.K28Q026.datum391.prime⟩
noncomputable def split : SplitData 327319 where
  t0 := Elkies28.K28Q026.datum391.translatedRoot
  t1 := Elkies28.K28Q026.datum392.translatedRoot
  t2 := Elkies28.K28Q026.datum393.translatedRoot
  exponent := Elkies28.K28Q026.datum391.exponent
  root0 := Elkies28.K28Q026.datum391.root
  root1 := Elkies28.K28Q026.datum392.root
  root2 := Elkies28.K28Q026.datum393.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138358)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28208, by decide⟩ ⟨28209, by decide⟩ ⟨28210, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138358) = [(28208, 2), (28209, 2), (28210, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum391 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum392 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum393 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q026.datum391 (mem141 Elkies28.K28Q026.datum391 hm0) ⟨28208, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum392 (mem141 Elkies28.K28Q026.datum392 hm1) ⟨28209, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum393 (mem141 Elkies28.K28Q026.datum393 hm2) ⟨28210, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138358

namespace Row138359
local instance : Fact (Nat.Prime 327421) := ⟨Elkies28.K28Q027.datum000.prime⟩
noncomputable def split : SplitData 327421 where
  t0 := Elkies28.K28Q027.datum000.translatedRoot
  t1 := Elkies28.K28Q027.datum001.translatedRoot
  t2 := Elkies28.K28Q027.datum002.translatedRoot
  exponent := Elkies28.K28Q027.datum000.exponent
  root0 := Elkies28.K28Q027.datum000.root
  root1 := Elkies28.K28Q027.datum001.root
  root2 := Elkies28.K28Q027.datum002.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138359)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28217, by decide⟩ ⟨28218, by decide⟩ ⟨28219, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138359) = [(28217, 2), (28218, 2), (28219, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum000 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum001 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum002 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q027.datum000 (mem141 Elkies28.K28Q027.datum000 hm0) ⟨28217, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum001 (mem141 Elkies28.K28Q027.datum001 hm1) ⟨28218, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum002 (mem141 Elkies28.K28Q027.datum002 hm2) ⟨28219, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138359

namespace Row138360
local instance : Fact (Nat.Prime 327473) := ⟨Elkies28.K28Q027.datum006.prime⟩
noncomputable def split : SplitData 327473 where
  t0 := Elkies28.K28Q027.datum006.translatedRoot
  t1 := Elkies28.K28Q027.datum007.translatedRoot
  t2 := Elkies28.K28Q027.datum008.translatedRoot
  exponent := Elkies28.K28Q027.datum006.exponent
  root0 := Elkies28.K28Q027.datum006.root
  root1 := Elkies28.K28Q027.datum007.root
  root2 := Elkies28.K28Q027.datum008.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138360)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28223, by decide⟩ ⟨28224, by decide⟩ ⟨28225, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138360) = [(28223, 2), (28224, 2), (28225, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum006 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum007 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum008 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q027.datum006 (mem141 Elkies28.K28Q027.datum006 hm0) ⟨28223, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum007 (mem141 Elkies28.K28Q027.datum007 hm1) ⟨28224, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum008 (mem141 Elkies28.K28Q027.datum008 hm2) ⟨28225, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138360

namespace Row138361
local instance : Fact (Nat.Prime 327581) := ⟨Elkies28.K28Q027.datum013.prime⟩
noncomputable def split : SplitData 327581 where
  t0 := Elkies28.K28Q027.datum013.translatedRoot
  t1 := Elkies28.K28Q027.datum014.translatedRoot
  t2 := Elkies28.K28Q027.datum015.translatedRoot
  exponent := Elkies28.K28Q027.datum013.exponent
  root0 := Elkies28.K28Q027.datum013.root
  root1 := Elkies28.K28Q027.datum014.root
  root2 := Elkies28.K28Q027.datum015.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138361)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28230, by decide⟩ ⟨28231, by decide⟩ ⟨28232, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138361) = [(28230, 2), (28231, 2), (28232, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum013 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum014 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum015 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q027.datum013 (mem141 Elkies28.K28Q027.datum013 hm0) ⟨28230, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum014 (mem141 Elkies28.K28Q027.datum014 hm1) ⟨28231, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum015 (mem141 Elkies28.K28Q027.datum015 hm2) ⟨28232, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138361

namespace Row138362
local instance : Fact (Nat.Prime 327599) := ⟨Elkies28.K28Q027.datum017.prime⟩
noncomputable def split : SplitData 327599 where
  t0 := Elkies28.K28Q027.datum017.translatedRoot
  t1 := Elkies28.K28Q027.datum018.translatedRoot
  t2 := Elkies28.K28Q027.datum019.translatedRoot
  exponent := Elkies28.K28Q027.datum017.exponent
  root0 := Elkies28.K28Q027.datum017.root
  root1 := Elkies28.K28Q027.datum018.root
  root2 := Elkies28.K28Q027.datum019.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138362)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28234, by decide⟩ ⟨28235, by decide⟩ ⟨28236, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138362) = [(28234, 2), (28235, 2), (28236, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum017 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum018 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum019 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q027.datum017 (mem141 Elkies28.K28Q027.datum017 hm0) ⟨28234, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum018 (mem141 Elkies28.K28Q027.datum018 hm1) ⟨28235, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum019 (mem141 Elkies28.K28Q027.datum019 hm2) ⟨28236, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138362

namespace Row138363
local instance : Fact (Nat.Prime 327689) := ⟨Elkies28.K28Q027.datum024.prime⟩
noncomputable def split : SplitData 327689 where
  t0 := Elkies28.K28Q027.datum024.translatedRoot
  t1 := Elkies28.K28Q027.datum025.translatedRoot
  t2 := Elkies28.K28Q027.datum026.translatedRoot
  exponent := Elkies28.K28Q027.datum024.exponent
  root0 := Elkies28.K28Q027.datum024.root
  root1 := Elkies28.K28Q027.datum025.root
  root2 := Elkies28.K28Q027.datum026.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138363)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28241, by decide⟩ ⟨28242, by decide⟩ ⟨28243, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138363) = [(28241, 2), (28242, 2), (28243, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum024 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum025 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum026 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q027.datum024 (mem141 Elkies28.K28Q027.datum024 hm0) ⟨28241, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum025 (mem141 Elkies28.K28Q027.datum025 hm1) ⟨28242, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum026 (mem141 Elkies28.K28Q027.datum026 hm2) ⟨28243, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138363

namespace Row138364
local instance : Fact (Nat.Prime 327839) := ⟨Elkies28.K28Q027.datum034.prime⟩
noncomputable def split : SplitData 327839 where
  t0 := Elkies28.K28Q027.datum034.translatedRoot
  t1 := Elkies28.K28Q027.datum035.translatedRoot
  t2 := Elkies28.K28Q027.datum036.translatedRoot
  exponent := Elkies28.K28Q027.datum034.exponent
  root0 := Elkies28.K28Q027.datum034.root
  root1 := Elkies28.K28Q027.datum035.root
  root2 := Elkies28.K28Q027.datum036.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138364)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28251, by decide⟩ ⟨28252, by decide⟩ ⟨28253, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138364) = [(28251, 2), (28252, 2), (28253, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum034 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum035 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum036 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q027.datum034 (mem141 Elkies28.K28Q027.datum034 hm0) ⟨28251, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum035 (mem141 Elkies28.K28Q027.datum035 hm1) ⟨28252, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum036 (mem141 Elkies28.K28Q027.datum036 hm2) ⟨28253, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138364

namespace Row138365
local instance : Fact (Nat.Prime 327923) := ⟨Elkies28.K28Q027.datum041.prime⟩
noncomputable def split : SplitData 327923 where
  t0 := Elkies28.K28Q027.datum041.translatedRoot
  t1 := Elkies28.K28Q027.datum042.translatedRoot
  t2 := Elkies28.K28Q027.datum043.translatedRoot
  exponent := Elkies28.K28Q027.datum041.exponent
  root0 := Elkies28.K28Q027.datum041.root
  root1 := Elkies28.K28Q027.datum042.root
  root2 := Elkies28.K28Q027.datum043.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138365)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28258, by decide⟩ ⟨28259, by decide⟩ ⟨28260, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138365) = [(28258, 2), (28259, 2), (28260, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum041 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum042 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum043 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q027.datum041 (mem141 Elkies28.K28Q027.datum041 hm0) ⟨28258, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum042 (mem141 Elkies28.K28Q027.datum042 hm1) ⟨28259, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum043 (mem141 Elkies28.K28Q027.datum043 hm2) ⟨28260, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138365

namespace Row138366
local instance : Fact (Nat.Prime 327967) := ⟨Elkies28.K28Q027.datum046.prime⟩
noncomputable def split : SplitData 327967 where
  t0 := Elkies28.K28Q027.datum046.translatedRoot
  t1 := Elkies28.K28Q027.datum047.translatedRoot
  t2 := Elkies28.K28Q027.datum048.translatedRoot
  exponent := Elkies28.K28Q027.datum046.exponent
  root0 := Elkies28.K28Q027.datum046.root
  root1 := Elkies28.K28Q027.datum047.root
  root2 := Elkies28.K28Q027.datum048.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138366)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28263, by decide⟩ ⟨28264, by decide⟩ ⟨28265, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138366) = [(28263, 2), (28264, 2), (28265, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum046 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum047 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum048 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q027.datum046 (mem141 Elkies28.K28Q027.datum046 hm0) ⟨28263, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum047 (mem141 Elkies28.K28Q027.datum047 hm1) ⟨28264, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum048 (mem141 Elkies28.K28Q027.datum048 hm2) ⟨28265, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138366

namespace Row138367
local instance : Fact (Nat.Prime 327983) := ⟨Elkies28.K28Q027.datum050.prime⟩
noncomputable def split : SplitData 327983 where
  t0 := Elkies28.K28Q027.datum050.translatedRoot
  t1 := Elkies28.K28Q027.datum051.translatedRoot
  t2 := Elkies28.K28Q027.datum052.translatedRoot
  exponent := Elkies28.K28Q027.datum050.exponent
  root0 := Elkies28.K28Q027.datum050.root
  root1 := Elkies28.K28Q027.datum051.root
  root2 := Elkies28.K28Q027.datum052.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138367)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28267, by decide⟩ ⟨28268, by decide⟩ ⟨28269, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138367) = [(28267, 2), (28268, 2), (28269, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum050 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum051 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum052 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q027.datum050 (mem141 Elkies28.K28Q027.datum050 hm0) ⟨28267, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum051 (mem141 Elkies28.K28Q027.datum051 hm1) ⟨28268, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum052 (mem141 Elkies28.K28Q027.datum052 hm2) ⟨28269, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138367

namespace Row138368
local instance : Fact (Nat.Prime 328067) := ⟨Elkies28.K28Q027.datum056.prime⟩
noncomputable def split : SplitData 328067 where
  t0 := Elkies28.K28Q027.datum056.translatedRoot
  t1 := Elkies28.K28Q027.datum057.translatedRoot
  t2 := Elkies28.K28Q027.datum058.translatedRoot
  exponent := Elkies28.K28Q027.datum056.exponent
  root0 := Elkies28.K28Q027.datum056.root
  root1 := Elkies28.K28Q027.datum057.root
  root2 := Elkies28.K28Q027.datum058.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138368)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28273, by decide⟩ ⟨28274, by decide⟩ ⟨28275, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138368) = [(28273, 2), (28274, 2), (28275, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum056 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum057 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum058 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q027.datum056 (mem141 Elkies28.K28Q027.datum056 hm0) ⟨28273, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum057 (mem141 Elkies28.K28Q027.datum057 hm1) ⟨28274, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum058 (mem141 Elkies28.K28Q027.datum058 hm2) ⟨28275, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138368

namespace Row138369
local instance : Fact (Nat.Prime 328093) := ⟨Elkies28.K28Q027.datum059.prime⟩
noncomputable def split : SplitData 328093 where
  t0 := Elkies28.K28Q027.datum059.translatedRoot
  t1 := Elkies28.K28Q027.datum060.translatedRoot
  t2 := Elkies28.K28Q027.datum061.translatedRoot
  exponent := Elkies28.K28Q027.datum059.exponent
  root0 := Elkies28.K28Q027.datum059.root
  root1 := Elkies28.K28Q027.datum060.root
  root2 := Elkies28.K28Q027.datum061.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138369)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28276, by decide⟩ ⟨28277, by decide⟩ ⟨28278, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138369) = [(28276, 2), (28277, 2), (28278, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum059 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum060 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum061 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q027.datum059 (mem141 Elkies28.K28Q027.datum059 hm0) ⟨28276, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum060 (mem141 Elkies28.K28Q027.datum060 hm1) ⟨28277, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum061 (mem141 Elkies28.K28Q027.datum061 hm2) ⟨28278, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138369

namespace Row138370
local instance : Fact (Nat.Prime 328109) := ⟨Elkies28.K28Q027.datum063.prime⟩
noncomputable def split : SplitData 328109 where
  t0 := Elkies28.K28Q027.datum063.translatedRoot
  t1 := Elkies28.K28Q027.datum064.translatedRoot
  t2 := Elkies28.K28Q027.datum065.translatedRoot
  exponent := Elkies28.K28Q027.datum063.exponent
  root0 := Elkies28.K28Q027.datum063.root
  root1 := Elkies28.K28Q027.datum064.root
  root2 := Elkies28.K28Q027.datum065.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138370)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28280, by decide⟩ ⟨28281, by decide⟩ ⟨28282, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138370) = [(28280, 2), (28281, 2), (28282, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum063 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum064 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum065 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q027.datum063 (mem141 Elkies28.K28Q027.datum063 hm0) ⟨28280, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum064 (mem141 Elkies28.K28Q027.datum064 hm1) ⟨28281, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum065 (mem141 Elkies28.K28Q027.datum065 hm2) ⟨28282, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138370

namespace Row138371
local instance : Fact (Nat.Prime 328291) := ⟨Elkies28.K28Q027.datum073.prime⟩
noncomputable def split : SplitData 328291 where
  t0 := Elkies28.K28Q027.datum073.translatedRoot
  t1 := Elkies28.K28Q027.datum074.translatedRoot
  t2 := Elkies28.K28Q027.datum075.translatedRoot
  exponent := Elkies28.K28Q027.datum073.exponent
  root0 := Elkies28.K28Q027.datum073.root
  root1 := Elkies28.K28Q027.datum074.root
  root2 := Elkies28.K28Q027.datum075.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138371)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28290, by decide⟩ ⟨28291, by decide⟩ ⟨28292, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138371) = [(28290, 2), (28291, 2), (28292, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum073 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum074 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum075 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q027.datum073 (mem141 Elkies28.K28Q027.datum073 hm0) ⟨28290, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum074 (mem141 Elkies28.K28Q027.datum074 hm1) ⟨28291, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum075 (mem141 Elkies28.K28Q027.datum075 hm2) ⟨28292, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138371

namespace Row138372
local instance : Fact (Nat.Prime 328303) := ⟨Elkies28.K28Q027.datum076.prime⟩
noncomputable def split : SplitData 328303 where
  t0 := Elkies28.K28Q027.datum076.translatedRoot
  t1 := Elkies28.K28Q027.datum077.translatedRoot
  t2 := Elkies28.K28Q027.datum078.translatedRoot
  exponent := Elkies28.K28Q027.datum076.exponent
  root0 := Elkies28.K28Q027.datum076.root
  root1 := Elkies28.K28Q027.datum077.root
  root2 := Elkies28.K28Q027.datum078.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138372)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28293, by decide⟩ ⟨28294, by decide⟩ ⟨28295, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138372) = [(28293, 2), (28294, 2), (28295, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum076 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum077 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum078 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q027.datum076 (mem141 Elkies28.K28Q027.datum076 hm0) ⟨28293, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum077 (mem141 Elkies28.K28Q027.datum077 hm1) ⟨28294, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum078 (mem141 Elkies28.K28Q027.datum078 hm2) ⟨28295, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138372

namespace Row138373
local instance : Fact (Nat.Prime 328333) := ⟨Elkies28.K28Q027.datum080.prime⟩
noncomputable def split : SplitData 328333 where
  t0 := Elkies28.K28Q027.datum080.translatedRoot
  t1 := Elkies28.K28Q027.datum081.translatedRoot
  t2 := Elkies28.K28Q027.datum082.translatedRoot
  exponent := Elkies28.K28Q027.datum080.exponent
  root0 := Elkies28.K28Q027.datum080.root
  root1 := Elkies28.K28Q027.datum081.root
  root2 := Elkies28.K28Q027.datum082.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138373)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28297, by decide⟩ ⟨28298, by decide⟩ ⟨28299, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138373) = [(28297, 2), (28298, 2), (28299, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum080 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum081 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum082 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q027.datum080 (mem141 Elkies28.K28Q027.datum080 hm0) ⟨28297, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum081 (mem141 Elkies28.K28Q027.datum081 hm1) ⟨28298, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum082 (mem141 Elkies28.K28Q027.datum082 hm2) ⟨28299, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138373

namespace Row138374
local instance : Fact (Nat.Prime 328439) := ⟨Elkies28.K28Q027.datum089.prime⟩
noncomputable def split : SplitData 328439 where
  t0 := Elkies28.K28Q027.datum089.translatedRoot
  t1 := Elkies28.K28Q027.datum090.translatedRoot
  t2 := Elkies28.K28Q027.datum091.translatedRoot
  exponent := Elkies28.K28Q027.datum089.exponent
  root0 := Elkies28.K28Q027.datum089.root
  root1 := Elkies28.K28Q027.datum090.root
  root2 := Elkies28.K28Q027.datum091.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138374)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28306, by decide⟩ ⟨28307, by decide⟩ ⟨28308, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138374) = [(28306, 2), (28307, 2), (28308, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum089 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum090 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum091 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q027.datum089 (mem141 Elkies28.K28Q027.datum089 hm0) ⟨28306, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum090 (mem141 Elkies28.K28Q027.datum090 hm1) ⟨28307, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum091 (mem141 Elkies28.K28Q027.datum091 hm2) ⟨28308, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138374

namespace Row138375
local instance : Fact (Nat.Prime 328579) := ⟨Elkies28.K28Q027.datum095.prime⟩
noncomputable def split : SplitData 328579 where
  t0 := Elkies28.K28Q027.datum095.translatedRoot
  t1 := Elkies28.K28Q027.datum096.translatedRoot
  t2 := Elkies28.K28Q027.datum097.translatedRoot
  exponent := Elkies28.K28Q027.datum095.exponent
  root0 := Elkies28.K28Q027.datum095.root
  root1 := Elkies28.K28Q027.datum096.root
  root2 := Elkies28.K28Q027.datum097.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138375)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28312, by decide⟩ ⟨28313, by decide⟩ ⟨28314, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138375) = [(28312, 2), (28313, 2), (28314, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum095 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum096 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum097 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q027.datum095 (mem141 Elkies28.K28Q027.datum095 hm0) ⟨28312, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum096 (mem141 Elkies28.K28Q027.datum096 hm1) ⟨28313, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum097 (mem141 Elkies28.K28Q027.datum097 hm2) ⟨28314, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138375

namespace Row138376
local instance : Fact (Nat.Prime 328829) := ⟨Elkies28.K28Q027.datum109.prime⟩
noncomputable def split : SplitData 328829 where
  t0 := Elkies28.K28Q027.datum109.translatedRoot
  t1 := Elkies28.K28Q027.datum110.translatedRoot
  t2 := Elkies28.K28Q027.datum111.translatedRoot
  exponent := Elkies28.K28Q027.datum109.exponent
  root0 := Elkies28.K28Q027.datum109.root
  root1 := Elkies28.K28Q027.datum110.root
  root2 := Elkies28.K28Q027.datum111.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138376)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28326, by decide⟩ ⟨28327, by decide⟩ ⟨28328, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138376) = [(28326, 2), (28327, 2), (28328, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum109 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum110 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum111 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q027.datum109 (mem141 Elkies28.K28Q027.datum109 hm0) ⟨28326, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum110 (mem141 Elkies28.K28Q027.datum110 hm1) ⟨28327, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum111 (mem141 Elkies28.K28Q027.datum111 hm2) ⟨28328, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138376

namespace Row138377
local instance : Fact (Nat.Prime 328847) := ⟨Elkies28.K28Q027.datum113.prime⟩
noncomputable def split : SplitData 328847 where
  t0 := Elkies28.K28Q027.datum113.translatedRoot
  t1 := Elkies28.K28Q027.datum114.translatedRoot
  t2 := Elkies28.K28Q027.datum115.translatedRoot
  exponent := Elkies28.K28Q027.datum113.exponent
  root0 := Elkies28.K28Q027.datum113.root
  root1 := Elkies28.K28Q027.datum114.root
  root2 := Elkies28.K28Q027.datum115.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138377)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28330, by decide⟩ ⟨28331, by decide⟩ ⟨28332, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138377) = [(28330, 2), (28331, 2), (28332, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum113 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum114 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum115 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q027.datum113 (mem141 Elkies28.K28Q027.datum113 hm0) ⟨28330, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum114 (mem141 Elkies28.K28Q027.datum114 hm1) ⟨28331, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum115 (mem141 Elkies28.K28Q027.datum115 hm2) ⟨28332, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138377

namespace Row138378
local instance : Fact (Nat.Prime 329053) := ⟨Elkies28.K28Q027.datum123.prime⟩
noncomputable def split : SplitData 329053 where
  t0 := Elkies28.K28Q027.datum123.translatedRoot
  t1 := Elkies28.K28Q027.datum124.translatedRoot
  t2 := Elkies28.K28Q027.datum125.translatedRoot
  exponent := Elkies28.K28Q027.datum123.exponent
  root0 := Elkies28.K28Q027.datum123.root
  root1 := Elkies28.K28Q027.datum124.root
  root2 := Elkies28.K28Q027.datum125.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138378)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28340, by decide⟩ ⟨28341, by decide⟩ ⟨28342, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138378) = [(28340, 2), (28341, 2), (28342, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum123 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum124 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum125 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q027.datum123 (mem141 Elkies28.K28Q027.datum123 hm0) ⟨28340, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum124 (mem141 Elkies28.K28Q027.datum124 hm1) ⟨28341, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum125 (mem141 Elkies28.K28Q027.datum125 hm2) ⟨28342, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138378

namespace Row138379
local instance : Fact (Nat.Prime 329083) := ⟨Elkies28.K28Q027.datum126.prime⟩
noncomputable def split : SplitData 329083 where
  t0 := Elkies28.K28Q027.datum126.translatedRoot
  t1 := Elkies28.K28Q027.datum127.translatedRoot
  t2 := Elkies28.K28Q027.datum128.translatedRoot
  exponent := Elkies28.K28Q027.datum126.exponent
  root0 := Elkies28.K28Q027.datum126.root
  root1 := Elkies28.K28Q027.datum127.root
  root2 := Elkies28.K28Q027.datum128.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138379)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28343, by decide⟩ ⟨28344, by decide⟩ ⟨28345, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138379) = [(28343, 2), (28344, 2), (28345, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum126 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum127 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum128 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q027.datum126 (mem141 Elkies28.K28Q027.datum126 hm0) ⟨28343, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum127 (mem141 Elkies28.K28Q027.datum127 hm1) ⟨28344, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum128 (mem141 Elkies28.K28Q027.datum128 hm2) ⟨28345, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138379

namespace Row138380
local instance : Fact (Nat.Prime 329123) := ⟨Elkies28.K28Q027.datum130.prime⟩
noncomputable def split : SplitData 329123 where
  t0 := Elkies28.K28Q027.datum130.translatedRoot
  t1 := Elkies28.K28Q027.datum131.translatedRoot
  t2 := Elkies28.K28Q027.datum132.translatedRoot
  exponent := Elkies28.K28Q027.datum130.exponent
  root0 := Elkies28.K28Q027.datum130.root
  root1 := Elkies28.K28Q027.datum131.root
  root2 := Elkies28.K28Q027.datum132.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138380)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28347, by decide⟩ ⟨28348, by decide⟩ ⟨28349, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138380) = [(28347, 2), (28348, 2), (28349, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum130 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum131 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum132 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q027.datum130 (mem141 Elkies28.K28Q027.datum130 hm0) ⟨28347, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum131 (mem141 Elkies28.K28Q027.datum131 hm1) ⟨28348, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum132 (mem141 Elkies28.K28Q027.datum132 hm2) ⟨28349, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138380

namespace Row138381
local instance : Fact (Nat.Prime 329209) := ⟨Elkies28.K28Q027.datum135.prime⟩
noncomputable def split : SplitData 329209 where
  t0 := Elkies28.K28Q027.datum135.translatedRoot
  t1 := Elkies28.K28Q027.datum136.translatedRoot
  t2 := Elkies28.K28Q027.datum137.translatedRoot
  exponent := Elkies28.K28Q027.datum135.exponent
  root0 := Elkies28.K28Q027.datum135.root
  root1 := Elkies28.K28Q027.datum136.root
  root2 := Elkies28.K28Q027.datum137.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138381)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28352, by decide⟩ ⟨28353, by decide⟩ ⟨28354, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138381) = [(28352, 2), (28353, 2), (28354, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum135 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum136 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum137 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q027.datum135 (mem141 Elkies28.K28Q027.datum135 hm0) ⟨28352, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum136 (mem141 Elkies28.K28Q027.datum136 hm1) ⟨28353, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum137 (mem141 Elkies28.K28Q027.datum137 hm2) ⟨28354, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138381

namespace Row138382
local instance : Fact (Nat.Prime 329233) := ⟨Elkies28.K28Q027.datum138.prime⟩
noncomputable def split : SplitData 329233 where
  t0 := Elkies28.K28Q027.datum138.translatedRoot
  t1 := Elkies28.K28Q027.datum139.translatedRoot
  t2 := Elkies28.K28Q027.datum140.translatedRoot
  exponent := Elkies28.K28Q027.datum138.exponent
  root0 := Elkies28.K28Q027.datum138.root
  root1 := Elkies28.K28Q027.datum139.root
  root2 := Elkies28.K28Q027.datum140.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138382)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28355, by decide⟩ ⟨28356, by decide⟩ ⟨28357, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138382) = [(28355, 2), (28356, 2), (28357, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum138 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum139 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum140 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q027.datum138 (mem141 Elkies28.K28Q027.datum138 hm0) ⟨28355, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum139 (mem141 Elkies28.K28Q027.datum139 hm1) ⟨28356, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum140 (mem141 Elkies28.K28Q027.datum140 hm2) ⟨28357, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138382

namespace Row138383
local instance : Fact (Nat.Prime 329267) := ⟨Elkies28.K28Q027.datum142.prime⟩
noncomputable def split : SplitData 329267 where
  t0 := Elkies28.K28Q027.datum142.translatedRoot
  t1 := Elkies28.K28Q027.datum143.translatedRoot
  t2 := Elkies28.K28Q027.datum144.translatedRoot
  exponent := Elkies28.K28Q027.datum142.exponent
  root0 := Elkies28.K28Q027.datum142.root
  root1 := Elkies28.K28Q027.datum143.root
  root2 := Elkies28.K28Q027.datum144.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138383)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28359, by decide⟩ ⟨28360, by decide⟩ ⟨28361, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138383) = [(28359, 2), (28360, 2), (28361, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum142 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum143 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum144 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q027.datum142 (mem141 Elkies28.K28Q027.datum142 hm0) ⟨28359, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum143 (mem141 Elkies28.K28Q027.datum143 hm1) ⟨28360, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum144 (mem141 Elkies28.K28Q027.datum144 hm2) ⟨28361, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138383

namespace Row138384
local instance : Fact (Nat.Prime 329269) := ⟨Elkies28.K28Q027.datum145.prime⟩
noncomputable def split : SplitData 329269 where
  t0 := Elkies28.K28Q027.datum145.translatedRoot
  t1 := Elkies28.K28Q027.datum146.translatedRoot
  t2 := Elkies28.K28Q027.datum147.translatedRoot
  exponent := Elkies28.K28Q027.datum145.exponent
  root0 := Elkies28.K28Q027.datum145.root
  root1 := Elkies28.K28Q027.datum146.root
  root2 := Elkies28.K28Q027.datum147.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138384)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28362, by decide⟩ ⟨28363, by decide⟩ ⟨28364, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138384) = [(28362, 2), (28363, 2), (28364, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum145 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum146 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum147 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q027.datum145 (mem141 Elkies28.K28Q027.datum145 hm0) ⟨28362, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum146 (mem141 Elkies28.K28Q027.datum146 hm1) ⟨28363, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum147 (mem141 Elkies28.K28Q027.datum147 hm2) ⟨28364, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138384

namespace Row138385
local instance : Fact (Nat.Prime 329281) := ⟨Elkies28.K28Q027.datum148.prime⟩
noncomputable def split : SplitData 329281 where
  t0 := Elkies28.K28Q027.datum148.translatedRoot
  t1 := Elkies28.K28Q027.datum149.translatedRoot
  t2 := Elkies28.K28Q027.datum150.translatedRoot
  exponent := Elkies28.K28Q027.datum148.exponent
  root0 := Elkies28.K28Q027.datum148.root
  root1 := Elkies28.K28Q027.datum149.root
  root2 := Elkies28.K28Q027.datum150.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138385)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28365, by decide⟩ ⟨28366, by decide⟩ ⟨28367, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138385) = [(28365, 2), (28366, 2), (28367, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum148 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum149 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum150 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q027.datum148 (mem141 Elkies28.K28Q027.datum148 hm0) ⟨28365, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum149 (mem141 Elkies28.K28Q027.datum149 hm1) ⟨28366, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum150 (mem141 Elkies28.K28Q027.datum150 hm2) ⟨28367, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138385

namespace Row138386
local instance : Fact (Nat.Prime 329333) := ⟨Elkies28.K28Q027.datum153.prime⟩
noncomputable def split : SplitData 329333 where
  t0 := Elkies28.K28Q027.datum153.translatedRoot
  t1 := Elkies28.K28Q027.datum154.translatedRoot
  t2 := Elkies28.K28Q027.datum155.translatedRoot
  exponent := Elkies28.K28Q027.datum153.exponent
  root0 := Elkies28.K28Q027.datum153.root
  root1 := Elkies28.K28Q027.datum154.root
  root2 := Elkies28.K28Q027.datum155.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138386)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28370, by decide⟩ ⟨28371, by decide⟩ ⟨28372, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138386) = [(28370, 2), (28371, 2), (28372, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum153 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum154 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum155 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q027.datum153 (mem141 Elkies28.K28Q027.datum153 hm0) ⟨28370, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum154 (mem141 Elkies28.K28Q027.datum154 hm1) ⟨28371, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum155 (mem141 Elkies28.K28Q027.datum155 hm2) ⟨28372, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138386

namespace Row138387
local instance : Fact (Nat.Prime 329431) := ⟨Elkies28.K28Q027.datum160.prime⟩
noncomputable def split : SplitData 329431 where
  t0 := Elkies28.K28Q027.datum160.translatedRoot
  t1 := Elkies28.K28Q027.datum161.translatedRoot
  t2 := Elkies28.K28Q027.datum162.translatedRoot
  exponent := Elkies28.K28Q027.datum160.exponent
  root0 := Elkies28.K28Q027.datum160.root
  root1 := Elkies28.K28Q027.datum161.root
  root2 := Elkies28.K28Q027.datum162.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138387)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28377, by decide⟩ ⟨28378, by decide⟩ ⟨28379, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138387) = [(28377, 2), (28378, 2), (28379, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum160 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum161 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum162 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q027.datum160 (mem141 Elkies28.K28Q027.datum160 hm0) ⟨28377, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum161 (mem141 Elkies28.K28Q027.datum161 hm1) ⟨28378, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum162 (mem141 Elkies28.K28Q027.datum162 hm2) ⟨28379, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138387

namespace Row138388
local instance : Fact (Nat.Prime 329503) := ⟨Elkies28.K28Q027.datum165.prime⟩
noncomputable def split : SplitData 329503 where
  t0 := Elkies28.K28Q027.datum165.translatedRoot
  t1 := Elkies28.K28Q027.datum166.translatedRoot
  t2 := Elkies28.K28Q027.datum167.translatedRoot
  exponent := Elkies28.K28Q027.datum165.exponent
  root0 := Elkies28.K28Q027.datum165.root
  root1 := Elkies28.K28Q027.datum166.root
  root2 := Elkies28.K28Q027.datum167.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138388)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28382, by decide⟩ ⟨28383, by decide⟩ ⟨28384, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138388) = [(28382, 2), (28383, 2), (28384, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum165 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum166 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum167 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q027.datum165 (mem141 Elkies28.K28Q027.datum165 hm0) ⟨28382, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum166 (mem141 Elkies28.K28Q027.datum166 hm1) ⟨28383, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum167 (mem141 Elkies28.K28Q027.datum167 hm2) ⟨28384, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138388

namespace Row138389
local instance : Fact (Nat.Prime 329551) := ⟨Elkies28.K28Q027.datum169.prime⟩
noncomputable def split : SplitData 329551 where
  t0 := Elkies28.K28Q027.datum169.translatedRoot
  t1 := Elkies28.K28Q027.datum170.translatedRoot
  t2 := Elkies28.K28Q027.datum171.translatedRoot
  exponent := Elkies28.K28Q027.datum169.exponent
  root0 := Elkies28.K28Q027.datum169.root
  root1 := Elkies28.K28Q027.datum170.root
  root2 := Elkies28.K28Q027.datum171.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138389)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28386, by decide⟩ ⟨28387, by decide⟩ ⟨28388, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138389) = [(28386, 2), (28387, 2), (28388, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum169 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum170 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum171 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q027.datum169 (mem141 Elkies28.K28Q027.datum169 hm0) ⟨28386, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum170 (mem141 Elkies28.K28Q027.datum170 hm1) ⟨28387, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum171 (mem141 Elkies28.K28Q027.datum171 hm2) ⟨28388, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138389

namespace Row138390
local instance : Fact (Nat.Prime 329591) := ⟨Elkies28.K28Q027.datum172.prime⟩
noncomputable def split : SplitData 329591 where
  t0 := Elkies28.K28Q027.datum172.translatedRoot
  t1 := Elkies28.K28Q027.datum173.translatedRoot
  t2 := Elkies28.K28Q027.datum174.translatedRoot
  exponent := Elkies28.K28Q027.datum172.exponent
  root0 := Elkies28.K28Q027.datum172.root
  root1 := Elkies28.K28Q027.datum173.root
  root2 := Elkies28.K28Q027.datum174.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138390)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28389, by decide⟩ ⟨28390, by decide⟩ ⟨28391, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138390) = [(28389, 2), (28390, 2), (28391, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum172 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum173 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum174 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q027.datum172 (mem141 Elkies28.K28Q027.datum172 hm0) ⟨28389, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum173 (mem141 Elkies28.K28Q027.datum173 hm1) ⟨28390, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum174 (mem141 Elkies28.K28Q027.datum174 hm2) ⟨28391, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138390

namespace Row138391
local instance : Fact (Nat.Prime 329597) := ⟨Elkies28.K28Q027.datum175.prime⟩
noncomputable def split : SplitData 329597 where
  t0 := Elkies28.K28Q027.datum175.translatedRoot
  t1 := Elkies28.K28Q027.datum176.translatedRoot
  t2 := Elkies28.K28Q027.datum177.translatedRoot
  exponent := Elkies28.K28Q027.datum175.exponent
  root0 := Elkies28.K28Q027.datum175.root
  root1 := Elkies28.K28Q027.datum176.root
  root2 := Elkies28.K28Q027.datum177.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138391)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28392, by decide⟩ ⟨28393, by decide⟩ ⟨28394, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138391) = [(28392, 2), (28393, 2), (28394, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum175 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum176 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum177 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q027.datum175 (mem141 Elkies28.K28Q027.datum175 hm0) ⟨28392, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum176 (mem141 Elkies28.K28Q027.datum176 hm1) ⟨28393, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum177 (mem141 Elkies28.K28Q027.datum177 hm2) ⟨28394, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138391

namespace Row138392
local instance : Fact (Nat.Prime 329629) := ⟨Elkies28.K28Q027.datum180.prime⟩
noncomputable def split : SplitData 329629 where
  t0 := Elkies28.K28Q027.datum180.translatedRoot
  t1 := Elkies28.K28Q027.datum181.translatedRoot
  t2 := Elkies28.K28Q027.datum182.translatedRoot
  exponent := Elkies28.K28Q027.datum180.exponent
  root0 := Elkies28.K28Q027.datum180.root
  root1 := Elkies28.K28Q027.datum181.root
  root2 := Elkies28.K28Q027.datum182.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138392)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28397, by decide⟩ ⟨28398, by decide⟩ ⟨28399, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138392) = [(28397, 2), (28398, 2), (28399, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum180 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum181 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum182 ∈ Elkies28.K28C141.rawData := by simp [Elkies28.K28C141.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q027.datum180 (mem141 Elkies28.K28Q027.datum180 hm0) ⟨28397, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum181 (mem141 Elkies28.K28Q027.datum181 hm1) ⟨28398, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum182 (mem141 Elkies28.K28Q027.datum182 hm2) ⟨28399, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138392

namespace Row138393
local instance : Fact (Nat.Prime 329773) := ⟨Elkies28.K28Q027.datum191.prime⟩
noncomputable def split : SplitData 329773 where
  t0 := Elkies28.K28Q027.datum191.translatedRoot
  t1 := Elkies28.K28Q027.datum192.translatedRoot
  t2 := Elkies28.K28Q027.datum193.translatedRoot
  exponent := Elkies28.K28Q027.datum191.exponent
  root0 := Elkies28.K28Q027.datum191.root
  root1 := Elkies28.K28Q027.datum192.root
  root2 := Elkies28.K28Q027.datum193.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138393)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28408, by decide⟩ ⟨28409, by decide⟩ ⟨28410, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138393) = [(28408, 2), (28409, 2), (28410, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum191 ∈ Elkies28.K28C142.rawData := by simp [Elkies28.K28C142.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum192 ∈ Elkies28.K28C142.rawData := by simp [Elkies28.K28C142.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum193 ∈ Elkies28.K28C142.rawData := by simp [Elkies28.K28C142.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q027.datum191 (mem142 Elkies28.K28Q027.datum191 hm0) ⟨28408, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum192 (mem142 Elkies28.K28Q027.datum192 hm1) ⟨28409, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum193 (mem142 Elkies28.K28Q027.datum193 hm2) ⟨28410, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138393

namespace Row138394
local instance : Fact (Nat.Prime 329789) := ⟨Elkies28.K28Q027.datum194.prime⟩
noncomputable def split : SplitData 329789 where
  t0 := Elkies28.K28Q027.datum194.translatedRoot
  t1 := Elkies28.K28Q027.datum195.translatedRoot
  t2 := Elkies28.K28Q027.datum196.translatedRoot
  exponent := Elkies28.K28Q027.datum194.exponent
  root0 := Elkies28.K28Q027.datum194.root
  root1 := Elkies28.K28Q027.datum195.root
  root2 := Elkies28.K28Q027.datum196.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138394)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28411, by decide⟩ ⟨28412, by decide⟩ ⟨28413, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138394) = [(28411, 2), (28412, 2), (28413, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum194 ∈ Elkies28.K28C142.rawData := by simp [Elkies28.K28C142.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum195 ∈ Elkies28.K28C142.rawData := by simp [Elkies28.K28C142.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum196 ∈ Elkies28.K28C142.rawData := by simp [Elkies28.K28C142.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q027.datum194 (mem142 Elkies28.K28Q027.datum194 hm0) ⟨28411, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum195 (mem142 Elkies28.K28Q027.datum195 hm1) ⟨28412, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum196 (mem142 Elkies28.K28Q027.datum196 hm2) ⟨28413, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138394

namespace Row138395
local instance : Fact (Nat.Prime 329873) := ⟨Elkies28.K28Q027.datum200.prime⟩
noncomputable def split : SplitData 329873 where
  t0 := Elkies28.K28Q027.datum200.translatedRoot
  t1 := Elkies28.K28Q027.datum201.translatedRoot
  t2 := Elkies28.K28Q027.datum202.translatedRoot
  exponent := Elkies28.K28Q027.datum200.exponent
  root0 := Elkies28.K28Q027.datum200.root
  root1 := Elkies28.K28Q027.datum201.root
  root2 := Elkies28.K28Q027.datum202.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138395)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28417, by decide⟩ ⟨28418, by decide⟩ ⟨28419, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138395) = [(28417, 2), (28418, 2), (28419, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum200 ∈ Elkies28.K28C142.rawData := by simp [Elkies28.K28C142.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum201 ∈ Elkies28.K28C142.rawData := by simp [Elkies28.K28C142.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum202 ∈ Elkies28.K28C142.rawData := by simp [Elkies28.K28C142.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q027.datum200 (mem142 Elkies28.K28Q027.datum200 hm0) ⟨28417, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum201 (mem142 Elkies28.K28Q027.datum201 hm1) ⟨28418, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum202 (mem142 Elkies28.K28Q027.datum202 hm2) ⟨28419, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138395

namespace Row138396
local instance : Fact (Nat.Prime 329969) := ⟨Elkies28.K28Q027.datum207.prime⟩
noncomputable def split : SplitData 329969 where
  t0 := Elkies28.K28Q027.datum207.translatedRoot
  t1 := Elkies28.K28Q027.datum208.translatedRoot
  t2 := Elkies28.K28Q027.datum209.translatedRoot
  exponent := Elkies28.K28Q027.datum207.exponent
  root0 := Elkies28.K28Q027.datum207.root
  root1 := Elkies28.K28Q027.datum208.root
  root2 := Elkies28.K28Q027.datum209.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138396)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28424, by decide⟩ ⟨28425, by decide⟩ ⟨28426, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138396) = [(28424, 2), (28425, 2), (28426, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum207 ∈ Elkies28.K28C142.rawData := by simp [Elkies28.K28C142.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum208 ∈ Elkies28.K28C142.rawData := by simp [Elkies28.K28C142.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum209 ∈ Elkies28.K28C142.rawData := by simp [Elkies28.K28C142.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q027.datum207 (mem142 Elkies28.K28Q027.datum207 hm0) ⟨28424, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum208 (mem142 Elkies28.K28Q027.datum208 hm1) ⟨28425, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum209 (mem142 Elkies28.K28Q027.datum209 hm2) ⟨28426, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138396

namespace Row138397
local instance : Fact (Nat.Prime 330017) := ⟨Elkies28.K28Q027.datum212.prime⟩
noncomputable def split : SplitData 330017 where
  t0 := Elkies28.K28Q027.datum212.translatedRoot
  t1 := Elkies28.K28Q027.datum213.translatedRoot
  t2 := Elkies28.K28Q027.datum214.translatedRoot
  exponent := Elkies28.K28Q027.datum212.exponent
  root0 := Elkies28.K28Q027.datum212.root
  root1 := Elkies28.K28Q027.datum213.root
  root2 := Elkies28.K28Q027.datum214.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138397)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28429, by decide⟩ ⟨28430, by decide⟩ ⟨28431, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138397) = [(28429, 2), (28430, 2), (28431, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum212 ∈ Elkies28.K28C142.rawData := by simp [Elkies28.K28C142.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum213 ∈ Elkies28.K28C142.rawData := by simp [Elkies28.K28C142.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum214 ∈ Elkies28.K28C142.rawData := by simp [Elkies28.K28C142.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q027.datum212 (mem142 Elkies28.K28Q027.datum212 hm0) ⟨28429, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum213 (mem142 Elkies28.K28Q027.datum213 hm1) ⟨28430, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum214 (mem142 Elkies28.K28Q027.datum214 hm2) ⟨28431, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138397

namespace Row138398
local instance : Fact (Nat.Prime 330167) := ⟨Elkies28.K28Q027.datum223.prime⟩
noncomputable def split : SplitData 330167 where
  t0 := Elkies28.K28Q027.datum223.translatedRoot
  t1 := Elkies28.K28Q027.datum224.translatedRoot
  t2 := Elkies28.K28Q027.datum225.translatedRoot
  exponent := Elkies28.K28Q027.datum223.exponent
  root0 := Elkies28.K28Q027.datum223.root
  root1 := Elkies28.K28Q027.datum224.root
  root2 := Elkies28.K28Q027.datum225.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138398)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28440, by decide⟩ ⟨28441, by decide⟩ ⟨28442, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138398) = [(28440, 2), (28441, 2), (28442, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum223 ∈ Elkies28.K28C142.rawData := by simp [Elkies28.K28C142.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum224 ∈ Elkies28.K28C142.rawData := by simp [Elkies28.K28C142.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum225 ∈ Elkies28.K28C142.rawData := by simp [Elkies28.K28C142.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q027.datum223 (mem142 Elkies28.K28Q027.datum223 hm0) ⟨28440, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum224 (mem142 Elkies28.K28Q027.datum224 hm1) ⟨28441, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum225 (mem142 Elkies28.K28Q027.datum225 hm2) ⟨28442, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138398

namespace Row138399
local instance : Fact (Nat.Prime 330203) := ⟨Elkies28.K28Q027.datum227.prime⟩
noncomputable def split : SplitData 330203 where
  t0 := Elkies28.K28Q027.datum227.translatedRoot
  t1 := Elkies28.K28Q027.datum228.translatedRoot
  t2 := Elkies28.K28Q027.datum229.translatedRoot
  exponent := Elkies28.K28Q027.datum227.exponent
  root0 := Elkies28.K28Q027.datum227.root
  root1 := Elkies28.K28Q027.datum228.root
  root2 := Elkies28.K28Q027.datum229.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138399)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28444, by decide⟩ ⟨28445, by decide⟩ ⟨28446, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138399) = [(28444, 2), (28445, 2), (28446, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum227 ∈ Elkies28.K28C142.rawData := by simp [Elkies28.K28C142.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum228 ∈ Elkies28.K28C142.rawData := by simp [Elkies28.K28C142.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum229 ∈ Elkies28.K28C142.rawData := by simp [Elkies28.K28C142.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q027.datum227 (mem142 Elkies28.K28Q027.datum227 hm0) ⟨28444, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum228 (mem142 Elkies28.K28Q027.datum228 hm1) ⟨28445, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum229 (mem142 Elkies28.K28Q027.datum229 hm2) ⟨28446, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138399

namespace Row138400
local instance : Fact (Nat.Prime 330233) := ⟨Elkies28.K28Q027.datum232.prime⟩
noncomputable def split : SplitData 330233 where
  t0 := Elkies28.K28Q027.datum232.translatedRoot
  t1 := Elkies28.K28Q027.datum233.translatedRoot
  t2 := Elkies28.K28Q027.datum234.translatedRoot
  exponent := Elkies28.K28Q027.datum232.exponent
  root0 := Elkies28.K28Q027.datum232.root
  root1 := Elkies28.K28Q027.datum233.root
  root2 := Elkies28.K28Q027.datum234.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138400)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28449, by decide⟩ ⟨28450, by decide⟩ ⟨28451, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138400) = [(28449, 2), (28450, 2), (28451, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum232 ∈ Elkies28.K28C142.rawData := by simp [Elkies28.K28C142.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum233 ∈ Elkies28.K28C142.rawData := by simp [Elkies28.K28C142.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum234 ∈ Elkies28.K28C142.rawData := by simp [Elkies28.K28C142.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q027.datum232 (mem142 Elkies28.K28Q027.datum232 hm0) ⟨28449, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum233 (mem142 Elkies28.K28Q027.datum233 hm1) ⟨28450, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum234 (mem142 Elkies28.K28Q027.datum234 hm2) ⟨28451, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138400

namespace Row138401
local instance : Fact (Nat.Prime 330427) := ⟨Elkies28.K28Q027.datum245.prime⟩
noncomputable def split : SplitData 330427 where
  t0 := Elkies28.K28Q027.datum245.translatedRoot
  t1 := Elkies28.K28Q027.datum246.translatedRoot
  t2 := Elkies28.K28Q027.datum247.translatedRoot
  exponent := Elkies28.K28Q027.datum245.exponent
  root0 := Elkies28.K28Q027.datum245.root
  root1 := Elkies28.K28Q027.datum246.root
  root2 := Elkies28.K28Q027.datum247.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138401)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28462, by decide⟩ ⟨28463, by decide⟩ ⟨28464, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138401) = [(28462, 2), (28463, 2), (28464, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum245 ∈ Elkies28.K28C142.rawData := by simp [Elkies28.K28C142.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum246 ∈ Elkies28.K28C142.rawData := by simp [Elkies28.K28C142.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum247 ∈ Elkies28.K28C142.rawData := by simp [Elkies28.K28C142.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q027.datum245 (mem142 Elkies28.K28Q027.datum245 hm0) ⟨28462, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum246 (mem142 Elkies28.K28Q027.datum246 hm1) ⟨28463, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum247 (mem142 Elkies28.K28Q027.datum247 hm2) ⟨28464, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138401

namespace Row138402
local instance : Fact (Nat.Prime 330433) := ⟨Elkies28.K28Q027.datum249.prime⟩
noncomputable def split : SplitData 330433 where
  t0 := Elkies28.K28Q027.datum249.translatedRoot
  t1 := Elkies28.K28Q027.datum250.translatedRoot
  t2 := Elkies28.K28Q027.datum251.translatedRoot
  exponent := Elkies28.K28Q027.datum249.exponent
  root0 := Elkies28.K28Q027.datum249.root
  root1 := Elkies28.K28Q027.datum250.root
  root2 := Elkies28.K28Q027.datum251.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138402)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28466, by decide⟩ ⟨28467, by decide⟩ ⟨28468, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138402) = [(28466, 2), (28467, 2), (28468, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum249 ∈ Elkies28.K28C142.rawData := by simp [Elkies28.K28C142.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum250 ∈ Elkies28.K28C142.rawData := by simp [Elkies28.K28C142.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum251 ∈ Elkies28.K28C142.rawData := by simp [Elkies28.K28C142.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q027.datum249 (mem142 Elkies28.K28Q027.datum249 hm0) ⟨28466, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum250 (mem142 Elkies28.K28Q027.datum250 hm1) ⟨28467, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum251 (mem142 Elkies28.K28Q027.datum251 hm2) ⟨28468, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138402

namespace Row138403
local instance : Fact (Nat.Prime 330439) := ⟨Elkies28.K28Q027.datum252.prime⟩
noncomputable def split : SplitData 330439 where
  t0 := Elkies28.K28Q027.datum252.translatedRoot
  t1 := Elkies28.K28Q027.datum253.translatedRoot
  t2 := Elkies28.K28Q027.datum254.translatedRoot
  exponent := Elkies28.K28Q027.datum252.exponent
  root0 := Elkies28.K28Q027.datum252.root
  root1 := Elkies28.K28Q027.datum253.root
  root2 := Elkies28.K28Q027.datum254.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138403)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28469, by decide⟩ ⟨28470, by decide⟩ ⟨28471, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138403) = [(28469, 2), (28470, 2), (28471, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum252 ∈ Elkies28.K28C142.rawData := by simp [Elkies28.K28C142.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum253 ∈ Elkies28.K28C142.rawData := by simp [Elkies28.K28C142.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum254 ∈ Elkies28.K28C142.rawData := by simp [Elkies28.K28C142.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q027.datum252 (mem142 Elkies28.K28Q027.datum252 hm0) ⟨28469, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum253 (mem142 Elkies28.K28Q027.datum253 hm1) ⟨28470, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum254 (mem142 Elkies28.K28Q027.datum254 hm2) ⟨28471, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138403

namespace Row138404
local instance : Fact (Nat.Prime 330611) := ⟨Elkies28.K28Q027.datum261.prime⟩
noncomputable def split : SplitData 330611 where
  t0 := Elkies28.K28Q027.datum261.translatedRoot
  t1 := Elkies28.K28Q027.datum262.translatedRoot
  t2 := Elkies28.K28Q027.datum263.translatedRoot
  exponent := Elkies28.K28Q027.datum261.exponent
  root0 := Elkies28.K28Q027.datum261.root
  root1 := Elkies28.K28Q027.datum262.root
  root2 := Elkies28.K28Q027.datum263.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138404)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28478, by decide⟩ ⟨28479, by decide⟩ ⟨28480, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138404) = [(28478, 2), (28479, 2), (28480, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum261 ∈ Elkies28.K28C142.rawData := by simp [Elkies28.K28C142.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum262 ∈ Elkies28.K28C142.rawData := by simp [Elkies28.K28C142.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum263 ∈ Elkies28.K28C142.rawData := by simp [Elkies28.K28C142.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q027.datum261 (mem142 Elkies28.K28Q027.datum261 hm0) ⟨28478, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum262 (mem142 Elkies28.K28Q027.datum262 hm1) ⟨28479, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum263 (mem142 Elkies28.K28Q027.datum263 hm2) ⟨28480, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138404

namespace Row138405
local instance : Fact (Nat.Prime 331159) := ⟨Elkies28.K28Q027.datum286.prime⟩
noncomputable def split : SplitData 331159 where
  t0 := Elkies28.K28Q027.datum286.translatedRoot
  t1 := Elkies28.K28Q027.datum287.translatedRoot
  t2 := Elkies28.K28Q027.datum288.translatedRoot
  exponent := Elkies28.K28Q027.datum286.exponent
  root0 := Elkies28.K28Q027.datum286.root
  root1 := Elkies28.K28Q027.datum287.root
  root2 := Elkies28.K28Q027.datum288.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138405)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28503, by decide⟩ ⟨28504, by decide⟩ ⟨28505, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138405) = [(28503, 2), (28504, 2), (28505, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum286 ∈ Elkies28.K28C142.rawData := by simp [Elkies28.K28C142.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum287 ∈ Elkies28.K28C142.rawData := by simp [Elkies28.K28C142.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum288 ∈ Elkies28.K28C142.rawData := by simp [Elkies28.K28C142.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q027.datum286 (mem142 Elkies28.K28Q027.datum286 hm0) ⟨28503, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum287 (mem142 Elkies28.K28Q027.datum287 hm1) ⟨28504, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum288 (mem142 Elkies28.K28Q027.datum288 hm2) ⟨28505, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138405

namespace Row138406
local instance : Fact (Nat.Prime 331213) := ⟨Elkies28.K28Q027.datum290.prime⟩
noncomputable def split : SplitData 331213 where
  t0 := Elkies28.K28Q027.datum290.translatedRoot
  t1 := Elkies28.K28Q027.datum291.translatedRoot
  t2 := Elkies28.K28Q027.datum292.translatedRoot
  exponent := Elkies28.K28Q027.datum290.exponent
  root0 := Elkies28.K28Q027.datum290.root
  root1 := Elkies28.K28Q027.datum291.root
  root2 := Elkies28.K28Q027.datum292.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138406)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28507, by decide⟩ ⟨28508, by decide⟩ ⟨28509, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138406) = [(28507, 2), (28508, 2), (28509, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum290 ∈ Elkies28.K28C142.rawData := by simp [Elkies28.K28C142.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum291 ∈ Elkies28.K28C142.rawData := by simp [Elkies28.K28C142.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum292 ∈ Elkies28.K28C142.rawData := by simp [Elkies28.K28C142.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q027.datum290 (mem142 Elkies28.K28Q027.datum290 hm0) ⟨28507, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum291 (mem142 Elkies28.K28Q027.datum291 hm1) ⟨28508, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum292 (mem142 Elkies28.K28Q027.datum292 hm2) ⟨28509, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138406

namespace Row138407
local instance : Fact (Nat.Prime 331489) := ⟨Elkies28.K28Q027.datum304.prime⟩
noncomputable def split : SplitData 331489 where
  t0 := Elkies28.K28Q027.datum304.translatedRoot
  t1 := Elkies28.K28Q027.datum305.translatedRoot
  t2 := Elkies28.K28Q027.datum306.translatedRoot
  exponent := Elkies28.K28Q027.datum304.exponent
  root0 := Elkies28.K28Q027.datum304.root
  root1 := Elkies28.K28Q027.datum305.root
  root2 := Elkies28.K28Q027.datum306.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138407)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28521, by decide⟩ ⟨28522, by decide⟩ ⟨28523, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138407) = [(28521, 2), (28522, 2), (28523, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum304 ∈ Elkies28.K28C142.rawData := by simp [Elkies28.K28C142.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum305 ∈ Elkies28.K28C142.rawData := by simp [Elkies28.K28C142.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum306 ∈ Elkies28.K28C142.rawData := by simp [Elkies28.K28C142.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q027.datum304 (mem142 Elkies28.K28Q027.datum304 hm0) ⟨28521, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum305 (mem142 Elkies28.K28Q027.datum305 hm1) ⟨28522, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum306 (mem142 Elkies28.K28Q027.datum306 hm2) ⟨28523, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138407

namespace Row138408
local instance : Fact (Nat.Prime 331523) := ⟨Elkies28.K28Q027.datum309.prime⟩
noncomputable def split : SplitData 331523 where
  t0 := Elkies28.K28Q027.datum309.translatedRoot
  t1 := Elkies28.K28Q027.datum310.translatedRoot
  t2 := Elkies28.K28Q027.datum311.translatedRoot
  exponent := Elkies28.K28Q027.datum309.exponent
  root0 := Elkies28.K28Q027.datum309.root
  root1 := Elkies28.K28Q027.datum310.root
  root2 := Elkies28.K28Q027.datum311.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138408)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28526, by decide⟩ ⟨28527, by decide⟩ ⟨28528, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138408) = [(28526, 2), (28527, 2), (28528, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum309 ∈ Elkies28.K28C142.rawData := by simp [Elkies28.K28C142.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum310 ∈ Elkies28.K28C142.rawData := by simp [Elkies28.K28C142.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum311 ∈ Elkies28.K28C142.rawData := by simp [Elkies28.K28C142.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q027.datum309 (mem142 Elkies28.K28Q027.datum309 hm0) ⟨28526, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum310 (mem142 Elkies28.K28Q027.datum310 hm1) ⟨28527, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum311 (mem142 Elkies28.K28Q027.datum311 hm2) ⟨28528, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138408

namespace Row138409
local instance : Fact (Nat.Prime 331537) := ⟨Elkies28.K28Q027.datum312.prime⟩
noncomputable def split : SplitData 331537 where
  t0 := Elkies28.K28Q027.datum312.translatedRoot
  t1 := Elkies28.K28Q027.datum313.translatedRoot
  t2 := Elkies28.K28Q027.datum314.translatedRoot
  exponent := Elkies28.K28Q027.datum312.exponent
  root0 := Elkies28.K28Q027.datum312.root
  root1 := Elkies28.K28Q027.datum313.root
  root2 := Elkies28.K28Q027.datum314.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138409)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28529, by decide⟩ ⟨28530, by decide⟩ ⟨28531, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138409) = [(28529, 2), (28530, 2), (28531, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum312 ∈ Elkies28.K28C142.rawData := by simp [Elkies28.K28C142.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum313 ∈ Elkies28.K28C142.rawData := by simp [Elkies28.K28C142.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum314 ∈ Elkies28.K28C142.rawData := by simp [Elkies28.K28C142.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q027.datum312 (mem142 Elkies28.K28Q027.datum312 hm0) ⟨28529, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum313 (mem142 Elkies28.K28Q027.datum313 hm1) ⟨28530, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum314 (mem142 Elkies28.K28Q027.datum314 hm2) ⟨28531, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138409

namespace Row138410
local instance : Fact (Nat.Prime 331547) := ⟨Elkies28.K28Q027.datum315.prime⟩
noncomputable def split : SplitData 331547 where
  t0 := Elkies28.K28Q027.datum315.translatedRoot
  t1 := Elkies28.K28Q027.datum316.translatedRoot
  t2 := Elkies28.K28Q027.datum317.translatedRoot
  exponent := Elkies28.K28Q027.datum315.exponent
  root0 := Elkies28.K28Q027.datum315.root
  root1 := Elkies28.K28Q027.datum316.root
  root2 := Elkies28.K28Q027.datum317.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138410)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28532, by decide⟩ ⟨28533, by decide⟩ ⟨28534, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138410) = [(28532, 2), (28533, 2), (28534, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum315 ∈ Elkies28.K28C142.rawData := by simp [Elkies28.K28C142.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum316 ∈ Elkies28.K28C142.rawData := by simp [Elkies28.K28C142.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum317 ∈ Elkies28.K28C142.rawData := by simp [Elkies28.K28C142.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q027.datum315 (mem142 Elkies28.K28Q027.datum315 hm0) ⟨28532, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum316 (mem142 Elkies28.K28Q027.datum316 hm1) ⟨28533, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum317 (mem142 Elkies28.K28Q027.datum317 hm2) ⟨28534, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138410

namespace Row138411
local instance : Fact (Nat.Prime 331577) := ⟨Elkies28.K28Q027.datum320.prime⟩
noncomputable def split : SplitData 331577 where
  t0 := Elkies28.K28Q027.datum320.translatedRoot
  t1 := Elkies28.K28Q027.datum321.translatedRoot
  t2 := Elkies28.K28Q027.datum322.translatedRoot
  exponent := Elkies28.K28Q027.datum320.exponent
  root0 := Elkies28.K28Q027.datum320.root
  root1 := Elkies28.K28Q027.datum321.root
  root2 := Elkies28.K28Q027.datum322.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138411)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28537, by decide⟩ ⟨28538, by decide⟩ ⟨28539, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138411) = [(28537, 2), (28538, 2), (28539, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum320 ∈ Elkies28.K28C142.rawData := by simp [Elkies28.K28C142.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum321 ∈ Elkies28.K28C142.rawData := by simp [Elkies28.K28C142.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum322 ∈ Elkies28.K28C142.rawData := by simp [Elkies28.K28C142.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q027.datum320 (mem142 Elkies28.K28Q027.datum320 hm0) ⟨28537, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum321 (mem142 Elkies28.K28Q027.datum321 hm1) ⟨28538, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum322 (mem142 Elkies28.K28Q027.datum322 hm2) ⟨28539, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138411

namespace Row138412
local instance : Fact (Nat.Prime 331579) := ⟨Elkies28.K28Q027.datum323.prime⟩
noncomputable def split : SplitData 331579 where
  t0 := Elkies28.K28Q027.datum323.translatedRoot
  t1 := Elkies28.K28Q027.datum324.translatedRoot
  t2 := Elkies28.K28Q027.datum325.translatedRoot
  exponent := Elkies28.K28Q027.datum323.exponent
  root0 := Elkies28.K28Q027.datum323.root
  root1 := Elkies28.K28Q027.datum324.root
  root2 := Elkies28.K28Q027.datum325.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138412)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28540, by decide⟩ ⟨28541, by decide⟩ ⟨28542, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138412) = [(28540, 2), (28541, 2), (28542, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum323 ∈ Elkies28.K28C142.rawData := by simp [Elkies28.K28C142.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum324 ∈ Elkies28.K28C142.rawData := by simp [Elkies28.K28C142.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum325 ∈ Elkies28.K28C142.rawData := by simp [Elkies28.K28C142.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q027.datum323 (mem142 Elkies28.K28Q027.datum323 hm0) ⟨28540, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum324 (mem142 Elkies28.K28Q027.datum324 hm1) ⟨28541, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum325 (mem142 Elkies28.K28Q027.datum325 hm2) ⟨28542, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138412

namespace Row138413
local instance : Fact (Nat.Prime 331613) := ⟨Elkies28.K28Q027.datum327.prime⟩
noncomputable def split : SplitData 331613 where
  t0 := Elkies28.K28Q027.datum327.translatedRoot
  t1 := Elkies28.K28Q027.datum328.translatedRoot
  t2 := Elkies28.K28Q027.datum329.translatedRoot
  exponent := Elkies28.K28Q027.datum327.exponent
  root0 := Elkies28.K28Q027.datum327.root
  root1 := Elkies28.K28Q027.datum328.root
  root2 := Elkies28.K28Q027.datum329.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138413)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28544, by decide⟩ ⟨28545, by decide⟩ ⟨28546, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138413) = [(28544, 2), (28545, 2), (28546, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum327 ∈ Elkies28.K28C142.rawData := by simp [Elkies28.K28C142.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum328 ∈ Elkies28.K28C142.rawData := by simp [Elkies28.K28C142.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum329 ∈ Elkies28.K28C142.rawData := by simp [Elkies28.K28C142.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q027.datum327 (mem142 Elkies28.K28Q027.datum327 hm0) ⟨28544, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum328 (mem142 Elkies28.K28Q027.datum328 hm1) ⟨28545, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum329 (mem142 Elkies28.K28Q027.datum329 hm2) ⟨28546, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138413

namespace Row138414
local instance : Fact (Nat.Prime 331777) := ⟨Elkies28.K28Q027.datum336.prime⟩
noncomputable def split : SplitData 331777 where
  t0 := Elkies28.K28Q027.datum336.translatedRoot
  t1 := Elkies28.K28Q027.datum337.translatedRoot
  t2 := Elkies28.K28Q027.datum338.translatedRoot
  exponent := Elkies28.K28Q027.datum336.exponent
  root0 := Elkies28.K28Q027.datum336.root
  root1 := Elkies28.K28Q027.datum337.root
  root2 := Elkies28.K28Q027.datum338.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138414)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28553, by decide⟩ ⟨28554, by decide⟩ ⟨28555, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138414) = [(28553, 2), (28554, 2), (28555, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum336 ∈ Elkies28.K28C142.rawData := by simp [Elkies28.K28C142.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum337 ∈ Elkies28.K28C142.rawData := by simp [Elkies28.K28C142.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum338 ∈ Elkies28.K28C142.rawData := by simp [Elkies28.K28C142.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q027.datum336 (mem142 Elkies28.K28Q027.datum336 hm0) ⟨28553, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum337 (mem142 Elkies28.K28Q027.datum337 hm1) ⟨28554, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum338 (mem142 Elkies28.K28Q027.datum338 hm2) ⟨28555, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138414

namespace Row138415
local instance : Fact (Nat.Prime 331997) := ⟨Elkies28.K28Q027.datum348.prime⟩
noncomputable def split : SplitData 331997 where
  t0 := Elkies28.K28Q027.datum348.translatedRoot
  t1 := Elkies28.K28Q027.datum349.translatedRoot
  t2 := Elkies28.K28Q027.datum350.translatedRoot
  exponent := Elkies28.K28Q027.datum348.exponent
  root0 := Elkies28.K28Q027.datum348.root
  root1 := Elkies28.K28Q027.datum349.root
  root2 := Elkies28.K28Q027.datum350.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138415)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28565, by decide⟩ ⟨28566, by decide⟩ ⟨28567, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138415) = [(28565, 2), (28566, 2), (28567, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum348 ∈ Elkies28.K28C142.rawData := by simp [Elkies28.K28C142.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum349 ∈ Elkies28.K28C142.rawData := by simp [Elkies28.K28C142.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum350 ∈ Elkies28.K28C142.rawData := by simp [Elkies28.K28C142.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q027.datum348 (mem142 Elkies28.K28Q027.datum348 hm0) ⟨28565, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum349 (mem142 Elkies28.K28Q027.datum349 hm1) ⟨28566, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum350 (mem142 Elkies28.K28Q027.datum350 hm2) ⟨28567, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138415

namespace Row138416
local instance : Fact (Nat.Prime 332147) := ⟨Elkies28.K28Q027.datum354.prime⟩
noncomputable def split : SplitData 332147 where
  t0 := Elkies28.K28Q027.datum354.translatedRoot
  t1 := Elkies28.K28Q027.datum355.translatedRoot
  t2 := Elkies28.K28Q027.datum356.translatedRoot
  exponent := Elkies28.K28Q027.datum354.exponent
  root0 := Elkies28.K28Q027.datum354.root
  root1 := Elkies28.K28Q027.datum355.root
  root2 := Elkies28.K28Q027.datum356.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138416)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28571, by decide⟩ ⟨28572, by decide⟩ ⟨28573, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138416) = [(28571, 2), (28572, 2), (28573, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum354 ∈ Elkies28.K28C142.rawData := by simp [Elkies28.K28C142.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum355 ∈ Elkies28.K28C142.rawData := by simp [Elkies28.K28C142.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum356 ∈ Elkies28.K28C142.rawData := by simp [Elkies28.K28C142.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q027.datum354 (mem142 Elkies28.K28Q027.datum354 hm0) ⟨28571, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum355 (mem142 Elkies28.K28Q027.datum355 hm1) ⟨28572, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum356 (mem142 Elkies28.K28Q027.datum356 hm2) ⟨28573, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138416

namespace Row138417
local instance : Fact (Nat.Prime 332201) := ⟨Elkies28.K28Q027.datum360.prime⟩
noncomputable def split : SplitData 332201 where
  t0 := Elkies28.K28Q027.datum360.translatedRoot
  t1 := Elkies28.K28Q027.datum361.translatedRoot
  t2 := Elkies28.K28Q027.datum362.translatedRoot
  exponent := Elkies28.K28Q027.datum360.exponent
  root0 := Elkies28.K28Q027.datum360.root
  root1 := Elkies28.K28Q027.datum361.root
  root2 := Elkies28.K28Q027.datum362.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138417)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28577, by decide⟩ ⟨28578, by decide⟩ ⟨28579, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138417) = [(28577, 2), (28578, 2), (28579, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum360 ∈ Elkies28.K28C142.rawData := by simp [Elkies28.K28C142.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum361 ∈ Elkies28.K28C142.rawData := by simp [Elkies28.K28C142.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum362 ∈ Elkies28.K28C142.rawData := by simp [Elkies28.K28C142.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q027.datum360 (mem142 Elkies28.K28Q027.datum360 hm0) ⟨28577, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum361 (mem142 Elkies28.K28Q027.datum361 hm1) ⟨28578, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum362 (mem142 Elkies28.K28Q027.datum362 hm2) ⟨28579, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138417

namespace Row138418
local instance : Fact (Nat.Prime 332221) := ⟨Elkies28.K28Q027.datum366.prime⟩
noncomputable def split : SplitData 332221 where
  t0 := Elkies28.K28Q027.datum366.translatedRoot
  t1 := Elkies28.K28Q027.datum367.translatedRoot
  t2 := Elkies28.K28Q027.datum368.translatedRoot
  exponent := Elkies28.K28Q027.datum366.exponent
  root0 := Elkies28.K28Q027.datum366.root
  root1 := Elkies28.K28Q027.datum367.root
  root2 := Elkies28.K28Q027.datum368.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138418)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28583, by decide⟩ ⟨28584, by decide⟩ ⟨28585, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138418) = [(28583, 2), (28584, 2), (28585, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum366 ∈ Elkies28.K28C142.rawData := by simp [Elkies28.K28C142.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum367 ∈ Elkies28.K28C142.rawData := by simp [Elkies28.K28C142.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum368 ∈ Elkies28.K28C142.rawData := by simp [Elkies28.K28C142.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q027.datum366 (mem142 Elkies28.K28Q027.datum366 hm0) ⟨28583, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum367 (mem142 Elkies28.K28Q027.datum367 hm1) ⟨28584, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum368 (mem142 Elkies28.K28Q027.datum368 hm2) ⟨28585, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138418

namespace Row138419
local instance : Fact (Nat.Prime 332509) := ⟨Elkies28.K28Q027.datum384.prime⟩
noncomputable def split : SplitData 332509 where
  t0 := Elkies28.K28Q027.datum384.translatedRoot
  t1 := Elkies28.K28Q027.datum385.translatedRoot
  t2 := Elkies28.K28Q027.datum386.translatedRoot
  exponent := Elkies28.K28Q027.datum384.exponent
  root0 := Elkies28.K28Q027.datum384.root
  root1 := Elkies28.K28Q027.datum385.root
  root2 := Elkies28.K28Q027.datum386.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138419)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28601, by decide⟩ ⟨28602, by decide⟩ ⟨28603, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138419) = [(28601, 2), (28602, 2), (28603, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum384 ∈ Elkies28.K28C143.rawData := by simp [Elkies28.K28C143.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum385 ∈ Elkies28.K28C143.rawData := by simp [Elkies28.K28C143.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum386 ∈ Elkies28.K28C143.rawData := by simp [Elkies28.K28C143.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q027.datum384 (mem143 Elkies28.K28Q027.datum384 hm0) ⟨28601, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum385 (mem143 Elkies28.K28Q027.datum385 hm1) ⟨28602, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum386 (mem143 Elkies28.K28Q027.datum386 hm2) ⟨28603, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138419

namespace Row138420
local instance : Fact (Nat.Prime 332567) := ⟨Elkies28.K28Q027.datum388.prime⟩
noncomputable def split : SplitData 332567 where
  t0 := Elkies28.K28Q027.datum388.translatedRoot
  t1 := Elkies28.K28Q027.datum389.translatedRoot
  t2 := Elkies28.K28Q027.datum390.translatedRoot
  exponent := Elkies28.K28Q027.datum388.exponent
  root0 := Elkies28.K28Q027.datum388.root
  root1 := Elkies28.K28Q027.datum389.root
  root2 := Elkies28.K28Q027.datum390.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138420)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28605, by decide⟩ ⟨28606, by decide⟩ ⟨28607, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138420) = [(28605, 2), (28606, 2), (28607, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum388 ∈ Elkies28.K28C143.rawData := by simp [Elkies28.K28C143.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum389 ∈ Elkies28.K28C143.rawData := by simp [Elkies28.K28C143.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum390 ∈ Elkies28.K28C143.rawData := by simp [Elkies28.K28C143.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q027.datum388 (mem143 Elkies28.K28Q027.datum388 hm0) ⟨28605, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum389 (mem143 Elkies28.K28Q027.datum389 hm1) ⟨28606, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum390 (mem143 Elkies28.K28Q027.datum390 hm2) ⟨28607, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138420

namespace Row138421
local instance : Fact (Nat.Prime 332569) := ⟨Elkies28.K28Q027.datum391.prime⟩
noncomputable def split : SplitData 332569 where
  t0 := Elkies28.K28Q027.datum391.translatedRoot
  t1 := Elkies28.K28Q027.datum392.translatedRoot
  t2 := Elkies28.K28Q027.datum393.translatedRoot
  exponent := Elkies28.K28Q027.datum391.exponent
  root0 := Elkies28.K28Q027.datum391.root
  root1 := Elkies28.K28Q027.datum392.root
  root2 := Elkies28.K28Q027.datum393.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138421)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28608, by decide⟩ ⟨28609, by decide⟩ ⟨28610, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138421) = [(28608, 2), (28609, 2), (28610, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum391 ∈ Elkies28.K28C143.rawData := by simp [Elkies28.K28C143.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum392 ∈ Elkies28.K28C143.rawData := by simp [Elkies28.K28C143.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum393 ∈ Elkies28.K28C143.rawData := by simp [Elkies28.K28C143.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q027.datum391 (mem143 Elkies28.K28Q027.datum391 hm0) ⟨28608, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum392 (mem143 Elkies28.K28Q027.datum392 hm1) ⟨28609, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q027.datum393 (mem143 Elkies28.K28Q027.datum393 hm2) ⟨28610, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138421

namespace Row138422
local instance : Fact (Nat.Prime 332711) := ⟨Elkies28.K28Q027.datum399.prime⟩
noncomputable def split : SplitData 332711 where
  t0 := Elkies28.K28Q027.datum399.translatedRoot
  t1 := Elkies28.K28Q028.datum000.translatedRoot
  t2 := Elkies28.K28Q028.datum001.translatedRoot
  exponent := Elkies28.K28Q027.datum399.exponent
  root0 := Elkies28.K28Q027.datum399.root
  root1 := Elkies28.K28Q028.datum000.root
  root2 := Elkies28.K28Q028.datum001.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138422)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28616, by decide⟩ ⟨28617, by decide⟩ ⟨28618, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138422) = [(28616, 2), (28617, 2), (28618, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum399 ∈ Elkies28.K28C143.rawData := by simp [Elkies28.K28C143.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum000 ∈ Elkies28.K28C143.rawData := by simp [Elkies28.K28C143.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum001 ∈ Elkies28.K28C143.rawData := by simp [Elkies28.K28C143.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q027.datum399 (mem143 Elkies28.K28Q027.datum399 hm0) ⟨28616, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum000 (mem143 Elkies28.K28Q028.datum000 hm1) ⟨28617, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum001 (mem143 Elkies28.K28Q028.datum001 hm2) ⟨28618, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138422

namespace Row138423
local instance : Fact (Nat.Prime 332837) := ⟨Elkies28.K28Q028.datum005.prime⟩
noncomputable def split : SplitData 332837 where
  t0 := Elkies28.K28Q028.datum005.translatedRoot
  t1 := Elkies28.K28Q028.datum006.translatedRoot
  t2 := Elkies28.K28Q028.datum007.translatedRoot
  exponent := Elkies28.K28Q028.datum005.exponent
  root0 := Elkies28.K28Q028.datum005.root
  root1 := Elkies28.K28Q028.datum006.root
  root2 := Elkies28.K28Q028.datum007.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138423)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28622, by decide⟩ ⟨28623, by decide⟩ ⟨28624, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138423) = [(28622, 2), (28623, 2), (28624, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum005 ∈ Elkies28.K28C143.rawData := by simp [Elkies28.K28C143.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum006 ∈ Elkies28.K28C143.rawData := by simp [Elkies28.K28C143.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum007 ∈ Elkies28.K28C143.rawData := by simp [Elkies28.K28C143.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q028.datum005 (mem143 Elkies28.K28Q028.datum005 hm0) ⟨28622, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum006 (mem143 Elkies28.K28Q028.datum006 hm1) ⟨28623, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum007 (mem143 Elkies28.K28Q028.datum007 hm2) ⟨28624, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138423

namespace Row138424
local instance : Fact (Nat.Prime 333227) := ⟨Elkies28.K28Q028.datum023.prime⟩
noncomputable def split : SplitData 333227 where
  t0 := Elkies28.K28Q028.datum023.translatedRoot
  t1 := Elkies28.K28Q028.datum024.translatedRoot
  t2 := Elkies28.K28Q028.datum025.translatedRoot
  exponent := Elkies28.K28Q028.datum023.exponent
  root0 := Elkies28.K28Q028.datum023.root
  root1 := Elkies28.K28Q028.datum024.root
  root2 := Elkies28.K28Q028.datum025.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138424)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28640, by decide⟩ ⟨28641, by decide⟩ ⟨28642, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138424) = [(28640, 2), (28641, 2), (28642, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum023 ∈ Elkies28.K28C143.rawData := by simp [Elkies28.K28C143.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum024 ∈ Elkies28.K28C143.rawData := by simp [Elkies28.K28C143.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum025 ∈ Elkies28.K28C143.rawData := by simp [Elkies28.K28C143.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q028.datum023 (mem143 Elkies28.K28Q028.datum023 hm0) ⟨28640, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum024 (mem143 Elkies28.K28Q028.datum024 hm1) ⟨28641, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum025 (mem143 Elkies28.K28Q028.datum025 hm2) ⟨28642, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138424

namespace Row138425
local instance : Fact (Nat.Prime 333323) := ⟨Elkies28.K28Q028.datum030.prime⟩
noncomputable def split : SplitData 333323 where
  t0 := Elkies28.K28Q028.datum030.translatedRoot
  t1 := Elkies28.K28Q028.datum031.translatedRoot
  t2 := Elkies28.K28Q028.datum032.translatedRoot
  exponent := Elkies28.K28Q028.datum030.exponent
  root0 := Elkies28.K28Q028.datum030.root
  root1 := Elkies28.K28Q028.datum031.root
  root2 := Elkies28.K28Q028.datum032.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138425)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28647, by decide⟩ ⟨28648, by decide⟩ ⟨28649, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138425) = [(28647, 2), (28648, 2), (28649, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum030 ∈ Elkies28.K28C143.rawData := by simp [Elkies28.K28C143.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum031 ∈ Elkies28.K28C143.rawData := by simp [Elkies28.K28C143.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum032 ∈ Elkies28.K28C143.rawData := by simp [Elkies28.K28C143.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q028.datum030 (mem143 Elkies28.K28Q028.datum030 hm0) ⟨28647, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum031 (mem143 Elkies28.K28Q028.datum031 hm1) ⟨28648, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum032 (mem143 Elkies28.K28Q028.datum032 hm2) ⟨28649, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138425

namespace Row138426
local instance : Fact (Nat.Prime 333427) := ⟨Elkies28.K28Q028.datum039.prime⟩
noncomputable def split : SplitData 333427 where
  t0 := Elkies28.K28Q028.datum039.translatedRoot
  t1 := Elkies28.K28Q028.datum040.translatedRoot
  t2 := Elkies28.K28Q028.datum041.translatedRoot
  exponent := Elkies28.K28Q028.datum039.exponent
  root0 := Elkies28.K28Q028.datum039.root
  root1 := Elkies28.K28Q028.datum040.root
  root2 := Elkies28.K28Q028.datum041.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138426)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28656, by decide⟩ ⟨28657, by decide⟩ ⟨28658, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138426) = [(28656, 2), (28657, 2), (28658, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum039 ∈ Elkies28.K28C143.rawData := by simp [Elkies28.K28C143.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum040 ∈ Elkies28.K28C143.rawData := by simp [Elkies28.K28C143.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum041 ∈ Elkies28.K28C143.rawData := by simp [Elkies28.K28C143.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q028.datum039 (mem143 Elkies28.K28Q028.datum039 hm0) ⟨28656, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum040 (mem143 Elkies28.K28Q028.datum040 hm1) ⟨28657, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum041 (mem143 Elkies28.K28Q028.datum041 hm2) ⟨28658, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138426

namespace Row138427
local instance : Fact (Nat.Prime 333679) := ⟨Elkies28.K28Q028.datum054.prime⟩
noncomputable def split : SplitData 333679 where
  t0 := Elkies28.K28Q028.datum054.translatedRoot
  t1 := Elkies28.K28Q028.datum055.translatedRoot
  t2 := Elkies28.K28Q028.datum056.translatedRoot
  exponent := Elkies28.K28Q028.datum054.exponent
  root0 := Elkies28.K28Q028.datum054.root
  root1 := Elkies28.K28Q028.datum055.root
  root2 := Elkies28.K28Q028.datum056.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138427)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28671, by decide⟩ ⟨28672, by decide⟩ ⟨28673, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138427) = [(28671, 2), (28672, 2), (28673, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum054 ∈ Elkies28.K28C143.rawData := by simp [Elkies28.K28C143.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum055 ∈ Elkies28.K28C143.rawData := by simp [Elkies28.K28C143.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum056 ∈ Elkies28.K28C143.rawData := by simp [Elkies28.K28C143.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q028.datum054 (mem143 Elkies28.K28Q028.datum054 hm0) ⟨28671, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum055 (mem143 Elkies28.K28Q028.datum055 hm1) ⟨28672, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum056 (mem143 Elkies28.K28Q028.datum056 hm2) ⟨28673, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138427

namespace Row138428
local instance : Fact (Nat.Prime 333701) := ⟨Elkies28.K28Q028.datum057.prime⟩
noncomputable def split : SplitData 333701 where
  t0 := Elkies28.K28Q028.datum057.translatedRoot
  t1 := Elkies28.K28Q028.datum058.translatedRoot
  t2 := Elkies28.K28Q028.datum059.translatedRoot
  exponent := Elkies28.K28Q028.datum057.exponent
  root0 := Elkies28.K28Q028.datum057.root
  root1 := Elkies28.K28Q028.datum058.root
  root2 := Elkies28.K28Q028.datum059.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138428)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28674, by decide⟩ ⟨28675, by decide⟩ ⟨28676, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138428) = [(28674, 2), (28675, 2), (28676, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum057 ∈ Elkies28.K28C143.rawData := by simp [Elkies28.K28C143.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum058 ∈ Elkies28.K28C143.rawData := by simp [Elkies28.K28C143.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum059 ∈ Elkies28.K28C143.rawData := by simp [Elkies28.K28C143.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q028.datum057 (mem143 Elkies28.K28Q028.datum057 hm0) ⟨28674, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum058 (mem143 Elkies28.K28Q028.datum058 hm1) ⟨28675, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum059 (mem143 Elkies28.K28Q028.datum059 hm2) ⟨28676, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138428

namespace Row138429
local instance : Fact (Nat.Prime 333721) := ⟨Elkies28.K28Q028.datum061.prime⟩
noncomputable def split : SplitData 333721 where
  t0 := Elkies28.K28Q028.datum061.translatedRoot
  t1 := Elkies28.K28Q028.datum062.translatedRoot
  t2 := Elkies28.K28Q028.datum063.translatedRoot
  exponent := Elkies28.K28Q028.datum061.exponent
  root0 := Elkies28.K28Q028.datum061.root
  root1 := Elkies28.K28Q028.datum062.root
  root2 := Elkies28.K28Q028.datum063.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138429)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28678, by decide⟩ ⟨28679, by decide⟩ ⟨28680, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138429) = [(28678, 2), (28679, 2), (28680, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum061 ∈ Elkies28.K28C143.rawData := by simp [Elkies28.K28C143.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum062 ∈ Elkies28.K28C143.rawData := by simp [Elkies28.K28C143.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum063 ∈ Elkies28.K28C143.rawData := by simp [Elkies28.K28C143.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q028.datum061 (mem143 Elkies28.K28Q028.datum061 hm0) ⟨28678, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum062 (mem143 Elkies28.K28Q028.datum062 hm1) ⟨28679, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum063 (mem143 Elkies28.K28Q028.datum063 hm2) ⟨28680, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138429

namespace Row138430
local instance : Fact (Nat.Prime 333997) := ⟨Elkies28.K28Q028.datum079.prime⟩
noncomputable def split : SplitData 333997 where
  t0 := Elkies28.K28Q028.datum079.translatedRoot
  t1 := Elkies28.K28Q028.datum080.translatedRoot
  t2 := Elkies28.K28Q028.datum081.translatedRoot
  exponent := Elkies28.K28Q028.datum079.exponent
  root0 := Elkies28.K28Q028.datum079.root
  root1 := Elkies28.K28Q028.datum080.root
  root2 := Elkies28.K28Q028.datum081.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138430)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28696, by decide⟩ ⟨28697, by decide⟩ ⟨28698, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138430) = [(28696, 2), (28697, 2), (28698, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum079 ∈ Elkies28.K28C143.rawData := by simp [Elkies28.K28C143.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum080 ∈ Elkies28.K28C143.rawData := by simp [Elkies28.K28C143.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum081 ∈ Elkies28.K28C143.rawData := by simp [Elkies28.K28C143.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q028.datum079 (mem143 Elkies28.K28Q028.datum079 hm0) ⟨28696, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum080 (mem143 Elkies28.K28Q028.datum080 hm1) ⟨28697, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum081 (mem143 Elkies28.K28Q028.datum081 hm2) ⟨28698, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138430

namespace Row138431
local instance : Fact (Nat.Prime 334133) := ⟨Elkies28.K28Q028.datum086.prime⟩
noncomputable def split : SplitData 334133 where
  t0 := Elkies28.K28Q028.datum086.translatedRoot
  t1 := Elkies28.K28Q028.datum087.translatedRoot
  t2 := Elkies28.K28Q028.datum088.translatedRoot
  exponent := Elkies28.K28Q028.datum086.exponent
  root0 := Elkies28.K28Q028.datum086.root
  root1 := Elkies28.K28Q028.datum087.root
  root2 := Elkies28.K28Q028.datum088.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138431)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28703, by decide⟩ ⟨28704, by decide⟩ ⟨28705, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138431) = [(28703, 2), (28704, 2), (28705, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum086 ∈ Elkies28.K28C143.rawData := by simp [Elkies28.K28C143.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum087 ∈ Elkies28.K28C143.rawData := by simp [Elkies28.K28C143.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum088 ∈ Elkies28.K28C143.rawData := by simp [Elkies28.K28C143.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q028.datum086 (mem143 Elkies28.K28Q028.datum086 hm0) ⟨28703, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum087 (mem143 Elkies28.K28Q028.datum087 hm1) ⟨28704, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum088 (mem143 Elkies28.K28Q028.datum088 hm2) ⟨28705, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138431

namespace Row138432
local instance : Fact (Nat.Prime 334171) := ⟨Elkies28.K28Q028.datum090.prime⟩
noncomputable def split : SplitData 334171 where
  t0 := Elkies28.K28Q028.datum090.translatedRoot
  t1 := Elkies28.K28Q028.datum091.translatedRoot
  t2 := Elkies28.K28Q028.datum092.translatedRoot
  exponent := Elkies28.K28Q028.datum090.exponent
  root0 := Elkies28.K28Q028.datum090.root
  root1 := Elkies28.K28Q028.datum091.root
  root2 := Elkies28.K28Q028.datum092.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138432)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28707, by decide⟩ ⟨28708, by decide⟩ ⟨28709, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138432) = [(28707, 2), (28708, 2), (28709, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum090 ∈ Elkies28.K28C143.rawData := by simp [Elkies28.K28C143.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum091 ∈ Elkies28.K28C143.rawData := by simp [Elkies28.K28C143.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum092 ∈ Elkies28.K28C143.rawData := by simp [Elkies28.K28C143.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q028.datum090 (mem143 Elkies28.K28Q028.datum090 hm0) ⟨28707, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum091 (mem143 Elkies28.K28Q028.datum091 hm1) ⟨28708, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum092 (mem143 Elkies28.K28Q028.datum092 hm2) ⟨28709, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138432

namespace Row138433
local instance : Fact (Nat.Prime 334289) := ⟨Elkies28.K28Q028.datum095.prime⟩
noncomputable def split : SplitData 334289 where
  t0 := Elkies28.K28Q028.datum095.translatedRoot
  t1 := Elkies28.K28Q028.datum096.translatedRoot
  t2 := Elkies28.K28Q028.datum097.translatedRoot
  exponent := Elkies28.K28Q028.datum095.exponent
  root0 := Elkies28.K28Q028.datum095.root
  root1 := Elkies28.K28Q028.datum096.root
  root2 := Elkies28.K28Q028.datum097.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138433)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28712, by decide⟩ ⟨28713, by decide⟩ ⟨28714, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138433) = [(28712, 2), (28713, 2), (28714, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum095 ∈ Elkies28.K28C143.rawData := by simp [Elkies28.K28C143.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum096 ∈ Elkies28.K28C143.rawData := by simp [Elkies28.K28C143.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum097 ∈ Elkies28.K28C143.rawData := by simp [Elkies28.K28C143.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q028.datum095 (mem143 Elkies28.K28Q028.datum095 hm0) ⟨28712, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum096 (mem143 Elkies28.K28Q028.datum096 hm1) ⟨28713, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum097 (mem143 Elkies28.K28Q028.datum097 hm2) ⟨28714, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138433

namespace Row138434
local instance : Fact (Nat.Prime 334429) := ⟨Elkies28.K28Q028.datum108.prime⟩
noncomputable def split : SplitData 334429 where
  t0 := Elkies28.K28Q028.datum108.translatedRoot
  t1 := Elkies28.K28Q028.datum109.translatedRoot
  t2 := Elkies28.K28Q028.datum110.translatedRoot
  exponent := Elkies28.K28Q028.datum108.exponent
  root0 := Elkies28.K28Q028.datum108.root
  root1 := Elkies28.K28Q028.datum109.root
  root2 := Elkies28.K28Q028.datum110.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138434)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28725, by decide⟩ ⟨28726, by decide⟩ ⟨28727, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138434) = [(28725, 2), (28726, 2), (28727, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum108 ∈ Elkies28.K28C143.rawData := by simp [Elkies28.K28C143.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum109 ∈ Elkies28.K28C143.rawData := by simp [Elkies28.K28C143.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum110 ∈ Elkies28.K28C143.rawData := by simp [Elkies28.K28C143.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q028.datum108 (mem143 Elkies28.K28Q028.datum108 hm0) ⟨28725, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum109 (mem143 Elkies28.K28Q028.datum109 hm1) ⟨28726, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum110 (mem143 Elkies28.K28Q028.datum110 hm2) ⟨28727, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138434

namespace Row138435
local instance : Fact (Nat.Prime 334487) := ⟨Elkies28.K28Q028.datum111.prime⟩
noncomputable def split : SplitData 334487 where
  t0 := Elkies28.K28Q028.datum111.translatedRoot
  t1 := Elkies28.K28Q028.datum112.translatedRoot
  t2 := Elkies28.K28Q028.datum113.translatedRoot
  exponent := Elkies28.K28Q028.datum111.exponent
  root0 := Elkies28.K28Q028.datum111.root
  root1 := Elkies28.K28Q028.datum112.root
  root2 := Elkies28.K28Q028.datum113.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138435)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28728, by decide⟩ ⟨28729, by decide⟩ ⟨28730, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138435) = [(28728, 2), (28729, 2), (28730, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum111 ∈ Elkies28.K28C143.rawData := by simp [Elkies28.K28C143.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum112 ∈ Elkies28.K28C143.rawData := by simp [Elkies28.K28C143.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum113 ∈ Elkies28.K28C143.rawData := by simp [Elkies28.K28C143.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q028.datum111 (mem143 Elkies28.K28Q028.datum111 hm0) ⟨28728, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum112 (mem143 Elkies28.K28Q028.datum112 hm1) ⟨28729, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum113 (mem143 Elkies28.K28Q028.datum113 hm2) ⟨28730, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138435

namespace Row138436
local instance : Fact (Nat.Prime 334493) := ⟨Elkies28.K28Q028.datum114.prime⟩
noncomputable def split : SplitData 334493 where
  t0 := Elkies28.K28Q028.datum114.translatedRoot
  t1 := Elkies28.K28Q028.datum115.translatedRoot
  t2 := Elkies28.K28Q028.datum116.translatedRoot
  exponent := Elkies28.K28Q028.datum114.exponent
  root0 := Elkies28.K28Q028.datum114.root
  root1 := Elkies28.K28Q028.datum115.root
  root2 := Elkies28.K28Q028.datum116.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138436)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28731, by decide⟩ ⟨28732, by decide⟩ ⟨28733, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138436) = [(28731, 2), (28732, 2), (28733, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum114 ∈ Elkies28.K28C143.rawData := by simp [Elkies28.K28C143.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum115 ∈ Elkies28.K28C143.rawData := by simp [Elkies28.K28C143.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum116 ∈ Elkies28.K28C143.rawData := by simp [Elkies28.K28C143.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q028.datum114 (mem143 Elkies28.K28Q028.datum114 hm0) ⟨28731, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum115 (mem143 Elkies28.K28Q028.datum115 hm1) ⟨28732, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum116 (mem143 Elkies28.K28Q028.datum116 hm2) ⟨28733, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138436

namespace Row138437
local instance : Fact (Nat.Prime 334541) := ⟨Elkies28.K28Q028.datum119.prime⟩
noncomputable def split : SplitData 334541 where
  t0 := Elkies28.K28Q028.datum119.translatedRoot
  t1 := Elkies28.K28Q028.datum120.translatedRoot
  t2 := Elkies28.K28Q028.datum121.translatedRoot
  exponent := Elkies28.K28Q028.datum119.exponent
  root0 := Elkies28.K28Q028.datum119.root
  root1 := Elkies28.K28Q028.datum120.root
  root2 := Elkies28.K28Q028.datum121.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138437)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28736, by decide⟩ ⟨28737, by decide⟩ ⟨28738, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138437) = [(28736, 2), (28737, 2), (28738, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum119 ∈ Elkies28.K28C143.rawData := by simp [Elkies28.K28C143.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum120 ∈ Elkies28.K28C143.rawData := by simp [Elkies28.K28C143.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum121 ∈ Elkies28.K28C143.rawData := by simp [Elkies28.K28C143.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q028.datum119 (mem143 Elkies28.K28Q028.datum119 hm0) ⟨28736, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum120 (mem143 Elkies28.K28Q028.datum120 hm1) ⟨28737, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum121 (mem143 Elkies28.K28Q028.datum121 hm2) ⟨28738, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138437

namespace Row138438
local instance : Fact (Nat.Prime 334561) := ⟨Elkies28.K28Q028.datum123.prime⟩
noncomputable def split : SplitData 334561 where
  t0 := Elkies28.K28Q028.datum123.translatedRoot
  t1 := Elkies28.K28Q028.datum124.translatedRoot
  t2 := Elkies28.K28Q028.datum125.translatedRoot
  exponent := Elkies28.K28Q028.datum123.exponent
  root0 := Elkies28.K28Q028.datum123.root
  root1 := Elkies28.K28Q028.datum124.root
  root2 := Elkies28.K28Q028.datum125.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138438)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28740, by decide⟩ ⟨28741, by decide⟩ ⟨28742, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138438) = [(28740, 2), (28741, 2), (28742, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum123 ∈ Elkies28.K28C143.rawData := by simp [Elkies28.K28C143.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum124 ∈ Elkies28.K28C143.rawData := by simp [Elkies28.K28C143.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum125 ∈ Elkies28.K28C143.rawData := by simp [Elkies28.K28C143.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q028.datum123 (mem143 Elkies28.K28Q028.datum123 hm0) ⟨28740, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum124 (mem143 Elkies28.K28Q028.datum124 hm1) ⟨28741, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum125 (mem143 Elkies28.K28Q028.datum125 hm2) ⟨28742, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138438

namespace Row138439
local instance : Fact (Nat.Prime 334619) := ⟨Elkies28.K28Q028.datum127.prime⟩
noncomputable def split : SplitData 334619 where
  t0 := Elkies28.K28Q028.datum127.translatedRoot
  t1 := Elkies28.K28Q028.datum128.translatedRoot
  t2 := Elkies28.K28Q028.datum129.translatedRoot
  exponent := Elkies28.K28Q028.datum127.exponent
  root0 := Elkies28.K28Q028.datum127.root
  root1 := Elkies28.K28Q028.datum128.root
  root2 := Elkies28.K28Q028.datum129.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138439)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28744, by decide⟩ ⟨28745, by decide⟩ ⟨28746, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138439) = [(28744, 2), (28745, 2), (28746, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum127 ∈ Elkies28.K28C143.rawData := by simp [Elkies28.K28C143.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum128 ∈ Elkies28.K28C143.rawData := by simp [Elkies28.K28C143.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum129 ∈ Elkies28.K28C143.rawData := by simp [Elkies28.K28C143.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q028.datum127 (mem143 Elkies28.K28Q028.datum127 hm0) ⟨28744, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum128 (mem143 Elkies28.K28Q028.datum128 hm1) ⟨28745, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum129 (mem143 Elkies28.K28Q028.datum129 hm2) ⟨28746, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138439

namespace Row138440
local instance : Fact (Nat.Prime 334963) := ⟨Elkies28.K28Q028.datum144.prime⟩
noncomputable def split : SplitData 334963 where
  t0 := Elkies28.K28Q028.datum144.translatedRoot
  t1 := Elkies28.K28Q028.datum145.translatedRoot
  t2 := Elkies28.K28Q028.datum146.translatedRoot
  exponent := Elkies28.K28Q028.datum144.exponent
  root0 := Elkies28.K28Q028.datum144.root
  root1 := Elkies28.K28Q028.datum145.root
  root2 := Elkies28.K28Q028.datum146.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138440)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28761, by decide⟩ ⟨28762, by decide⟩ ⟨28763, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138440) = [(28761, 2), (28762, 2), (28763, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum144 ∈ Elkies28.K28C143.rawData := by simp [Elkies28.K28C143.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum145 ∈ Elkies28.K28C143.rawData := by simp [Elkies28.K28C143.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum146 ∈ Elkies28.K28C143.rawData := by simp [Elkies28.K28C143.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q028.datum144 (mem143 Elkies28.K28Q028.datum144 hm0) ⟨28761, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum145 (mem143 Elkies28.K28Q028.datum145 hm1) ⟨28762, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum146 (mem143 Elkies28.K28Q028.datum146 hm2) ⟨28763, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138440

namespace Row138441
local instance : Fact (Nat.Prime 335009) := ⟨Elkies28.K28Q028.datum149.prime⟩
noncomputable def split : SplitData 335009 where
  t0 := Elkies28.K28Q028.datum149.translatedRoot
  t1 := Elkies28.K28Q028.datum150.translatedRoot
  t2 := Elkies28.K28Q028.datum151.translatedRoot
  exponent := Elkies28.K28Q028.datum149.exponent
  root0 := Elkies28.K28Q028.datum149.root
  root1 := Elkies28.K28Q028.datum150.root
  root2 := Elkies28.K28Q028.datum151.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138441)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28766, by decide⟩ ⟨28767, by decide⟩ ⟨28768, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138441) = [(28766, 2), (28767, 2), (28768, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum149 ∈ Elkies28.K28C143.rawData := by simp [Elkies28.K28C143.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum150 ∈ Elkies28.K28C143.rawData := by simp [Elkies28.K28C143.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum151 ∈ Elkies28.K28C143.rawData := by simp [Elkies28.K28C143.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q028.datum149 (mem143 Elkies28.K28Q028.datum149 hm0) ⟨28766, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum150 (mem143 Elkies28.K28Q028.datum150 hm1) ⟨28767, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum151 (mem143 Elkies28.K28Q028.datum151 hm2) ⟨28768, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138441

namespace Row138442
local instance : Fact (Nat.Prime 335113) := ⟨Elkies28.K28Q028.datum158.prime⟩
noncomputable def split : SplitData 335113 where
  t0 := Elkies28.K28Q028.datum158.translatedRoot
  t1 := Elkies28.K28Q028.datum159.translatedRoot
  t2 := Elkies28.K28Q028.datum160.translatedRoot
  exponent := Elkies28.K28Q028.datum158.exponent
  root0 := Elkies28.K28Q028.datum158.root
  root1 := Elkies28.K28Q028.datum159.root
  root2 := Elkies28.K28Q028.datum160.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138442)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28775, by decide⟩ ⟨28776, by decide⟩ ⟨28777, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138442) = [(28775, 2), (28776, 2), (28777, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum158 ∈ Elkies28.K28C143.rawData := by simp [Elkies28.K28C143.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum159 ∈ Elkies28.K28C143.rawData := by simp [Elkies28.K28C143.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum160 ∈ Elkies28.K28C143.rawData := by simp [Elkies28.K28C143.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q028.datum158 (mem143 Elkies28.K28Q028.datum158 hm0) ⟨28775, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum159 (mem143 Elkies28.K28Q028.datum159 hm1) ⟨28776, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum160 (mem143 Elkies28.K28Q028.datum160 hm2) ⟨28777, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138442

namespace Row138443
local instance : Fact (Nat.Prime 335161) := ⟨Elkies28.K28Q028.datum162.prime⟩
noncomputable def split : SplitData 335161 where
  t0 := Elkies28.K28Q028.datum162.translatedRoot
  t1 := Elkies28.K28Q028.datum163.translatedRoot
  t2 := Elkies28.K28Q028.datum164.translatedRoot
  exponent := Elkies28.K28Q028.datum162.exponent
  root0 := Elkies28.K28Q028.datum162.root
  root1 := Elkies28.K28Q028.datum163.root
  root2 := Elkies28.K28Q028.datum164.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138443)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28779, by decide⟩ ⟨28780, by decide⟩ ⟨28781, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138443) = [(28779, 2), (28780, 2), (28781, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum162 ∈ Elkies28.K28C143.rawData := by simp [Elkies28.K28C143.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum163 ∈ Elkies28.K28C143.rawData := by simp [Elkies28.K28C143.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum164 ∈ Elkies28.K28C143.rawData := by simp [Elkies28.K28C143.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q028.datum162 (mem143 Elkies28.K28Q028.datum162 hm0) ⟨28779, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum163 (mem143 Elkies28.K28Q028.datum163 hm1) ⟨28780, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum164 (mem143 Elkies28.K28Q028.datum164 hm2) ⟨28781, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138443

namespace Row138444
local instance : Fact (Nat.Prime 335249) := ⟨Elkies28.K28Q028.datum169.prime⟩
noncomputable def split : SplitData 335249 where
  t0 := Elkies28.K28Q028.datum169.translatedRoot
  t1 := Elkies28.K28Q028.datum170.translatedRoot
  t2 := Elkies28.K28Q028.datum171.translatedRoot
  exponent := Elkies28.K28Q028.datum169.exponent
  root0 := Elkies28.K28Q028.datum169.root
  root1 := Elkies28.K28Q028.datum170.root
  root2 := Elkies28.K28Q028.datum171.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138444)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28786, by decide⟩ ⟨28787, by decide⟩ ⟨28788, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138444) = [(28786, 2), (28787, 2), (28788, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum169 ∈ Elkies28.K28C143.rawData := by simp [Elkies28.K28C143.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum170 ∈ Elkies28.K28C143.rawData := by simp [Elkies28.K28C143.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum171 ∈ Elkies28.K28C143.rawData := by simp [Elkies28.K28C143.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q028.datum169 (mem143 Elkies28.K28Q028.datum169 hm0) ⟨28786, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum170 (mem143 Elkies28.K28Q028.datum170 hm1) ⟨28787, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum171 (mem143 Elkies28.K28Q028.datum171 hm2) ⟨28788, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138444

namespace Row138445
local instance : Fact (Nat.Prime 335299) := ⟨Elkies28.K28Q028.datum174.prime⟩
noncomputable def split : SplitData 335299 where
  t0 := Elkies28.K28Q028.datum174.translatedRoot
  t1 := Elkies28.K28Q028.datum175.translatedRoot
  t2 := Elkies28.K28Q028.datum176.translatedRoot
  exponent := Elkies28.K28Q028.datum174.exponent
  root0 := Elkies28.K28Q028.datum174.root
  root1 := Elkies28.K28Q028.datum175.root
  root2 := Elkies28.K28Q028.datum176.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138445)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28791, by decide⟩ ⟨28792, by decide⟩ ⟨28793, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138445) = [(28791, 2), (28792, 2), (28793, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum174 ∈ Elkies28.K28C143.rawData := by simp [Elkies28.K28C143.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum175 ∈ Elkies28.K28C143.rawData := by simp [Elkies28.K28C143.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum176 ∈ Elkies28.K28C143.rawData := by simp [Elkies28.K28C143.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q028.datum174 (mem143 Elkies28.K28Q028.datum174 hm0) ⟨28791, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum175 (mem143 Elkies28.K28Q028.datum175 hm1) ⟨28792, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum176 (mem143 Elkies28.K28Q028.datum176 hm2) ⟨28793, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138445

namespace Row138446
local instance : Fact (Nat.Prime 335381) := ⟨Elkies28.K28Q028.datum178.prime⟩
noncomputable def split : SplitData 335381 where
  t0 := Elkies28.K28Q028.datum178.translatedRoot
  t1 := Elkies28.K28Q028.datum179.translatedRoot
  t2 := Elkies28.K28Q028.datum180.translatedRoot
  exponent := Elkies28.K28Q028.datum178.exponent
  root0 := Elkies28.K28Q028.datum178.root
  root1 := Elkies28.K28Q028.datum179.root
  root2 := Elkies28.K28Q028.datum180.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138446)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28795, by decide⟩ ⟨28796, by decide⟩ ⟨28797, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138446) = [(28795, 2), (28796, 2), (28797, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum178 ∈ Elkies28.K28C143.rawData := by simp [Elkies28.K28C143.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum179 ∈ Elkies28.K28C143.rawData := by simp [Elkies28.K28C143.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum180 ∈ Elkies28.K28C143.rawData := by simp [Elkies28.K28C143.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q028.datum178 (mem143 Elkies28.K28Q028.datum178 hm0) ⟨28795, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum179 (mem143 Elkies28.K28Q028.datum179 hm1) ⟨28796, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum180 (mem143 Elkies28.K28Q028.datum180 hm2) ⟨28797, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138446

namespace Row138447
local instance : Fact (Nat.Prime 335411) := ⟨Elkies28.K28Q028.datum181.prime⟩
noncomputable def split : SplitData 335411 where
  t0 := Elkies28.K28Q028.datum181.translatedRoot
  t1 := Elkies28.K28Q028.datum182.translatedRoot
  t2 := Elkies28.K28Q028.datum183.translatedRoot
  exponent := Elkies28.K28Q028.datum181.exponent
  root0 := Elkies28.K28Q028.datum181.root
  root1 := Elkies28.K28Q028.datum182.root
  root2 := Elkies28.K28Q028.datum183.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138447)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28798, by decide⟩ ⟨28799, by decide⟩ ⟨28800, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138447) = [(28798, 2), (28799, 2), (28800, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum181 ∈ Elkies28.K28C143.rawData := by simp [Elkies28.K28C143.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum182 ∈ Elkies28.K28C143.rawData := by simp [Elkies28.K28C143.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum183 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q028.datum181 (mem143 Elkies28.K28Q028.datum181 hm0) ⟨28798, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum182 (mem143 Elkies28.K28Q028.datum182 hm1) ⟨28799, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum183 (mem144 Elkies28.K28Q028.datum183 hm2) ⟨28800, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138447

def part000 : List (Fin 149155) := [rowFin 138348, rowFin 138349, rowFin 138350, rowFin 138351, rowFin 138352, rowFin 138353, rowFin 138354, rowFin 138355, rowFin 138356, rowFin 138357]

def part001 : List (Fin 149155) := [rowFin 138358, rowFin 138359, rowFin 138360, rowFin 138361, rowFin 138362, rowFin 138363, rowFin 138364, rowFin 138365, rowFin 138366, rowFin 138367]

def part002 : List (Fin 149155) := [rowFin 138368, rowFin 138369, rowFin 138370, rowFin 138371, rowFin 138372, rowFin 138373, rowFin 138374, rowFin 138375, rowFin 138376, rowFin 138377]

def part003 : List (Fin 149155) := [rowFin 138378, rowFin 138379, rowFin 138380, rowFin 138381, rowFin 138382, rowFin 138383, rowFin 138384, rowFin 138385, rowFin 138386, rowFin 138387]

def part004 : List (Fin 149155) := [rowFin 138388, rowFin 138389, rowFin 138390, rowFin 138391, rowFin 138392, rowFin 138393, rowFin 138394, rowFin 138395, rowFin 138396, rowFin 138397]

def part005 : List (Fin 149155) := [rowFin 138398, rowFin 138399, rowFin 138400, rowFin 138401, rowFin 138402, rowFin 138403, rowFin 138404, rowFin 138405, rowFin 138406, rowFin 138407]

def part006 : List (Fin 149155) := [rowFin 138408, rowFin 138409, rowFin 138410, rowFin 138411, rowFin 138412, rowFin 138413, rowFin 138414, rowFin 138415, rowFin 138416, rowFin 138417]

def part007 : List (Fin 149155) := [rowFin 138418, rowFin 138419, rowFin 138420, rowFin 138421, rowFin 138422, rowFin 138423, rowFin 138424, rowFin 138425, rowFin 138426, rowFin 138427]

def part008 : List (Fin 149155) := [rowFin 138428, rowFin 138429, rowFin 138430, rowFin 138431, rowFin 138432, rowFin 138433, rowFin 138434, rowFin 138435, rowFin 138436, rowFin 138437]

def part009 : List (Fin 149155) := [rowFin 138438, rowFin 138439, rowFin 138440, rowFin 138441, rowFin 138442, rowFin 138443, rowFin 138444, rowFin 138445, rowFin 138446, rowFin 138447]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138348.done (And.intro Row138349.done (And.intro Row138350.done (And.intro Row138351.done (And.intro Row138352.done (And.intro Row138353.done (And.intro Row138354.done (And.intro Row138355.done (And.intro Row138356.done (Row138357.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138358.done (And.intro Row138359.done (And.intro Row138360.done (And.intro Row138361.done (And.intro Row138362.done (And.intro Row138363.done (And.intro Row138364.done (And.intro Row138365.done (And.intro Row138366.done (Row138367.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138368.done (And.intro Row138369.done (And.intro Row138370.done (And.intro Row138371.done (And.intro Row138372.done (And.intro Row138373.done (And.intro Row138374.done (And.intro Row138375.done (And.intro Row138376.done (Row138377.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138378.done (And.intro Row138379.done (And.intro Row138380.done (And.intro Row138381.done (And.intro Row138382.done (And.intro Row138383.done (And.intro Row138384.done (And.intro Row138385.done (And.intro Row138386.done (Row138387.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138388.done (And.intro Row138389.done (And.intro Row138390.done (And.intro Row138391.done (And.intro Row138392.done (And.intro Row138393.done (And.intro Row138394.done (And.intro Row138395.done (And.intro Row138396.done (Row138397.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138398.done (And.intro Row138399.done (And.intro Row138400.done (And.intro Row138401.done (And.intro Row138402.done (And.intro Row138403.done (And.intro Row138404.done (And.intro Row138405.done (And.intro Row138406.done (Row138407.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138408.done (And.intro Row138409.done (And.intro Row138410.done (And.intro Row138411.done (And.intro Row138412.done (And.intro Row138413.done (And.intro Row138414.done (And.intro Row138415.done (And.intro Row138416.done (Row138417.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138418.done (And.intro Row138419.done (And.intro Row138420.done (And.intro Row138421.done (And.intro Row138422.done (And.intro Row138423.done (And.intro Row138424.done (And.intro Row138425.done (And.intro Row138426.done (Row138427.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138428.done (And.intro Row138429.done (And.intro Row138430.done (And.intro Row138431.done (And.intro Row138432.done (And.intro Row138433.done (And.intro Row138434.done (And.intro Row138435.done (And.intro Row138436.done (Row138437.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138438.done (And.intro Row138439.done (And.intro Row138440.done (And.intro Row138441.done (And.intro Row138442.done (And.intro Row138443.done (And.intro Row138444.done (And.intro Row138445.done (And.intro Row138446.done (Row138447.done)))))))))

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
end Elkies28.ScalarShards.G048
