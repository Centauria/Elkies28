import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Z000
import roots.K28Z001

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G081
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem239 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C239.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N003.rawData,
    Elkies28.K28T00N029.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr h))))))))))))

private lemma mem240 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C240.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N003.rawData,
    Elkies28.K28T00N030.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))))))))))))))

private lemma mem241 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C241.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N003.rawData,
    Elkies28.K28T00N030.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))

private lemma mem242 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C242.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N003.rawData,
    Elkies28.K28T00N030.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))

namespace Row141648
local instance : Fact (Nat.Prime 583801) := ⟨Elkies28.K28Z000.datum429.prime⟩
noncomputable def split : SplitData 583801 where
  t0 := Elkies28.K28Z000.datum429.translatedRoot
  t1 := Elkies28.K28Z000.datum430.translatedRoot
  t2 := Elkies28.K28Z000.datum431.translatedRoot
  exponent := Elkies28.K28Z000.datum429.exponent
  root0 := Elkies28.K28Z000.datum429.root
  root1 := Elkies28.K28Z000.datum430.root
  root2 := Elkies28.K28Z000.datum431.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141648)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47846, by decide⟩ ⟨47847, by decide⟩ ⟨47848, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141648) = [(47846, 2), (47847, 2), (47848, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum429 ∈ Elkies28.K28C239.rawData := by simp [Elkies28.K28C239.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum430 ∈ Elkies28.K28C239.rawData := by simp [Elkies28.K28C239.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum431 ∈ Elkies28.K28C239.rawData := by simp [Elkies28.K28C239.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum429 (mem239 Elkies28.K28Z000.datum429 hm0) ⟨47846, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum430 (mem239 Elkies28.K28Z000.datum430 hm1) ⟨47847, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum431 (mem239 Elkies28.K28Z000.datum431 hm2) ⟨47848, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141648

namespace Row141649
local instance : Fact (Nat.Prime 583969) := ⟨Elkies28.K28Z000.datum437.prime⟩
noncomputable def split : SplitData 583969 where
  t0 := Elkies28.K28Z000.datum437.translatedRoot
  t1 := Elkies28.K28Z000.datum438.translatedRoot
  t2 := Elkies28.K28Z000.datum439.translatedRoot
  exponent := Elkies28.K28Z000.datum437.exponent
  root0 := Elkies28.K28Z000.datum437.root
  root1 := Elkies28.K28Z000.datum438.root
  root2 := Elkies28.K28Z000.datum439.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141649)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47854, by decide⟩ ⟨47855, by decide⟩ ⟨47856, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141649) = [(47854, 2), (47855, 2), (47856, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum437 ∈ Elkies28.K28C239.rawData := by simp [Elkies28.K28C239.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum438 ∈ Elkies28.K28C239.rawData := by simp [Elkies28.K28C239.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum439 ∈ Elkies28.K28C239.rawData := by simp [Elkies28.K28C239.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum437 (mem239 Elkies28.K28Z000.datum437 hm0) ⟨47854, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum438 (mem239 Elkies28.K28Z000.datum438 hm1) ⟨47855, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum439 (mem239 Elkies28.K28Z000.datum439 hm2) ⟨47856, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141649

namespace Row141650
local instance : Fact (Nat.Prime 583981) := ⟨Elkies28.K28Z000.datum440.prime⟩
noncomputable def split : SplitData 583981 where
  t0 := Elkies28.K28Z000.datum440.translatedRoot
  t1 := Elkies28.K28Z000.datum441.translatedRoot
  t2 := Elkies28.K28Z000.datum442.translatedRoot
  exponent := Elkies28.K28Z000.datum440.exponent
  root0 := Elkies28.K28Z000.datum440.root
  root1 := Elkies28.K28Z000.datum441.root
  root2 := Elkies28.K28Z000.datum442.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141650)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47857, by decide⟩ ⟨47858, by decide⟩ ⟨47859, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141650) = [(47857, 2), (47858, 2), (47859, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum440 ∈ Elkies28.K28C239.rawData := by simp [Elkies28.K28C239.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum441 ∈ Elkies28.K28C239.rawData := by simp [Elkies28.K28C239.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum442 ∈ Elkies28.K28C239.rawData := by simp [Elkies28.K28C239.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum440 (mem239 Elkies28.K28Z000.datum440 hm0) ⟨47857, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum441 (mem239 Elkies28.K28Z000.datum441 hm1) ⟨47858, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum442 (mem239 Elkies28.K28Z000.datum442 hm2) ⟨47859, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141650

namespace Row141651
local instance : Fact (Nat.Prime 584303) := ⟨Elkies28.K28Z000.datum456.prime⟩
noncomputable def split : SplitData 584303 where
  t0 := Elkies28.K28Z000.datum456.translatedRoot
  t1 := Elkies28.K28Z000.datum457.translatedRoot
  t2 := Elkies28.K28Z000.datum458.translatedRoot
  exponent := Elkies28.K28Z000.datum456.exponent
  root0 := Elkies28.K28Z000.datum456.root
  root1 := Elkies28.K28Z000.datum457.root
  root2 := Elkies28.K28Z000.datum458.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141651)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47873, by decide⟩ ⟨47874, by decide⟩ ⟨47875, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141651) = [(47873, 2), (47874, 2), (47875, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum456 ∈ Elkies28.K28C239.rawData := by simp [Elkies28.K28C239.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum457 ∈ Elkies28.K28C239.rawData := by simp [Elkies28.K28C239.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum458 ∈ Elkies28.K28C239.rawData := by simp [Elkies28.K28C239.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum456 (mem239 Elkies28.K28Z000.datum456 hm0) ⟨47873, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum457 (mem239 Elkies28.K28Z000.datum457 hm1) ⟨47874, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum458 (mem239 Elkies28.K28Z000.datum458 hm2) ⟨47875, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141651

namespace Row141652
local instance : Fact (Nat.Prime 584357) := ⟨Elkies28.K28Z000.datum460.prime⟩
noncomputable def split : SplitData 584357 where
  t0 := Elkies28.K28Z000.datum460.translatedRoot
  t1 := Elkies28.K28Z000.datum461.translatedRoot
  t2 := Elkies28.K28Z000.datum462.translatedRoot
  exponent := Elkies28.K28Z000.datum460.exponent
  root0 := Elkies28.K28Z000.datum460.root
  root1 := Elkies28.K28Z000.datum461.root
  root2 := Elkies28.K28Z000.datum462.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141652)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47877, by decide⟩ ⟨47878, by decide⟩ ⟨47879, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141652) = [(47877, 2), (47878, 2), (47879, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum460 ∈ Elkies28.K28C239.rawData := by simp [Elkies28.K28C239.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum461 ∈ Elkies28.K28C239.rawData := by simp [Elkies28.K28C239.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum462 ∈ Elkies28.K28C239.rawData := by simp [Elkies28.K28C239.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum460 (mem239 Elkies28.K28Z000.datum460 hm0) ⟨47877, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum461 (mem239 Elkies28.K28Z000.datum461 hm1) ⟨47878, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum462 (mem239 Elkies28.K28Z000.datum462 hm2) ⟨47879, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141652

namespace Row141653
local instance : Fact (Nat.Prime 584557) := ⟨Elkies28.K28Z000.datum473.prime⟩
noncomputable def split : SplitData 584557 where
  t0 := Elkies28.K28Z000.datum473.translatedRoot
  t1 := Elkies28.K28Z000.datum474.translatedRoot
  t2 := Elkies28.K28Z000.datum475.translatedRoot
  exponent := Elkies28.K28Z000.datum473.exponent
  root0 := Elkies28.K28Z000.datum473.root
  root1 := Elkies28.K28Z000.datum474.root
  root2 := Elkies28.K28Z000.datum475.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141653)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47890, by decide⟩ ⟨47891, by decide⟩ ⟨47892, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141653) = [(47890, 2), (47891, 2), (47892, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum473 ∈ Elkies28.K28C239.rawData := by simp [Elkies28.K28C239.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum474 ∈ Elkies28.K28C239.rawData := by simp [Elkies28.K28C239.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum475 ∈ Elkies28.K28C239.rawData := by simp [Elkies28.K28C239.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum473 (mem239 Elkies28.K28Z000.datum473 hm0) ⟨47890, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum474 (mem239 Elkies28.K28Z000.datum474 hm1) ⟨47891, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum475 (mem239 Elkies28.K28Z000.datum475 hm2) ⟨47892, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141653

namespace Row141654
local instance : Fact (Nat.Prime 584561) := ⟨Elkies28.K28Z000.datum476.prime⟩
noncomputable def split : SplitData 584561 where
  t0 := Elkies28.K28Z000.datum476.translatedRoot
  t1 := Elkies28.K28Z000.datum477.translatedRoot
  t2 := Elkies28.K28Z000.datum478.translatedRoot
  exponent := Elkies28.K28Z000.datum476.exponent
  root0 := Elkies28.K28Z000.datum476.root
  root1 := Elkies28.K28Z000.datum477.root
  root2 := Elkies28.K28Z000.datum478.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141654)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47893, by decide⟩ ⟨47894, by decide⟩ ⟨47895, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141654) = [(47893, 2), (47894, 2), (47895, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum476 ∈ Elkies28.K28C239.rawData := by simp [Elkies28.K28C239.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum477 ∈ Elkies28.K28C239.rawData := by simp [Elkies28.K28C239.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum478 ∈ Elkies28.K28C239.rawData := by simp [Elkies28.K28C239.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum476 (mem239 Elkies28.K28Z000.datum476 hm0) ⟨47893, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum477 (mem239 Elkies28.K28Z000.datum477 hm1) ⟨47894, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum478 (mem239 Elkies28.K28Z000.datum478 hm2) ⟨47895, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141654

namespace Row141655
local instance : Fact (Nat.Prime 584587) := ⟨Elkies28.K28Z000.datum479.prime⟩
noncomputable def split : SplitData 584587 where
  t0 := Elkies28.K28Z000.datum479.translatedRoot
  t1 := Elkies28.K28Z000.datum480.translatedRoot
  t2 := Elkies28.K28Z000.datum481.translatedRoot
  exponent := Elkies28.K28Z000.datum479.exponent
  root0 := Elkies28.K28Z000.datum479.root
  root1 := Elkies28.K28Z000.datum480.root
  root2 := Elkies28.K28Z000.datum481.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141655)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47896, by decide⟩ ⟨47897, by decide⟩ ⟨47898, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141655) = [(47896, 2), (47897, 2), (47898, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum479 ∈ Elkies28.K28C239.rawData := by simp [Elkies28.K28C239.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum480 ∈ Elkies28.K28C239.rawData := by simp [Elkies28.K28C239.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum481 ∈ Elkies28.K28C239.rawData := by simp [Elkies28.K28C239.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum479 (mem239 Elkies28.K28Z000.datum479 hm0) ⟨47896, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum480 (mem239 Elkies28.K28Z000.datum480 hm1) ⟨47897, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum481 (mem239 Elkies28.K28Z000.datum481 hm2) ⟨47898, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141655

namespace Row141656
local instance : Fact (Nat.Prime 584777) := ⟨Elkies28.K28Z000.datum492.prime⟩
noncomputable def split : SplitData 584777 where
  t0 := Elkies28.K28Z000.datum492.translatedRoot
  t1 := Elkies28.K28Z000.datum493.translatedRoot
  t2 := Elkies28.K28Z000.datum494.translatedRoot
  exponent := Elkies28.K28Z000.datum492.exponent
  root0 := Elkies28.K28Z000.datum492.root
  root1 := Elkies28.K28Z000.datum493.root
  root2 := Elkies28.K28Z000.datum494.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141656)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47909, by decide⟩ ⟨47910, by decide⟩ ⟨47911, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141656) = [(47909, 2), (47910, 2), (47911, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum492 ∈ Elkies28.K28C239.rawData := by simp [Elkies28.K28C239.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum493 ∈ Elkies28.K28C239.rawData := by simp [Elkies28.K28C239.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum494 ∈ Elkies28.K28C239.rawData := by simp [Elkies28.K28C239.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum492 (mem239 Elkies28.K28Z000.datum492 hm0) ⟨47909, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum493 (mem239 Elkies28.K28Z000.datum493 hm1) ⟨47910, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum494 (mem239 Elkies28.K28Z000.datum494 hm2) ⟨47911, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141656

namespace Row141657
local instance : Fact (Nat.Prime 584863) := ⟨Elkies28.K28Z000.datum499.prime⟩
noncomputable def split : SplitData 584863 where
  t0 := Elkies28.K28Z000.datum499.translatedRoot
  t1 := Elkies28.K28Z000.datum500.translatedRoot
  t2 := Elkies28.K28Z000.datum501.translatedRoot
  exponent := Elkies28.K28Z000.datum499.exponent
  root0 := Elkies28.K28Z000.datum499.root
  root1 := Elkies28.K28Z000.datum500.root
  root2 := Elkies28.K28Z000.datum501.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141657)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47916, by decide⟩ ⟨47917, by decide⟩ ⟨47918, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141657) = [(47916, 2), (47917, 2), (47918, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum499 ∈ Elkies28.K28C239.rawData := by simp [Elkies28.K28C239.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum500 ∈ Elkies28.K28C239.rawData := by simp [Elkies28.K28C239.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum501 ∈ Elkies28.K28C239.rawData := by simp [Elkies28.K28C239.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum499 (mem239 Elkies28.K28Z000.datum499 hm0) ⟨47916, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum500 (mem239 Elkies28.K28Z000.datum500 hm1) ⟨47917, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum501 (mem239 Elkies28.K28Z000.datum501 hm2) ⟨47918, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141657

namespace Row141658
local instance : Fact (Nat.Prime 584951) := ⟨Elkies28.K28Z000.datum507.prime⟩
noncomputable def split : SplitData 584951 where
  t0 := Elkies28.K28Z000.datum507.translatedRoot
  t1 := Elkies28.K28Z000.datum508.translatedRoot
  t2 := Elkies28.K28Z000.datum509.translatedRoot
  exponent := Elkies28.K28Z000.datum507.exponent
  root0 := Elkies28.K28Z000.datum507.root
  root1 := Elkies28.K28Z000.datum508.root
  root2 := Elkies28.K28Z000.datum509.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141658)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47924, by decide⟩ ⟨47925, by decide⟩ ⟨47926, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141658) = [(47924, 2), (47925, 2), (47926, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum507 ∈ Elkies28.K28C239.rawData := by simp [Elkies28.K28C239.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum508 ∈ Elkies28.K28C239.rawData := by simp [Elkies28.K28C239.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum509 ∈ Elkies28.K28C239.rawData := by simp [Elkies28.K28C239.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum507 (mem239 Elkies28.K28Z000.datum507 hm0) ⟨47924, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum508 (mem239 Elkies28.K28Z000.datum508 hm1) ⟨47925, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum509 (mem239 Elkies28.K28Z000.datum509 hm2) ⟨47926, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141658

namespace Row141659
local instance : Fact (Nat.Prime 585049) := ⟨Elkies28.K28Z000.datum516.prime⟩
noncomputable def split : SplitData 585049 where
  t0 := Elkies28.K28Z000.datum516.translatedRoot
  t1 := Elkies28.K28Z000.datum517.translatedRoot
  t2 := Elkies28.K28Z000.datum518.translatedRoot
  exponent := Elkies28.K28Z000.datum516.exponent
  root0 := Elkies28.K28Z000.datum516.root
  root1 := Elkies28.K28Z000.datum517.root
  root2 := Elkies28.K28Z000.datum518.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141659)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47933, by decide⟩ ⟨47934, by decide⟩ ⟨47935, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141659) = [(47933, 2), (47934, 2), (47935, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum516 ∈ Elkies28.K28C239.rawData := by simp [Elkies28.K28C239.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum517 ∈ Elkies28.K28C239.rawData := by simp [Elkies28.K28C239.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum518 ∈ Elkies28.K28C239.rawData := by simp [Elkies28.K28C239.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum516 (mem239 Elkies28.K28Z000.datum516 hm0) ⟨47933, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum517 (mem239 Elkies28.K28Z000.datum517 hm1) ⟨47934, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum518 (mem239 Elkies28.K28Z000.datum518 hm2) ⟨47935, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141659

namespace Row141660
local instance : Fact (Nat.Prime 585107) := ⟨Elkies28.K28Z000.datum522.prime⟩
noncomputable def split : SplitData 585107 where
  t0 := Elkies28.K28Z000.datum522.translatedRoot
  t1 := Elkies28.K28Z000.datum523.translatedRoot
  t2 := Elkies28.K28Z000.datum524.translatedRoot
  exponent := Elkies28.K28Z000.datum522.exponent
  root0 := Elkies28.K28Z000.datum522.root
  root1 := Elkies28.K28Z000.datum523.root
  root2 := Elkies28.K28Z000.datum524.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141660)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47939, by decide⟩ ⟨47940, by decide⟩ ⟨47941, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141660) = [(47939, 2), (47940, 2), (47941, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum522 ∈ Elkies28.K28C239.rawData := by simp [Elkies28.K28C239.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum523 ∈ Elkies28.K28C239.rawData := by simp [Elkies28.K28C239.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum524 ∈ Elkies28.K28C239.rawData := by simp [Elkies28.K28C239.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum522 (mem239 Elkies28.K28Z000.datum522 hm0) ⟨47939, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum523 (mem239 Elkies28.K28Z000.datum523 hm1) ⟨47940, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum524 (mem239 Elkies28.K28Z000.datum524 hm2) ⟨47941, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141660

namespace Row141661
local instance : Fact (Nat.Prime 585289) := ⟨Elkies28.K28Z000.datum531.prime⟩
noncomputable def split : SplitData 585289 where
  t0 := Elkies28.K28Z000.datum531.translatedRoot
  t1 := Elkies28.K28Z000.datum532.translatedRoot
  t2 := Elkies28.K28Z000.datum533.translatedRoot
  exponent := Elkies28.K28Z000.datum531.exponent
  root0 := Elkies28.K28Z000.datum531.root
  root1 := Elkies28.K28Z000.datum532.root
  root2 := Elkies28.K28Z000.datum533.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141661)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47948, by decide⟩ ⟨47949, by decide⟩ ⟨47950, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141661) = [(47948, 2), (47949, 2), (47950, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum531 ∈ Elkies28.K28C239.rawData := by simp [Elkies28.K28C239.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum532 ∈ Elkies28.K28C239.rawData := by simp [Elkies28.K28C239.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum533 ∈ Elkies28.K28C239.rawData := by simp [Elkies28.K28C239.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum531 (mem239 Elkies28.K28Z000.datum531 hm0) ⟨47948, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum532 (mem239 Elkies28.K28Z000.datum532 hm1) ⟨47949, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum533 (mem239 Elkies28.K28Z000.datum533 hm2) ⟨47950, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141661

namespace Row141662
local instance : Fact (Nat.Prime 585493) := ⟨Elkies28.K28Z000.datum542.prime⟩
noncomputable def split : SplitData 585493 where
  t0 := Elkies28.K28Z000.datum542.translatedRoot
  t1 := Elkies28.K28Z000.datum543.translatedRoot
  t2 := Elkies28.K28Z000.datum544.translatedRoot
  exponent := Elkies28.K28Z000.datum542.exponent
  root0 := Elkies28.K28Z000.datum542.root
  root1 := Elkies28.K28Z000.datum543.root
  root2 := Elkies28.K28Z000.datum544.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141662)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47959, by decide⟩ ⟨47960, by decide⟩ ⟨47961, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141662) = [(47959, 2), (47960, 2), (47961, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum542 ∈ Elkies28.K28C239.rawData := by simp [Elkies28.K28C239.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum543 ∈ Elkies28.K28C239.rawData := by simp [Elkies28.K28C239.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum544 ∈ Elkies28.K28C239.rawData := by simp [Elkies28.K28C239.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum542 (mem239 Elkies28.K28Z000.datum542 hm0) ⟨47959, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum543 (mem239 Elkies28.K28Z000.datum543 hm1) ⟨47960, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum544 (mem239 Elkies28.K28Z000.datum544 hm2) ⟨47961, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141662

namespace Row141663
local instance : Fact (Nat.Prime 585601) := ⟨Elkies28.K28Z000.datum550.prime⟩
noncomputable def split : SplitData 585601 where
  t0 := Elkies28.K28Z000.datum550.translatedRoot
  t1 := Elkies28.K28Z000.datum551.translatedRoot
  t2 := Elkies28.K28Z000.datum552.translatedRoot
  exponent := Elkies28.K28Z000.datum550.exponent
  root0 := Elkies28.K28Z000.datum550.root
  root1 := Elkies28.K28Z000.datum551.root
  root2 := Elkies28.K28Z000.datum552.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141663)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47967, by decide⟩ ⟨47968, by decide⟩ ⟨47969, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141663) = [(47967, 2), (47968, 2), (47969, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum550 ∈ Elkies28.K28C239.rawData := by simp [Elkies28.K28C239.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum551 ∈ Elkies28.K28C239.rawData := by simp [Elkies28.K28C239.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum552 ∈ Elkies28.K28C239.rawData := by simp [Elkies28.K28C239.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum550 (mem239 Elkies28.K28Z000.datum550 hm0) ⟨47967, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum551 (mem239 Elkies28.K28Z000.datum551 hm1) ⟨47968, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum552 (mem239 Elkies28.K28Z000.datum552 hm2) ⟨47969, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141663

namespace Row141664
local instance : Fact (Nat.Prime 585727) := ⟨Elkies28.K28Z000.datum556.prime⟩
noncomputable def split : SplitData 585727 where
  t0 := Elkies28.K28Z000.datum556.translatedRoot
  t1 := Elkies28.K28Z000.datum557.translatedRoot
  t2 := Elkies28.K28Z000.datum558.translatedRoot
  exponent := Elkies28.K28Z000.datum556.exponent
  root0 := Elkies28.K28Z000.datum556.root
  root1 := Elkies28.K28Z000.datum557.root
  root2 := Elkies28.K28Z000.datum558.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141664)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47973, by decide⟩ ⟨47974, by decide⟩ ⟨47975, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141664) = [(47973, 2), (47974, 2), (47975, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum556 ∈ Elkies28.K28C239.rawData := by simp [Elkies28.K28C239.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum557 ∈ Elkies28.K28C239.rawData := by simp [Elkies28.K28C239.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum558 ∈ Elkies28.K28C239.rawData := by simp [Elkies28.K28C239.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum556 (mem239 Elkies28.K28Z000.datum556 hm0) ⟨47973, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum557 (mem239 Elkies28.K28Z000.datum557 hm1) ⟨47974, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum558 (mem239 Elkies28.K28Z000.datum558 hm2) ⟨47975, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141664

namespace Row141665
local instance : Fact (Nat.Prime 585733) := ⟨Elkies28.K28Z000.datum559.prime⟩
noncomputable def split : SplitData 585733 where
  t0 := Elkies28.K28Z000.datum559.translatedRoot
  t1 := Elkies28.K28Z000.datum560.translatedRoot
  t2 := Elkies28.K28Z000.datum561.translatedRoot
  exponent := Elkies28.K28Z000.datum559.exponent
  root0 := Elkies28.K28Z000.datum559.root
  root1 := Elkies28.K28Z000.datum560.root
  root2 := Elkies28.K28Z000.datum561.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141665)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47976, by decide⟩ ⟨47977, by decide⟩ ⟨47978, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141665) = [(47976, 2), (47977, 2), (47978, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum559 ∈ Elkies28.K28C239.rawData := by simp [Elkies28.K28C239.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum560 ∈ Elkies28.K28C239.rawData := by simp [Elkies28.K28C239.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum561 ∈ Elkies28.K28C239.rawData := by simp [Elkies28.K28C239.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum559 (mem239 Elkies28.K28Z000.datum559 hm0) ⟨47976, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum560 (mem239 Elkies28.K28Z000.datum560 hm1) ⟨47977, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum561 (mem239 Elkies28.K28Z000.datum561 hm2) ⟨47978, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141665

namespace Row141666
local instance : Fact (Nat.Prime 585799) := ⟨Elkies28.K28Z000.datum565.prime⟩
noncomputable def split : SplitData 585799 where
  t0 := Elkies28.K28Z000.datum565.translatedRoot
  t1 := Elkies28.K28Z000.datum566.translatedRoot
  t2 := Elkies28.K28Z000.datum567.translatedRoot
  exponent := Elkies28.K28Z000.datum565.exponent
  root0 := Elkies28.K28Z000.datum565.root
  root1 := Elkies28.K28Z000.datum566.root
  root2 := Elkies28.K28Z000.datum567.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141666)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47982, by decide⟩ ⟨47983, by decide⟩ ⟨47984, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141666) = [(47982, 2), (47983, 2), (47984, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum565 ∈ Elkies28.K28C239.rawData := by simp [Elkies28.K28C239.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum566 ∈ Elkies28.K28C239.rawData := by simp [Elkies28.K28C239.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum567 ∈ Elkies28.K28C239.rawData := by simp [Elkies28.K28C239.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum565 (mem239 Elkies28.K28Z000.datum565 hm0) ⟨47982, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum566 (mem239 Elkies28.K28Z000.datum566 hm1) ⟨47983, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum567 (mem239 Elkies28.K28Z000.datum567 hm2) ⟨47984, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141666

namespace Row141667
local instance : Fact (Nat.Prime 585913) := ⟨Elkies28.K28Z000.datum576.prime⟩
noncomputable def split : SplitData 585913 where
  t0 := Elkies28.K28Z000.datum576.translatedRoot
  t1 := Elkies28.K28Z000.datum577.translatedRoot
  t2 := Elkies28.K28Z000.datum578.translatedRoot
  exponent := Elkies28.K28Z000.datum576.exponent
  root0 := Elkies28.K28Z000.datum576.root
  root1 := Elkies28.K28Z000.datum577.root
  root2 := Elkies28.K28Z000.datum578.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141667)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47993, by decide⟩ ⟨47994, by decide⟩ ⟨47995, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141667) = [(47993, 2), (47994, 2), (47995, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum576 ∈ Elkies28.K28C239.rawData := by simp [Elkies28.K28C239.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum577 ∈ Elkies28.K28C239.rawData := by simp [Elkies28.K28C239.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum578 ∈ Elkies28.K28C239.rawData := by simp [Elkies28.K28C239.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum576 (mem239 Elkies28.K28Z000.datum576 hm0) ⟨47993, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum577 (mem239 Elkies28.K28Z000.datum577 hm1) ⟨47994, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum578 (mem239 Elkies28.K28Z000.datum578 hm2) ⟨47995, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141667

namespace Row141668
local instance : Fact (Nat.Prime 586037) := ⟨Elkies28.K28Z000.datum584.prime⟩
noncomputable def split : SplitData 586037 where
  t0 := Elkies28.K28Z000.datum584.translatedRoot
  t1 := Elkies28.K28Z000.datum585.translatedRoot
  t2 := Elkies28.K28Z000.datum586.translatedRoot
  exponent := Elkies28.K28Z000.datum584.exponent
  root0 := Elkies28.K28Z000.datum584.root
  root1 := Elkies28.K28Z000.datum585.root
  root2 := Elkies28.K28Z000.datum586.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141668)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48001, by decide⟩ ⟨48002, by decide⟩ ⟨48003, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141668) = [(48001, 2), (48002, 2), (48003, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum584 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum585 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum586 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum584 (mem240 Elkies28.K28Z000.datum584 hm0) ⟨48001, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum585 (mem240 Elkies28.K28Z000.datum585 hm1) ⟨48002, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum586 (mem240 Elkies28.K28Z000.datum586 hm2) ⟨48003, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141668

namespace Row141669
local instance : Fact (Nat.Prime 586087) := ⟨Elkies28.K28Z000.datum590.prime⟩
noncomputable def split : SplitData 586087 where
  t0 := Elkies28.K28Z000.datum590.translatedRoot
  t1 := Elkies28.K28Z000.datum591.translatedRoot
  t2 := Elkies28.K28Z000.datum592.translatedRoot
  exponent := Elkies28.K28Z000.datum590.exponent
  root0 := Elkies28.K28Z000.datum590.root
  root1 := Elkies28.K28Z000.datum591.root
  root2 := Elkies28.K28Z000.datum592.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141669)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48007, by decide⟩ ⟨48008, by decide⟩ ⟨48009, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141669) = [(48007, 2), (48008, 2), (48009, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum590 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum591 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum592 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum590 (mem240 Elkies28.K28Z000.datum590 hm0) ⟨48007, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum591 (mem240 Elkies28.K28Z000.datum591 hm1) ⟨48008, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum592 (mem240 Elkies28.K28Z000.datum592 hm2) ⟨48009, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141669

namespace Row141670
local instance : Fact (Nat.Prime 586213) := ⟨Elkies28.K28Z000.datum599.prime⟩
noncomputable def split : SplitData 586213 where
  t0 := Elkies28.K28Z000.datum599.translatedRoot
  t1 := Elkies28.K28Z000.datum600.translatedRoot
  t2 := Elkies28.K28Z000.datum601.translatedRoot
  exponent := Elkies28.K28Z000.datum599.exponent
  root0 := Elkies28.K28Z000.datum599.root
  root1 := Elkies28.K28Z000.datum600.root
  root2 := Elkies28.K28Z000.datum601.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141670)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48016, by decide⟩ ⟨48017, by decide⟩ ⟨48018, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141670) = [(48016, 2), (48017, 2), (48018, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum599 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum600 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum601 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum599 (mem240 Elkies28.K28Z000.datum599 hm0) ⟨48016, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum600 (mem240 Elkies28.K28Z000.datum600 hm1) ⟨48017, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum601 (mem240 Elkies28.K28Z000.datum601 hm2) ⟨48018, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141670

namespace Row141671
local instance : Fact (Nat.Prime 586277) := ⟨Elkies28.K28Z000.datum604.prime⟩
noncomputable def split : SplitData 586277 where
  t0 := Elkies28.K28Z000.datum604.translatedRoot
  t1 := Elkies28.K28Z000.datum605.translatedRoot
  t2 := Elkies28.K28Z000.datum606.translatedRoot
  exponent := Elkies28.K28Z000.datum604.exponent
  root0 := Elkies28.K28Z000.datum604.root
  root1 := Elkies28.K28Z000.datum605.root
  root2 := Elkies28.K28Z000.datum606.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141671)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48021, by decide⟩ ⟨48022, by decide⟩ ⟨48023, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141671) = [(48021, 2), (48022, 2), (48023, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum604 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum605 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum606 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum604 (mem240 Elkies28.K28Z000.datum604 hm0) ⟨48021, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum605 (mem240 Elkies28.K28Z000.datum605 hm1) ⟨48022, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum606 (mem240 Elkies28.K28Z000.datum606 hm2) ⟨48023, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141671

namespace Row141672
local instance : Fact (Nat.Prime 586361) := ⟨Elkies28.K28Z000.datum610.prime⟩
noncomputable def split : SplitData 586361 where
  t0 := Elkies28.K28Z000.datum610.translatedRoot
  t1 := Elkies28.K28Z000.datum611.translatedRoot
  t2 := Elkies28.K28Z000.datum612.translatedRoot
  exponent := Elkies28.K28Z000.datum610.exponent
  root0 := Elkies28.K28Z000.datum610.root
  root1 := Elkies28.K28Z000.datum611.root
  root2 := Elkies28.K28Z000.datum612.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141672)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48027, by decide⟩ ⟨48028, by decide⟩ ⟨48029, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141672) = [(48027, 2), (48028, 2), (48029, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum610 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum611 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum612 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum610 (mem240 Elkies28.K28Z000.datum610 hm0) ⟨48027, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum611 (mem240 Elkies28.K28Z000.datum611 hm1) ⟨48028, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum612 (mem240 Elkies28.K28Z000.datum612 hm2) ⟨48029, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141672

namespace Row141673
local instance : Fact (Nat.Prime 586567) := ⟨Elkies28.K28Z000.datum623.prime⟩
noncomputable def split : SplitData 586567 where
  t0 := Elkies28.K28Z000.datum623.translatedRoot
  t1 := Elkies28.K28Z000.datum624.translatedRoot
  t2 := Elkies28.K28Z000.datum625.translatedRoot
  exponent := Elkies28.K28Z000.datum623.exponent
  root0 := Elkies28.K28Z000.datum623.root
  root1 := Elkies28.K28Z000.datum624.root
  root2 := Elkies28.K28Z000.datum625.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141673)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48040, by decide⟩ ⟨48041, by decide⟩ ⟨48042, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141673) = [(48040, 2), (48041, 2), (48042, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum623 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum624 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum625 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum623 (mem240 Elkies28.K28Z000.datum623 hm0) ⟨48040, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum624 (mem240 Elkies28.K28Z000.datum624 hm1) ⟨48041, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum625 (mem240 Elkies28.K28Z000.datum625 hm2) ⟨48042, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141673

namespace Row141674
local instance : Fact (Nat.Prime 586577) := ⟨Elkies28.K28Z000.datum626.prime⟩
noncomputable def split : SplitData 586577 where
  t0 := Elkies28.K28Z000.datum626.translatedRoot
  t1 := Elkies28.K28Z000.datum627.translatedRoot
  t2 := Elkies28.K28Z000.datum628.translatedRoot
  exponent := Elkies28.K28Z000.datum626.exponent
  root0 := Elkies28.K28Z000.datum626.root
  root1 := Elkies28.K28Z000.datum627.root
  root2 := Elkies28.K28Z000.datum628.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141674)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48043, by decide⟩ ⟨48044, by decide⟩ ⟨48045, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141674) = [(48043, 2), (48044, 2), (48045, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum626 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum627 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum628 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum626 (mem240 Elkies28.K28Z000.datum626 hm0) ⟨48043, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum627 (mem240 Elkies28.K28Z000.datum627 hm1) ⟨48044, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum628 (mem240 Elkies28.K28Z000.datum628 hm2) ⟨48045, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141674

namespace Row141675
local instance : Fact (Nat.Prime 586603) := ⟨Elkies28.K28Z000.datum630.prime⟩
noncomputable def split : SplitData 586603 where
  t0 := Elkies28.K28Z000.datum630.translatedRoot
  t1 := Elkies28.K28Z000.datum631.translatedRoot
  t2 := Elkies28.K28Z000.datum632.translatedRoot
  exponent := Elkies28.K28Z000.datum630.exponent
  root0 := Elkies28.K28Z000.datum630.root
  root1 := Elkies28.K28Z000.datum631.root
  root2 := Elkies28.K28Z000.datum632.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141675)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48047, by decide⟩ ⟨48048, by decide⟩ ⟨48049, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141675) = [(48047, 2), (48048, 2), (48049, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum630 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum631 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum632 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum630 (mem240 Elkies28.K28Z000.datum630 hm0) ⟨48047, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum631 (mem240 Elkies28.K28Z000.datum631 hm1) ⟨48048, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum632 (mem240 Elkies28.K28Z000.datum632 hm2) ⟨48049, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141675

namespace Row141676
local instance : Fact (Nat.Prime 586627) := ⟨Elkies28.K28Z000.datum634.prime⟩
noncomputable def split : SplitData 586627 where
  t0 := Elkies28.K28Z000.datum634.translatedRoot
  t1 := Elkies28.K28Z000.datum635.translatedRoot
  t2 := Elkies28.K28Z000.datum636.translatedRoot
  exponent := Elkies28.K28Z000.datum634.exponent
  root0 := Elkies28.K28Z000.datum634.root
  root1 := Elkies28.K28Z000.datum635.root
  root2 := Elkies28.K28Z000.datum636.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141676)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48051, by decide⟩ ⟨48052, by decide⟩ ⟨48053, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141676) = [(48051, 2), (48052, 2), (48053, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum634 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum635 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum636 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum634 (mem240 Elkies28.K28Z000.datum634 hm0) ⟨48051, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum635 (mem240 Elkies28.K28Z000.datum635 hm1) ⟨48052, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum636 (mem240 Elkies28.K28Z000.datum636 hm2) ⟨48053, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141676

namespace Row141677
local instance : Fact (Nat.Prime 586667) := ⟨Elkies28.K28Z000.datum638.prime⟩
noncomputable def split : SplitData 586667 where
  t0 := Elkies28.K28Z000.datum638.translatedRoot
  t1 := Elkies28.K28Z000.datum639.translatedRoot
  t2 := Elkies28.K28Z000.datum640.translatedRoot
  exponent := Elkies28.K28Z000.datum638.exponent
  root0 := Elkies28.K28Z000.datum638.root
  root1 := Elkies28.K28Z000.datum639.root
  root2 := Elkies28.K28Z000.datum640.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141677)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48055, by decide⟩ ⟨48056, by decide⟩ ⟨48057, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141677) = [(48055, 2), (48056, 2), (48057, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum638 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum639 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum640 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum638 (mem240 Elkies28.K28Z000.datum638 hm0) ⟨48055, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum639 (mem240 Elkies28.K28Z000.datum639 hm1) ⟨48056, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum640 (mem240 Elkies28.K28Z000.datum640 hm2) ⟨48057, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141677

namespace Row141678
local instance : Fact (Nat.Prime 586679) := ⟨Elkies28.K28Z000.datum641.prime⟩
noncomputable def split : SplitData 586679 where
  t0 := Elkies28.K28Z000.datum641.translatedRoot
  t1 := Elkies28.K28Z000.datum642.translatedRoot
  t2 := Elkies28.K28Z000.datum643.translatedRoot
  exponent := Elkies28.K28Z000.datum641.exponent
  root0 := Elkies28.K28Z000.datum641.root
  root1 := Elkies28.K28Z000.datum642.root
  root2 := Elkies28.K28Z000.datum643.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141678)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48058, by decide⟩ ⟨48059, by decide⟩ ⟨48060, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141678) = [(48058, 2), (48059, 2), (48060, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum641 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum642 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum643 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum641 (mem240 Elkies28.K28Z000.datum641 hm0) ⟨48058, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum642 (mem240 Elkies28.K28Z000.datum642 hm1) ⟨48059, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum643 (mem240 Elkies28.K28Z000.datum643 hm2) ⟨48060, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141678

namespace Row141679
local instance : Fact (Nat.Prime 586819) := ⟨Elkies28.K28Z000.datum649.prime⟩
noncomputable def split : SplitData 586819 where
  t0 := Elkies28.K28Z000.datum649.translatedRoot
  t1 := Elkies28.K28Z000.datum650.translatedRoot
  t2 := Elkies28.K28Z000.datum651.translatedRoot
  exponent := Elkies28.K28Z000.datum649.exponent
  root0 := Elkies28.K28Z000.datum649.root
  root1 := Elkies28.K28Z000.datum650.root
  root2 := Elkies28.K28Z000.datum651.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141679)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48066, by decide⟩ ⟨48067, by decide⟩ ⟨48068, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141679) = [(48066, 2), (48067, 2), (48068, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum649 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum650 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum651 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum649 (mem240 Elkies28.K28Z000.datum649 hm0) ⟨48066, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum650 (mem240 Elkies28.K28Z000.datum650 hm1) ⟨48067, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum651 (mem240 Elkies28.K28Z000.datum651 hm2) ⟨48068, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141679

namespace Row141680
local instance : Fact (Nat.Prime 586871) := ⟨Elkies28.K28Z000.datum652.prime⟩
noncomputable def split : SplitData 586871 where
  t0 := Elkies28.K28Z000.datum652.translatedRoot
  t1 := Elkies28.K28Z000.datum653.translatedRoot
  t2 := Elkies28.K28Z000.datum654.translatedRoot
  exponent := Elkies28.K28Z000.datum652.exponent
  root0 := Elkies28.K28Z000.datum652.root
  root1 := Elkies28.K28Z000.datum653.root
  root2 := Elkies28.K28Z000.datum654.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141680)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48069, by decide⟩ ⟨48070, by decide⟩ ⟨48071, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141680) = [(48069, 2), (48070, 2), (48071, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum652 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum653 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum654 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum652 (mem240 Elkies28.K28Z000.datum652 hm0) ⟨48069, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum653 (mem240 Elkies28.K28Z000.datum653 hm1) ⟨48070, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum654 (mem240 Elkies28.K28Z000.datum654 hm2) ⟨48071, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141680

namespace Row141681
local instance : Fact (Nat.Prime 586981) := ⟨Elkies28.K28Z000.datum662.prime⟩
noncomputable def split : SplitData 586981 where
  t0 := Elkies28.K28Z000.datum662.translatedRoot
  t1 := Elkies28.K28Z000.datum663.translatedRoot
  t2 := Elkies28.K28Z000.datum664.translatedRoot
  exponent := Elkies28.K28Z000.datum662.exponent
  root0 := Elkies28.K28Z000.datum662.root
  root1 := Elkies28.K28Z000.datum663.root
  root2 := Elkies28.K28Z000.datum664.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141681)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48079, by decide⟩ ⟨48080, by decide⟩ ⟨48081, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141681) = [(48079, 2), (48080, 2), (48081, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum662 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum663 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum664 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum662 (mem240 Elkies28.K28Z000.datum662 hm0) ⟨48079, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum663 (mem240 Elkies28.K28Z000.datum663 hm1) ⟨48080, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum664 (mem240 Elkies28.K28Z000.datum664 hm2) ⟨48081, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141681

namespace Row141682
local instance : Fact (Nat.Prime 587051) := ⟨Elkies28.K28Z000.datum667.prime⟩
noncomputable def split : SplitData 587051 where
  t0 := Elkies28.K28Z000.datum667.translatedRoot
  t1 := Elkies28.K28Z000.datum668.translatedRoot
  t2 := Elkies28.K28Z000.datum669.translatedRoot
  exponent := Elkies28.K28Z000.datum667.exponent
  root0 := Elkies28.K28Z000.datum667.root
  root1 := Elkies28.K28Z000.datum668.root
  root2 := Elkies28.K28Z000.datum669.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141682)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48084, by decide⟩ ⟨48085, by decide⟩ ⟨48086, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141682) = [(48084, 2), (48085, 2), (48086, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum667 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum668 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum669 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum667 (mem240 Elkies28.K28Z000.datum667 hm0) ⟨48084, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum668 (mem240 Elkies28.K28Z000.datum668 hm1) ⟨48085, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum669 (mem240 Elkies28.K28Z000.datum669 hm2) ⟨48086, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141682

namespace Row141683
local instance : Fact (Nat.Prime 587173) := ⟨Elkies28.K28Z000.datum679.prime⟩
noncomputable def split : SplitData 587173 where
  t0 := Elkies28.K28Z000.datum679.translatedRoot
  t1 := Elkies28.K28Z000.datum680.translatedRoot
  t2 := Elkies28.K28Z000.datum681.translatedRoot
  exponent := Elkies28.K28Z000.datum679.exponent
  root0 := Elkies28.K28Z000.datum679.root
  root1 := Elkies28.K28Z000.datum680.root
  root2 := Elkies28.K28Z000.datum681.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141683)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48096, by decide⟩ ⟨48097, by decide⟩ ⟨48098, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141683) = [(48096, 2), (48097, 2), (48098, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum679 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum680 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum681 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum679 (mem240 Elkies28.K28Z000.datum679 hm0) ⟨48096, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum680 (mem240 Elkies28.K28Z000.datum680 hm1) ⟨48097, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum681 (mem240 Elkies28.K28Z000.datum681 hm2) ⟨48098, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141683

namespace Row141684
local instance : Fact (Nat.Prime 587263) := ⟨Elkies28.K28Z000.datum684.prime⟩
noncomputable def split : SplitData 587263 where
  t0 := Elkies28.K28Z000.datum684.translatedRoot
  t1 := Elkies28.K28Z000.datum685.translatedRoot
  t2 := Elkies28.K28Z000.datum686.translatedRoot
  exponent := Elkies28.K28Z000.datum684.exponent
  root0 := Elkies28.K28Z000.datum684.root
  root1 := Elkies28.K28Z000.datum685.root
  root2 := Elkies28.K28Z000.datum686.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141684)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48101, by decide⟩ ⟨48102, by decide⟩ ⟨48103, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141684) = [(48101, 2), (48102, 2), (48103, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum684 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum685 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum686 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum684 (mem240 Elkies28.K28Z000.datum684 hm0) ⟨48101, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum685 (mem240 Elkies28.K28Z000.datum685 hm1) ⟨48102, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum686 (mem240 Elkies28.K28Z000.datum686 hm2) ⟨48103, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141684

namespace Row141685
local instance : Fact (Nat.Prime 587467) := ⟨Elkies28.K28Z000.datum695.prime⟩
noncomputable def split : SplitData 587467 where
  t0 := Elkies28.K28Z000.datum695.translatedRoot
  t1 := Elkies28.K28Z000.datum696.translatedRoot
  t2 := Elkies28.K28Z000.datum697.translatedRoot
  exponent := Elkies28.K28Z000.datum695.exponent
  root0 := Elkies28.K28Z000.datum695.root
  root1 := Elkies28.K28Z000.datum696.root
  root2 := Elkies28.K28Z000.datum697.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141685)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48112, by decide⟩ ⟨48113, by decide⟩ ⟨48114, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141685) = [(48112, 2), (48113, 2), (48114, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum695 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum696 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum697 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum695 (mem240 Elkies28.K28Z000.datum695 hm0) ⟨48112, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum696 (mem240 Elkies28.K28Z000.datum696 hm1) ⟨48113, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum697 (mem240 Elkies28.K28Z000.datum697 hm2) ⟨48114, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141685

namespace Row141686
local instance : Fact (Nat.Prime 587599) := ⟨Elkies28.K28Z000.datum702.prime⟩
noncomputable def split : SplitData 587599 where
  t0 := Elkies28.K28Z000.datum702.translatedRoot
  t1 := Elkies28.K28Z000.datum703.translatedRoot
  t2 := Elkies28.K28Z000.datum704.translatedRoot
  exponent := Elkies28.K28Z000.datum702.exponent
  root0 := Elkies28.K28Z000.datum702.root
  root1 := Elkies28.K28Z000.datum703.root
  root2 := Elkies28.K28Z000.datum704.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141686)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48119, by decide⟩ ⟨48120, by decide⟩ ⟨48121, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141686) = [(48119, 2), (48120, 2), (48121, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum702 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum703 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum704 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum702 (mem240 Elkies28.K28Z000.datum702 hm0) ⟨48119, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum703 (mem240 Elkies28.K28Z000.datum703 hm1) ⟨48120, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum704 (mem240 Elkies28.K28Z000.datum704 hm2) ⟨48121, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141686

namespace Row141687
local instance : Fact (Nat.Prime 587603) := ⟨Elkies28.K28Z000.datum705.prime⟩
noncomputable def split : SplitData 587603 where
  t0 := Elkies28.K28Z000.datum705.translatedRoot
  t1 := Elkies28.K28Z000.datum706.translatedRoot
  t2 := Elkies28.K28Z000.datum707.translatedRoot
  exponent := Elkies28.K28Z000.datum705.exponent
  root0 := Elkies28.K28Z000.datum705.root
  root1 := Elkies28.K28Z000.datum706.root
  root2 := Elkies28.K28Z000.datum707.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141687)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48122, by decide⟩ ⟨48123, by decide⟩ ⟨48124, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141687) = [(48122, 2), (48123, 2), (48124, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum705 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum706 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum707 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum705 (mem240 Elkies28.K28Z000.datum705 hm0) ⟨48122, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum706 (mem240 Elkies28.K28Z000.datum706 hm1) ⟨48123, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum707 (mem240 Elkies28.K28Z000.datum707 hm2) ⟨48124, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141687

namespace Row141688
local instance : Fact (Nat.Prime 587621) := ⟨Elkies28.K28Z000.datum709.prime⟩
noncomputable def split : SplitData 587621 where
  t0 := Elkies28.K28Z000.datum709.translatedRoot
  t1 := Elkies28.K28Z000.datum710.translatedRoot
  t2 := Elkies28.K28Z000.datum711.translatedRoot
  exponent := Elkies28.K28Z000.datum709.exponent
  root0 := Elkies28.K28Z000.datum709.root
  root1 := Elkies28.K28Z000.datum710.root
  root2 := Elkies28.K28Z000.datum711.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141688)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48126, by decide⟩ ⟨48127, by decide⟩ ⟨48128, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141688) = [(48126, 2), (48127, 2), (48128, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum709 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum710 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum711 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum709 (mem240 Elkies28.K28Z000.datum709 hm0) ⟨48126, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum710 (mem240 Elkies28.K28Z000.datum710 hm1) ⟨48127, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum711 (mem240 Elkies28.K28Z000.datum711 hm2) ⟨48128, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141688

namespace Row141689
local instance : Fact (Nat.Prime 587623) := ⟨Elkies28.K28Z000.datum712.prime⟩
noncomputable def split : SplitData 587623 where
  t0 := Elkies28.K28Z000.datum712.translatedRoot
  t1 := Elkies28.K28Z000.datum713.translatedRoot
  t2 := Elkies28.K28Z000.datum714.translatedRoot
  exponent := Elkies28.K28Z000.datum712.exponent
  root0 := Elkies28.K28Z000.datum712.root
  root1 := Elkies28.K28Z000.datum713.root
  root2 := Elkies28.K28Z000.datum714.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141689)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48129, by decide⟩ ⟨48130, by decide⟩ ⟨48131, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141689) = [(48129, 2), (48130, 2), (48131, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum712 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum713 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum714 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum712 (mem240 Elkies28.K28Z000.datum712 hm0) ⟨48129, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum713 (mem240 Elkies28.K28Z000.datum713 hm1) ⟨48130, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum714 (mem240 Elkies28.K28Z000.datum714 hm2) ⟨48131, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141689

namespace Row141690
local instance : Fact (Nat.Prime 587711) := ⟨Elkies28.K28Z000.datum720.prime⟩
noncomputable def split : SplitData 587711 where
  t0 := Elkies28.K28Z000.datum720.translatedRoot
  t1 := Elkies28.K28Z000.datum721.translatedRoot
  t2 := Elkies28.K28Z000.datum722.translatedRoot
  exponent := Elkies28.K28Z000.datum720.exponent
  root0 := Elkies28.K28Z000.datum720.root
  root1 := Elkies28.K28Z000.datum721.root
  root2 := Elkies28.K28Z000.datum722.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141690)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48137, by decide⟩ ⟨48138, by decide⟩ ⟨48139, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141690) = [(48137, 2), (48138, 2), (48139, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum720 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum721 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum722 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum720 (mem240 Elkies28.K28Z000.datum720 hm0) ⟨48137, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum721 (mem240 Elkies28.K28Z000.datum721 hm1) ⟨48138, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum722 (mem240 Elkies28.K28Z000.datum722 hm2) ⟨48139, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141690

namespace Row141691
local instance : Fact (Nat.Prime 587753) := ⟨Elkies28.K28Z000.datum727.prime⟩
noncomputable def split : SplitData 587753 where
  t0 := Elkies28.K28Z000.datum727.translatedRoot
  t1 := Elkies28.K28Z000.datum728.translatedRoot
  t2 := Elkies28.K28Z000.datum729.translatedRoot
  exponent := Elkies28.K28Z000.datum727.exponent
  root0 := Elkies28.K28Z000.datum727.root
  root1 := Elkies28.K28Z000.datum728.root
  root2 := Elkies28.K28Z000.datum729.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141691)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48144, by decide⟩ ⟨48145, by decide⟩ ⟨48146, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141691) = [(48144, 2), (48145, 2), (48146, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum727 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum728 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum729 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum727 (mem240 Elkies28.K28Z000.datum727 hm0) ⟨48144, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum728 (mem240 Elkies28.K28Z000.datum728 hm1) ⟨48145, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum729 (mem240 Elkies28.K28Z000.datum729 hm2) ⟨48146, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141691

namespace Row141692
local instance : Fact (Nat.Prime 587833) := ⟨Elkies28.K28Z000.datum734.prime⟩
noncomputable def split : SplitData 587833 where
  t0 := Elkies28.K28Z000.datum734.translatedRoot
  t1 := Elkies28.K28Z000.datum735.translatedRoot
  t2 := Elkies28.K28Z000.datum736.translatedRoot
  exponent := Elkies28.K28Z000.datum734.exponent
  root0 := Elkies28.K28Z000.datum734.root
  root1 := Elkies28.K28Z000.datum735.root
  root2 := Elkies28.K28Z000.datum736.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141692)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48151, by decide⟩ ⟨48152, by decide⟩ ⟨48153, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141692) = [(48151, 2), (48152, 2), (48153, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum734 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum735 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum736 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum734 (mem240 Elkies28.K28Z000.datum734 hm0) ⟨48151, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum735 (mem240 Elkies28.K28Z000.datum735 hm1) ⟨48152, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum736 (mem240 Elkies28.K28Z000.datum736 hm2) ⟨48153, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141692

namespace Row141693
local instance : Fact (Nat.Prime 587891) := ⟨Elkies28.K28Z000.datum740.prime⟩
noncomputable def split : SplitData 587891 where
  t0 := Elkies28.K28Z000.datum740.translatedRoot
  t1 := Elkies28.K28Z000.datum741.translatedRoot
  t2 := Elkies28.K28Z000.datum742.translatedRoot
  exponent := Elkies28.K28Z000.datum740.exponent
  root0 := Elkies28.K28Z000.datum740.root
  root1 := Elkies28.K28Z000.datum741.root
  root2 := Elkies28.K28Z000.datum742.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141693)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48157, by decide⟩ ⟨48158, by decide⟩ ⟨48159, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141693) = [(48157, 2), (48158, 2), (48159, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum740 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum741 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum742 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum740 (mem240 Elkies28.K28Z000.datum740 hm0) ⟨48157, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum741 (mem240 Elkies28.K28Z000.datum741 hm1) ⟨48158, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum742 (mem240 Elkies28.K28Z000.datum742 hm2) ⟨48159, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141693

namespace Row141694
local instance : Fact (Nat.Prime 587897) := ⟨Elkies28.K28Z000.datum743.prime⟩
noncomputable def split : SplitData 587897 where
  t0 := Elkies28.K28Z000.datum743.translatedRoot
  t1 := Elkies28.K28Z000.datum744.translatedRoot
  t2 := Elkies28.K28Z000.datum745.translatedRoot
  exponent := Elkies28.K28Z000.datum743.exponent
  root0 := Elkies28.K28Z000.datum743.root
  root1 := Elkies28.K28Z000.datum744.root
  root2 := Elkies28.K28Z000.datum745.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141694)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48160, by decide⟩ ⟨48161, by decide⟩ ⟨48162, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141694) = [(48160, 2), (48161, 2), (48162, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum743 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum744 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum745 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum743 (mem240 Elkies28.K28Z000.datum743 hm0) ⟨48160, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum744 (mem240 Elkies28.K28Z000.datum744 hm1) ⟨48161, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum745 (mem240 Elkies28.K28Z000.datum745 hm2) ⟨48162, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141694

namespace Row141695
local instance : Fact (Nat.Prime 587947) := ⟨Elkies28.K28Z000.datum746.prime⟩
noncomputable def split : SplitData 587947 where
  t0 := Elkies28.K28Z000.datum746.translatedRoot
  t1 := Elkies28.K28Z000.datum747.translatedRoot
  t2 := Elkies28.K28Z000.datum748.translatedRoot
  exponent := Elkies28.K28Z000.datum746.exponent
  root0 := Elkies28.K28Z000.datum746.root
  root1 := Elkies28.K28Z000.datum747.root
  root2 := Elkies28.K28Z000.datum748.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141695)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48163, by decide⟩ ⟨48164, by decide⟩ ⟨48165, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141695) = [(48163, 2), (48164, 2), (48165, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum746 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum747 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum748 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum746 (mem240 Elkies28.K28Z000.datum746 hm0) ⟨48163, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum747 (mem240 Elkies28.K28Z000.datum747 hm1) ⟨48164, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum748 (mem240 Elkies28.K28Z000.datum748 hm2) ⟨48165, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141695

namespace Row141696
local instance : Fact (Nat.Prime 587971) := ⟨Elkies28.K28Z000.datum751.prime⟩
noncomputable def split : SplitData 587971 where
  t0 := Elkies28.K28Z000.datum751.translatedRoot
  t1 := Elkies28.K28Z000.datum752.translatedRoot
  t2 := Elkies28.K28Z000.datum753.translatedRoot
  exponent := Elkies28.K28Z000.datum751.exponent
  root0 := Elkies28.K28Z000.datum751.root
  root1 := Elkies28.K28Z000.datum752.root
  root2 := Elkies28.K28Z000.datum753.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141696)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48168, by decide⟩ ⟨48169, by decide⟩ ⟨48170, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141696) = [(48168, 2), (48169, 2), (48170, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum751 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum752 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum753 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum751 (mem240 Elkies28.K28Z000.datum751 hm0) ⟨48168, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum752 (mem240 Elkies28.K28Z000.datum752 hm1) ⟨48169, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum753 (mem240 Elkies28.K28Z000.datum753 hm2) ⟨48170, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141696

namespace Row141697
local instance : Fact (Nat.Prime 587989) := ⟨Elkies28.K28Z000.datum755.prime⟩
noncomputable def split : SplitData 587989 where
  t0 := Elkies28.K28Z000.datum755.translatedRoot
  t1 := Elkies28.K28Z000.datum756.translatedRoot
  t2 := Elkies28.K28Z000.datum757.translatedRoot
  exponent := Elkies28.K28Z000.datum755.exponent
  root0 := Elkies28.K28Z000.datum755.root
  root1 := Elkies28.K28Z000.datum756.root
  root2 := Elkies28.K28Z000.datum757.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141697)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48172, by decide⟩ ⟨48173, by decide⟩ ⟨48174, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141697) = [(48172, 2), (48173, 2), (48174, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum755 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum756 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum757 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum755 (mem240 Elkies28.K28Z000.datum755 hm0) ⟨48172, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum756 (mem240 Elkies28.K28Z000.datum756 hm1) ⟨48173, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum757 (mem240 Elkies28.K28Z000.datum757 hm2) ⟨48174, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141697

namespace Row141698
local instance : Fact (Nat.Prime 588131) := ⟨Elkies28.K28Z000.datum763.prime⟩
noncomputable def split : SplitData 588131 where
  t0 := Elkies28.K28Z000.datum763.translatedRoot
  t1 := Elkies28.K28Z000.datum764.translatedRoot
  t2 := Elkies28.K28Z000.datum765.translatedRoot
  exponent := Elkies28.K28Z000.datum763.exponent
  root0 := Elkies28.K28Z000.datum763.root
  root1 := Elkies28.K28Z000.datum764.root
  root2 := Elkies28.K28Z000.datum765.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141698)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48180, by decide⟩ ⟨48181, by decide⟩ ⟨48182, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141698) = [(48180, 2), (48181, 2), (48182, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum763 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum764 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum765 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum763 (mem240 Elkies28.K28Z000.datum763 hm0) ⟨48180, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum764 (mem240 Elkies28.K28Z000.datum764 hm1) ⟨48181, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum765 (mem240 Elkies28.K28Z000.datum765 hm2) ⟨48182, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141698

namespace Row141699
local instance : Fact (Nat.Prime 588383) := ⟨Elkies28.K28Z000.datum778.prime⟩
noncomputable def split : SplitData 588383 where
  t0 := Elkies28.K28Z000.datum778.translatedRoot
  t1 := Elkies28.K28Z000.datum779.translatedRoot
  t2 := Elkies28.K28Z000.datum780.translatedRoot
  exponent := Elkies28.K28Z000.datum778.exponent
  root0 := Elkies28.K28Z000.datum778.root
  root1 := Elkies28.K28Z000.datum779.root
  root2 := Elkies28.K28Z000.datum780.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141699)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48195, by decide⟩ ⟨48196, by decide⟩ ⟨48197, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141699) = [(48195, 2), (48196, 2), (48197, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum778 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum779 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum780 ∈ Elkies28.K28C240.rawData := by simp [Elkies28.K28C240.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum778 (mem240 Elkies28.K28Z000.datum778 hm0) ⟨48195, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum779 (mem240 Elkies28.K28Z000.datum779 hm1) ⟨48196, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum780 (mem240 Elkies28.K28Z000.datum780 hm2) ⟨48197, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141699

namespace Row141700
local instance : Fact (Nat.Prime 588463) := ⟨Elkies28.K28Z000.datum785.prime⟩
noncomputable def split : SplitData 588463 where
  t0 := Elkies28.K28Z000.datum785.translatedRoot
  t1 := Elkies28.K28Z000.datum786.translatedRoot
  t2 := Elkies28.K28Z000.datum787.translatedRoot
  exponent := Elkies28.K28Z000.datum785.exponent
  root0 := Elkies28.K28Z000.datum785.root
  root1 := Elkies28.K28Z000.datum786.root
  root2 := Elkies28.K28Z000.datum787.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141700)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48202, by decide⟩ ⟨48203, by decide⟩ ⟨48204, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141700) = [(48202, 2), (48203, 2), (48204, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum785 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum786 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum787 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum785 (mem241 Elkies28.K28Z000.datum785 hm0) ⟨48202, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum786 (mem241 Elkies28.K28Z000.datum786 hm1) ⟨48203, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum787 (mem241 Elkies28.K28Z000.datum787 hm2) ⟨48204, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141700

namespace Row141701
local instance : Fact (Nat.Prime 588493) := ⟨Elkies28.K28Z000.datum788.prime⟩
noncomputable def split : SplitData 588493 where
  t0 := Elkies28.K28Z000.datum788.translatedRoot
  t1 := Elkies28.K28Z000.datum789.translatedRoot
  t2 := Elkies28.K28Z000.datum790.translatedRoot
  exponent := Elkies28.K28Z000.datum788.exponent
  root0 := Elkies28.K28Z000.datum788.root
  root1 := Elkies28.K28Z000.datum789.root
  root2 := Elkies28.K28Z000.datum790.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141701)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48205, by decide⟩ ⟨48206, by decide⟩ ⟨48207, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141701) = [(48205, 2), (48206, 2), (48207, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum788 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum789 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum790 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum788 (mem241 Elkies28.K28Z000.datum788 hm0) ⟨48205, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum789 (mem241 Elkies28.K28Z000.datum789 hm1) ⟨48206, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum790 (mem241 Elkies28.K28Z000.datum790 hm2) ⟨48207, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141701

namespace Row141702
local instance : Fact (Nat.Prime 588503) := ⟨Elkies28.K28Z000.datum791.prime⟩
noncomputable def split : SplitData 588503 where
  t0 := Elkies28.K28Z000.datum791.translatedRoot
  t1 := Elkies28.K28Z000.datum792.translatedRoot
  t2 := Elkies28.K28Z000.datum793.translatedRoot
  exponent := Elkies28.K28Z000.datum791.exponent
  root0 := Elkies28.K28Z000.datum791.root
  root1 := Elkies28.K28Z000.datum792.root
  root2 := Elkies28.K28Z000.datum793.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141702)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48208, by decide⟩ ⟨48209, by decide⟩ ⟨48210, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141702) = [(48208, 2), (48209, 2), (48210, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum791 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum792 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum793 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum791 (mem241 Elkies28.K28Z000.datum791 hm0) ⟨48208, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum792 (mem241 Elkies28.K28Z000.datum792 hm1) ⟨48209, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum793 (mem241 Elkies28.K28Z000.datum793 hm2) ⟨48210, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141702

namespace Row141703
local instance : Fact (Nat.Prime 588521) := ⟨Elkies28.K28Z000.datum796.prime⟩
noncomputable def split : SplitData 588521 where
  t0 := Elkies28.K28Z000.datum796.translatedRoot
  t1 := Elkies28.K28Z000.datum797.translatedRoot
  t2 := Elkies28.K28Z000.datum798.translatedRoot
  exponent := Elkies28.K28Z000.datum796.exponent
  root0 := Elkies28.K28Z000.datum796.root
  root1 := Elkies28.K28Z000.datum797.root
  root2 := Elkies28.K28Z000.datum798.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141703)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48213, by decide⟩ ⟨48214, by decide⟩ ⟨48215, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141703) = [(48213, 2), (48214, 2), (48215, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum796 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum797 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum798 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum796 (mem241 Elkies28.K28Z000.datum796 hm0) ⟨48213, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum797 (mem241 Elkies28.K28Z000.datum797 hm1) ⟨48214, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum798 (mem241 Elkies28.K28Z000.datum798 hm2) ⟨48215, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141703

namespace Row141704
local instance : Fact (Nat.Prime 588631) := ⟨Elkies28.K28Z000.datum802.prime⟩
noncomputable def split : SplitData 588631 where
  t0 := Elkies28.K28Z000.datum802.translatedRoot
  t1 := Elkies28.K28Z000.datum803.translatedRoot
  t2 := Elkies28.K28Z000.datum804.translatedRoot
  exponent := Elkies28.K28Z000.datum802.exponent
  root0 := Elkies28.K28Z000.datum802.root
  root1 := Elkies28.K28Z000.datum803.root
  root2 := Elkies28.K28Z000.datum804.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141704)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48219, by decide⟩ ⟨48220, by decide⟩ ⟨48221, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141704) = [(48219, 2), (48220, 2), (48221, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum802 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum803 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum804 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum802 (mem241 Elkies28.K28Z000.datum802 hm0) ⟨48219, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum803 (mem241 Elkies28.K28Z000.datum803 hm1) ⟨48220, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum804 (mem241 Elkies28.K28Z000.datum804 hm2) ⟨48221, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141704

namespace Row141705
local instance : Fact (Nat.Prime 588773) := ⟨Elkies28.K28Z000.datum810.prime⟩
noncomputable def split : SplitData 588773 where
  t0 := Elkies28.K28Z000.datum810.translatedRoot
  t1 := Elkies28.K28Z000.datum811.translatedRoot
  t2 := Elkies28.K28Z000.datum812.translatedRoot
  exponent := Elkies28.K28Z000.datum810.exponent
  root0 := Elkies28.K28Z000.datum810.root
  root1 := Elkies28.K28Z000.datum811.root
  root2 := Elkies28.K28Z000.datum812.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141705)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48227, by decide⟩ ⟨48228, by decide⟩ ⟨48229, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141705) = [(48227, 2), (48228, 2), (48229, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum810 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum811 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum812 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum810 (mem241 Elkies28.K28Z000.datum810 hm0) ⟨48227, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum811 (mem241 Elkies28.K28Z000.datum811 hm1) ⟨48228, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum812 (mem241 Elkies28.K28Z000.datum812 hm2) ⟨48229, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141705

namespace Row141706
local instance : Fact (Nat.Prime 588877) := ⟨Elkies28.K28Z000.datum818.prime⟩
noncomputable def split : SplitData 588877 where
  t0 := Elkies28.K28Z000.datum818.translatedRoot
  t1 := Elkies28.K28Z000.datum819.translatedRoot
  t2 := Elkies28.K28Z000.datum820.translatedRoot
  exponent := Elkies28.K28Z000.datum818.exponent
  root0 := Elkies28.K28Z000.datum818.root
  root1 := Elkies28.K28Z000.datum819.root
  root2 := Elkies28.K28Z000.datum820.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141706)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48235, by decide⟩ ⟨48236, by decide⟩ ⟨48237, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141706) = [(48235, 2), (48236, 2), (48237, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum818 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum819 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum820 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum818 (mem241 Elkies28.K28Z000.datum818 hm0) ⟨48235, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum819 (mem241 Elkies28.K28Z000.datum819 hm1) ⟨48236, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum820 (mem241 Elkies28.K28Z000.datum820 hm2) ⟨48237, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141706

namespace Row141707
local instance : Fact (Nat.Prime 588911) := ⟨Elkies28.K28Z000.datum822.prime⟩
noncomputable def split : SplitData 588911 where
  t0 := Elkies28.K28Z000.datum822.translatedRoot
  t1 := Elkies28.K28Z000.datum823.translatedRoot
  t2 := Elkies28.K28Z000.datum824.translatedRoot
  exponent := Elkies28.K28Z000.datum822.exponent
  root0 := Elkies28.K28Z000.datum822.root
  root1 := Elkies28.K28Z000.datum823.root
  root2 := Elkies28.K28Z000.datum824.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141707)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48239, by decide⟩ ⟨48240, by decide⟩ ⟨48241, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141707) = [(48239, 2), (48240, 2), (48241, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum822 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum823 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum824 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum822 (mem241 Elkies28.K28Z000.datum822 hm0) ⟨48239, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum823 (mem241 Elkies28.K28Z000.datum823 hm1) ⟨48240, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum824 (mem241 Elkies28.K28Z000.datum824 hm2) ⟨48241, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141707

namespace Row141708
local instance : Fact (Nat.Prime 588941) := ⟨Elkies28.K28Z000.datum826.prime⟩
noncomputable def split : SplitData 588941 where
  t0 := Elkies28.K28Z000.datum826.translatedRoot
  t1 := Elkies28.K28Z000.datum827.translatedRoot
  t2 := Elkies28.K28Z000.datum828.translatedRoot
  exponent := Elkies28.K28Z000.datum826.exponent
  root0 := Elkies28.K28Z000.datum826.root
  root1 := Elkies28.K28Z000.datum827.root
  root2 := Elkies28.K28Z000.datum828.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141708)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48243, by decide⟩ ⟨48244, by decide⟩ ⟨48245, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141708) = [(48243, 2), (48244, 2), (48245, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum826 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum827 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum828 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum826 (mem241 Elkies28.K28Z000.datum826 hm0) ⟨48243, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum827 (mem241 Elkies28.K28Z000.datum827 hm1) ⟨48244, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum828 (mem241 Elkies28.K28Z000.datum828 hm2) ⟨48245, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141708

namespace Row141709
local instance : Fact (Nat.Prime 589027) := ⟨Elkies28.K28Z000.datum832.prime⟩
noncomputable def split : SplitData 589027 where
  t0 := Elkies28.K28Z000.datum832.translatedRoot
  t1 := Elkies28.K28Z000.datum833.translatedRoot
  t2 := Elkies28.K28Z000.datum834.translatedRoot
  exponent := Elkies28.K28Z000.datum832.exponent
  root0 := Elkies28.K28Z000.datum832.root
  root1 := Elkies28.K28Z000.datum833.root
  root2 := Elkies28.K28Z000.datum834.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141709)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48249, by decide⟩ ⟨48250, by decide⟩ ⟨48251, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141709) = [(48249, 2), (48250, 2), (48251, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum832 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum833 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum834 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum832 (mem241 Elkies28.K28Z000.datum832 hm0) ⟨48249, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum833 (mem241 Elkies28.K28Z000.datum833 hm1) ⟨48250, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum834 (mem241 Elkies28.K28Z000.datum834 hm2) ⟨48251, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141709

namespace Row141710
local instance : Fact (Nat.Prime 589111) := ⟨Elkies28.K28Z000.datum837.prime⟩
noncomputable def split : SplitData 589111 where
  t0 := Elkies28.K28Z000.datum837.translatedRoot
  t1 := Elkies28.K28Z000.datum838.translatedRoot
  t2 := Elkies28.K28Z000.datum839.translatedRoot
  exponent := Elkies28.K28Z000.datum837.exponent
  root0 := Elkies28.K28Z000.datum837.root
  root1 := Elkies28.K28Z000.datum838.root
  root2 := Elkies28.K28Z000.datum839.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141710)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48254, by decide⟩ ⟨48255, by decide⟩ ⟨48256, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141710) = [(48254, 2), (48255, 2), (48256, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum837 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum838 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum839 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum837 (mem241 Elkies28.K28Z000.datum837 hm0) ⟨48254, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum838 (mem241 Elkies28.K28Z000.datum838 hm1) ⟨48255, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum839 (mem241 Elkies28.K28Z000.datum839 hm2) ⟨48256, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141710

namespace Row141711
local instance : Fact (Nat.Prime 589291) := ⟨Elkies28.K28Z000.datum849.prime⟩
noncomputable def split : SplitData 589291 where
  t0 := Elkies28.K28Z000.datum849.translatedRoot
  t1 := Elkies28.K28Z000.datum850.translatedRoot
  t2 := Elkies28.K28Z000.datum851.translatedRoot
  exponent := Elkies28.K28Z000.datum849.exponent
  root0 := Elkies28.K28Z000.datum849.root
  root1 := Elkies28.K28Z000.datum850.root
  root2 := Elkies28.K28Z000.datum851.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141711)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48266, by decide⟩ ⟨48267, by decide⟩ ⟨48268, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141711) = [(48266, 2), (48267, 2), (48268, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum849 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum850 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum851 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum849 (mem241 Elkies28.K28Z000.datum849 hm0) ⟨48266, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum850 (mem241 Elkies28.K28Z000.datum850 hm1) ⟨48267, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum851 (mem241 Elkies28.K28Z000.datum851 hm2) ⟨48268, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141711

namespace Row141712
local instance : Fact (Nat.Prime 589471) := ⟨Elkies28.K28Z000.datum858.prime⟩
noncomputable def split : SplitData 589471 where
  t0 := Elkies28.K28Z000.datum858.translatedRoot
  t1 := Elkies28.K28Z000.datum859.translatedRoot
  t2 := Elkies28.K28Z000.datum860.translatedRoot
  exponent := Elkies28.K28Z000.datum858.exponent
  root0 := Elkies28.K28Z000.datum858.root
  root1 := Elkies28.K28Z000.datum859.root
  root2 := Elkies28.K28Z000.datum860.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141712)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48275, by decide⟩ ⟨48276, by decide⟩ ⟨48277, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141712) = [(48275, 2), (48276, 2), (48277, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum858 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum859 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum860 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum858 (mem241 Elkies28.K28Z000.datum858 hm0) ⟨48275, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum859 (mem241 Elkies28.K28Z000.datum859 hm1) ⟨48276, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum860 (mem241 Elkies28.K28Z000.datum860 hm2) ⟨48277, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141712

namespace Row141713
local instance : Fact (Nat.Prime 589681) := ⟨Elkies28.K28Z000.datum870.prime⟩
noncomputable def split : SplitData 589681 where
  t0 := Elkies28.K28Z000.datum870.translatedRoot
  t1 := Elkies28.K28Z000.datum871.translatedRoot
  t2 := Elkies28.K28Z000.datum872.translatedRoot
  exponent := Elkies28.K28Z000.datum870.exponent
  root0 := Elkies28.K28Z000.datum870.root
  root1 := Elkies28.K28Z000.datum871.root
  root2 := Elkies28.K28Z000.datum872.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141713)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48287, by decide⟩ ⟨48288, by decide⟩ ⟨48289, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141713) = [(48287, 2), (48288, 2), (48289, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum870 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum871 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum872 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum870 (mem241 Elkies28.K28Z000.datum870 hm0) ⟨48287, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum871 (mem241 Elkies28.K28Z000.datum871 hm1) ⟨48288, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum872 (mem241 Elkies28.K28Z000.datum872 hm2) ⟨48289, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141713

namespace Row141714
local instance : Fact (Nat.Prime 589783) := ⟨Elkies28.K28Z000.datum876.prime⟩
noncomputable def split : SplitData 589783 where
  t0 := Elkies28.K28Z000.datum876.translatedRoot
  t1 := Elkies28.K28Z000.datum877.translatedRoot
  t2 := Elkies28.K28Z000.datum878.translatedRoot
  exponent := Elkies28.K28Z000.datum876.exponent
  root0 := Elkies28.K28Z000.datum876.root
  root1 := Elkies28.K28Z000.datum877.root
  root2 := Elkies28.K28Z000.datum878.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141714)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48293, by decide⟩ ⟨48294, by decide⟩ ⟨48295, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141714) = [(48293, 2), (48294, 2), (48295, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum876 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum877 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum878 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum876 (mem241 Elkies28.K28Z000.datum876 hm0) ⟨48293, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum877 (mem241 Elkies28.K28Z000.datum877 hm1) ⟨48294, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum878 (mem241 Elkies28.K28Z000.datum878 hm2) ⟨48295, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141714

namespace Row141715
local instance : Fact (Nat.Prime 589807) := ⟨Elkies28.K28Z000.datum880.prime⟩
noncomputable def split : SplitData 589807 where
  t0 := Elkies28.K28Z000.datum880.translatedRoot
  t1 := Elkies28.K28Z000.datum881.translatedRoot
  t2 := Elkies28.K28Z000.datum882.translatedRoot
  exponent := Elkies28.K28Z000.datum880.exponent
  root0 := Elkies28.K28Z000.datum880.root
  root1 := Elkies28.K28Z000.datum881.root
  root2 := Elkies28.K28Z000.datum882.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141715)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48297, by decide⟩ ⟨48298, by decide⟩ ⟨48299, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141715) = [(48297, 2), (48298, 2), (48299, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum880 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum881 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum882 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum880 (mem241 Elkies28.K28Z000.datum880 hm0) ⟨48297, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum881 (mem241 Elkies28.K28Z000.datum881 hm1) ⟨48298, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum882 (mem241 Elkies28.K28Z000.datum882 hm2) ⟨48299, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141715

namespace Row141716
local instance : Fact (Nat.Prime 589847) := ⟨Elkies28.K28Z000.datum885.prime⟩
noncomputable def split : SplitData 589847 where
  t0 := Elkies28.K28Z000.datum885.translatedRoot
  t1 := Elkies28.K28Z000.datum886.translatedRoot
  t2 := Elkies28.K28Z000.datum887.translatedRoot
  exponent := Elkies28.K28Z000.datum885.exponent
  root0 := Elkies28.K28Z000.datum885.root
  root1 := Elkies28.K28Z000.datum886.root
  root2 := Elkies28.K28Z000.datum887.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141716)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48302, by decide⟩ ⟨48303, by decide⟩ ⟨48304, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141716) = [(48302, 2), (48303, 2), (48304, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum885 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum886 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum887 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum885 (mem241 Elkies28.K28Z000.datum885 hm0) ⟨48302, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum886 (mem241 Elkies28.K28Z000.datum886 hm1) ⟨48303, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum887 (mem241 Elkies28.K28Z000.datum887 hm2) ⟨48304, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141716

namespace Row141717
local instance : Fact (Nat.Prime 589861) := ⟨Elkies28.K28Z000.datum889.prime⟩
noncomputable def split : SplitData 589861 where
  t0 := Elkies28.K28Z000.datum889.translatedRoot
  t1 := Elkies28.K28Z000.datum890.translatedRoot
  t2 := Elkies28.K28Z000.datum891.translatedRoot
  exponent := Elkies28.K28Z000.datum889.exponent
  root0 := Elkies28.K28Z000.datum889.root
  root1 := Elkies28.K28Z000.datum890.root
  root2 := Elkies28.K28Z000.datum891.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141717)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48306, by decide⟩ ⟨48307, by decide⟩ ⟨48308, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141717) = [(48306, 2), (48307, 2), (48308, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum889 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum890 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum891 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum889 (mem241 Elkies28.K28Z000.datum889 hm0) ⟨48306, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum890 (mem241 Elkies28.K28Z000.datum890 hm1) ⟨48307, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum891 (mem241 Elkies28.K28Z000.datum891 hm2) ⟨48308, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141717

namespace Row141718
local instance : Fact (Nat.Prime 589903) := ⟨Elkies28.K28Z000.datum893.prime⟩
noncomputable def split : SplitData 589903 where
  t0 := Elkies28.K28Z000.datum893.translatedRoot
  t1 := Elkies28.K28Z000.datum894.translatedRoot
  t2 := Elkies28.K28Z000.datum895.translatedRoot
  exponent := Elkies28.K28Z000.datum893.exponent
  root0 := Elkies28.K28Z000.datum893.root
  root1 := Elkies28.K28Z000.datum894.root
  root2 := Elkies28.K28Z000.datum895.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141718)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48310, by decide⟩ ⟨48311, by decide⟩ ⟨48312, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141718) = [(48310, 2), (48311, 2), (48312, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum893 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum894 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum895 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum893 (mem241 Elkies28.K28Z000.datum893 hm0) ⟨48310, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum894 (mem241 Elkies28.K28Z000.datum894 hm1) ⟨48311, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum895 (mem241 Elkies28.K28Z000.datum895 hm2) ⟨48312, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141718

namespace Row141719
local instance : Fact (Nat.Prime 590033) := ⟨Elkies28.K28Z000.datum899.prime⟩
noncomputable def split : SplitData 590033 where
  t0 := Elkies28.K28Z000.datum899.translatedRoot
  t1 := Elkies28.K28Z000.datum900.translatedRoot
  t2 := Elkies28.K28Z000.datum901.translatedRoot
  exponent := Elkies28.K28Z000.datum899.exponent
  root0 := Elkies28.K28Z000.datum899.root
  root1 := Elkies28.K28Z000.datum900.root
  root2 := Elkies28.K28Z000.datum901.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141719)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48316, by decide⟩ ⟨48317, by decide⟩ ⟨48318, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141719) = [(48316, 2), (48317, 2), (48318, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum899 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum900 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum901 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum899 (mem241 Elkies28.K28Z000.datum899 hm0) ⟨48316, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum900 (mem241 Elkies28.K28Z000.datum900 hm1) ⟨48317, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum901 (mem241 Elkies28.K28Z000.datum901 hm2) ⟨48318, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141719

namespace Row141720
local instance : Fact (Nat.Prime 590041) := ⟨Elkies28.K28Z000.datum902.prime⟩
noncomputable def split : SplitData 590041 where
  t0 := Elkies28.K28Z000.datum902.translatedRoot
  t1 := Elkies28.K28Z000.datum903.translatedRoot
  t2 := Elkies28.K28Z000.datum904.translatedRoot
  exponent := Elkies28.K28Z000.datum902.exponent
  root0 := Elkies28.K28Z000.datum902.root
  root1 := Elkies28.K28Z000.datum903.root
  root2 := Elkies28.K28Z000.datum904.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141720)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48319, by decide⟩ ⟨48320, by decide⟩ ⟨48321, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141720) = [(48319, 2), (48320, 2), (48321, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum902 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum903 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum904 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum902 (mem241 Elkies28.K28Z000.datum902 hm0) ⟨48319, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum903 (mem241 Elkies28.K28Z000.datum903 hm1) ⟨48320, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum904 (mem241 Elkies28.K28Z000.datum904 hm2) ⟨48321, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141720

namespace Row141721
local instance : Fact (Nat.Prime 590137) := ⟨Elkies28.K28Z000.datum911.prime⟩
noncomputable def split : SplitData 590137 where
  t0 := Elkies28.K28Z000.datum911.translatedRoot
  t1 := Elkies28.K28Z000.datum912.translatedRoot
  t2 := Elkies28.K28Z000.datum913.translatedRoot
  exponent := Elkies28.K28Z000.datum911.exponent
  root0 := Elkies28.K28Z000.datum911.root
  root1 := Elkies28.K28Z000.datum912.root
  root2 := Elkies28.K28Z000.datum913.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141721)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48328, by decide⟩ ⟨48329, by decide⟩ ⟨48330, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141721) = [(48328, 2), (48329, 2), (48330, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum911 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum912 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum913 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum911 (mem241 Elkies28.K28Z000.datum911 hm0) ⟨48328, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum912 (mem241 Elkies28.K28Z000.datum912 hm1) ⟨48329, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum913 (mem241 Elkies28.K28Z000.datum913 hm2) ⟨48330, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141721

namespace Row141722
local instance : Fact (Nat.Prime 590201) := ⟨Elkies28.K28Z000.datum917.prime⟩
noncomputable def split : SplitData 590201 where
  t0 := Elkies28.K28Z000.datum917.translatedRoot
  t1 := Elkies28.K28Z000.datum918.translatedRoot
  t2 := Elkies28.K28Z000.datum919.translatedRoot
  exponent := Elkies28.K28Z000.datum917.exponent
  root0 := Elkies28.K28Z000.datum917.root
  root1 := Elkies28.K28Z000.datum918.root
  root2 := Elkies28.K28Z000.datum919.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141722)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48334, by decide⟩ ⟨48335, by decide⟩ ⟨48336, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141722) = [(48334, 2), (48335, 2), (48336, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum917 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum918 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum919 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum917 (mem241 Elkies28.K28Z000.datum917 hm0) ⟨48334, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum918 (mem241 Elkies28.K28Z000.datum918 hm1) ⟨48335, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum919 (mem241 Elkies28.K28Z000.datum919 hm2) ⟨48336, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141722

namespace Row141723
local instance : Fact (Nat.Prime 590207) := ⟨Elkies28.K28Z000.datum920.prime⟩
noncomputable def split : SplitData 590207 where
  t0 := Elkies28.K28Z000.datum920.translatedRoot
  t1 := Elkies28.K28Z000.datum921.translatedRoot
  t2 := Elkies28.K28Z000.datum922.translatedRoot
  exponent := Elkies28.K28Z000.datum920.exponent
  root0 := Elkies28.K28Z000.datum920.root
  root1 := Elkies28.K28Z000.datum921.root
  root2 := Elkies28.K28Z000.datum922.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141723)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48337, by decide⟩ ⟨48338, by decide⟩ ⟨48339, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141723) = [(48337, 2), (48338, 2), (48339, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum920 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum921 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum922 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum920 (mem241 Elkies28.K28Z000.datum920 hm0) ⟨48337, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum921 (mem241 Elkies28.K28Z000.datum921 hm1) ⟨48338, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum922 (mem241 Elkies28.K28Z000.datum922 hm2) ⟨48339, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141723

namespace Row141724
local instance : Fact (Nat.Prime 590269) := ⟨Elkies28.K28Z000.datum925.prime⟩
noncomputable def split : SplitData 590269 where
  t0 := Elkies28.K28Z000.datum925.translatedRoot
  t1 := Elkies28.K28Z000.datum926.translatedRoot
  t2 := Elkies28.K28Z000.datum927.translatedRoot
  exponent := Elkies28.K28Z000.datum925.exponent
  root0 := Elkies28.K28Z000.datum925.root
  root1 := Elkies28.K28Z000.datum926.root
  root2 := Elkies28.K28Z000.datum927.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141724)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48342, by decide⟩ ⟨48343, by decide⟩ ⟨48344, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141724) = [(48342, 2), (48343, 2), (48344, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum925 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum926 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum927 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum925 (mem241 Elkies28.K28Z000.datum925 hm0) ⟨48342, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum926 (mem241 Elkies28.K28Z000.datum926 hm1) ⟨48343, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum927 (mem241 Elkies28.K28Z000.datum927 hm2) ⟨48344, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141724

namespace Row141725
local instance : Fact (Nat.Prime 590309) := ⟨Elkies28.K28Z000.datum929.prime⟩
noncomputable def split : SplitData 590309 where
  t0 := Elkies28.K28Z000.datum929.translatedRoot
  t1 := Elkies28.K28Z000.datum930.translatedRoot
  t2 := Elkies28.K28Z000.datum931.translatedRoot
  exponent := Elkies28.K28Z000.datum929.exponent
  root0 := Elkies28.K28Z000.datum929.root
  root1 := Elkies28.K28Z000.datum930.root
  root2 := Elkies28.K28Z000.datum931.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141725)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48346, by decide⟩ ⟨48347, by decide⟩ ⟨48348, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141725) = [(48346, 2), (48347, 2), (48348, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum929 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum930 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum931 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum929 (mem241 Elkies28.K28Z000.datum929 hm0) ⟨48346, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum930 (mem241 Elkies28.K28Z000.datum930 hm1) ⟨48347, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum931 (mem241 Elkies28.K28Z000.datum931 hm2) ⟨48348, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141725

namespace Row141726
local instance : Fact (Nat.Prime 590399) := ⟨Elkies28.K28Z000.datum936.prime⟩
noncomputable def split : SplitData 590399 where
  t0 := Elkies28.K28Z000.datum936.translatedRoot
  t1 := Elkies28.K28Z000.datum937.translatedRoot
  t2 := Elkies28.K28Z000.datum938.translatedRoot
  exponent := Elkies28.K28Z000.datum936.exponent
  root0 := Elkies28.K28Z000.datum936.root
  root1 := Elkies28.K28Z000.datum937.root
  root2 := Elkies28.K28Z000.datum938.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141726)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48353, by decide⟩ ⟨48354, by decide⟩ ⟨48355, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141726) = [(48353, 2), (48354, 2), (48355, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum936 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum937 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum938 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum936 (mem241 Elkies28.K28Z000.datum936 hm0) ⟨48353, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum937 (mem241 Elkies28.K28Z000.datum937 hm1) ⟨48354, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum938 (mem241 Elkies28.K28Z000.datum938 hm2) ⟨48355, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141726

namespace Row141727
local instance : Fact (Nat.Prime 590573) := ⟨Elkies28.K28Z000.datum941.prime⟩
noncomputable def split : SplitData 590573 where
  t0 := Elkies28.K28Z000.datum941.translatedRoot
  t1 := Elkies28.K28Z000.datum942.translatedRoot
  t2 := Elkies28.K28Z000.datum943.translatedRoot
  exponent := Elkies28.K28Z000.datum941.exponent
  root0 := Elkies28.K28Z000.datum941.root
  root1 := Elkies28.K28Z000.datum942.root
  root2 := Elkies28.K28Z000.datum943.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141727)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48358, by decide⟩ ⟨48359, by decide⟩ ⟨48360, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141727) = [(48358, 2), (48359, 2), (48360, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum941 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum942 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum943 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum941 (mem241 Elkies28.K28Z000.datum941 hm0) ⟨48358, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum942 (mem241 Elkies28.K28Z000.datum942 hm1) ⟨48359, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum943 (mem241 Elkies28.K28Z000.datum943 hm2) ⟨48360, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141727

namespace Row141728
local instance : Fact (Nat.Prime 590627) := ⟨Elkies28.K28Z000.datum947.prime⟩
noncomputable def split : SplitData 590627 where
  t0 := Elkies28.K28Z000.datum947.translatedRoot
  t1 := Elkies28.K28Z000.datum948.translatedRoot
  t2 := Elkies28.K28Z000.datum949.translatedRoot
  exponent := Elkies28.K28Z000.datum947.exponent
  root0 := Elkies28.K28Z000.datum947.root
  root1 := Elkies28.K28Z000.datum948.root
  root2 := Elkies28.K28Z000.datum949.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141728)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48364, by decide⟩ ⟨48365, by decide⟩ ⟨48366, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141728) = [(48364, 2), (48365, 2), (48366, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum947 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum948 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum949 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum947 (mem241 Elkies28.K28Z000.datum947 hm0) ⟨48364, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum948 (mem241 Elkies28.K28Z000.datum948 hm1) ⟨48365, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum949 (mem241 Elkies28.K28Z000.datum949 hm2) ⟨48366, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141728

namespace Row141729
local instance : Fact (Nat.Prime 590641) := ⟨Elkies28.K28Z000.datum950.prime⟩
noncomputable def split : SplitData 590641 where
  t0 := Elkies28.K28Z000.datum950.translatedRoot
  t1 := Elkies28.K28Z000.datum951.translatedRoot
  t2 := Elkies28.K28Z000.datum952.translatedRoot
  exponent := Elkies28.K28Z000.datum950.exponent
  root0 := Elkies28.K28Z000.datum950.root
  root1 := Elkies28.K28Z000.datum951.root
  root2 := Elkies28.K28Z000.datum952.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141729)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48367, by decide⟩ ⟨48368, by decide⟩ ⟨48369, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141729) = [(48367, 2), (48368, 2), (48369, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum950 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum951 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum952 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum950 (mem241 Elkies28.K28Z000.datum950 hm0) ⟨48367, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum951 (mem241 Elkies28.K28Z000.datum951 hm1) ⟨48368, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum952 (mem241 Elkies28.K28Z000.datum952 hm2) ⟨48369, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141729

namespace Row141730
local instance : Fact (Nat.Prime 590669) := ⟨Elkies28.K28Z000.datum955.prime⟩
noncomputable def split : SplitData 590669 where
  t0 := Elkies28.K28Z000.datum955.translatedRoot
  t1 := Elkies28.K28Z000.datum956.translatedRoot
  t2 := Elkies28.K28Z000.datum957.translatedRoot
  exponent := Elkies28.K28Z000.datum955.exponent
  root0 := Elkies28.K28Z000.datum955.root
  root1 := Elkies28.K28Z000.datum956.root
  root2 := Elkies28.K28Z000.datum957.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141730)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48372, by decide⟩ ⟨48373, by decide⟩ ⟨48374, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141730) = [(48372, 2), (48373, 2), (48374, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum955 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum956 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum957 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum955 (mem241 Elkies28.K28Z000.datum955 hm0) ⟨48372, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum956 (mem241 Elkies28.K28Z000.datum956 hm1) ⟨48373, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum957 (mem241 Elkies28.K28Z000.datum957 hm2) ⟨48374, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141730

namespace Row141731
local instance : Fact (Nat.Prime 590809) := ⟨Elkies28.K28Z000.datum961.prime⟩
noncomputable def split : SplitData 590809 where
  t0 := Elkies28.K28Z000.datum961.translatedRoot
  t1 := Elkies28.K28Z000.datum962.translatedRoot
  t2 := Elkies28.K28Z000.datum963.translatedRoot
  exponent := Elkies28.K28Z000.datum961.exponent
  root0 := Elkies28.K28Z000.datum961.root
  root1 := Elkies28.K28Z000.datum962.root
  root2 := Elkies28.K28Z000.datum963.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141731)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48378, by decide⟩ ⟨48379, by decide⟩ ⟨48380, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141731) = [(48378, 2), (48379, 2), (48380, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum961 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum962 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum963 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum961 (mem241 Elkies28.K28Z000.datum961 hm0) ⟨48378, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum962 (mem241 Elkies28.K28Z000.datum962 hm1) ⟨48379, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum963 (mem241 Elkies28.K28Z000.datum963 hm2) ⟨48380, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141731

namespace Row141732
local instance : Fact (Nat.Prime 590923) := ⟨Elkies28.K28Z000.datum969.prime⟩
noncomputable def split : SplitData 590923 where
  t0 := Elkies28.K28Z000.datum969.translatedRoot
  t1 := Elkies28.K28Z000.datum970.translatedRoot
  t2 := Elkies28.K28Z000.datum971.translatedRoot
  exponent := Elkies28.K28Z000.datum969.exponent
  root0 := Elkies28.K28Z000.datum969.root
  root1 := Elkies28.K28Z000.datum970.root
  root2 := Elkies28.K28Z000.datum971.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141732)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48386, by decide⟩ ⟨48387, by decide⟩ ⟨48388, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141732) = [(48386, 2), (48387, 2), (48388, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum969 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum970 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum971 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum969 (mem241 Elkies28.K28Z000.datum969 hm0) ⟨48386, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum970 (mem241 Elkies28.K28Z000.datum970 hm1) ⟨48387, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum971 (mem241 Elkies28.K28Z000.datum971 hm2) ⟨48388, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141732

namespace Row141733
local instance : Fact (Nat.Prime 590959) := ⟨Elkies28.K28Z000.datum973.prime⟩
noncomputable def split : SplitData 590959 where
  t0 := Elkies28.K28Z000.datum973.translatedRoot
  t1 := Elkies28.K28Z000.datum974.translatedRoot
  t2 := Elkies28.K28Z000.datum975.translatedRoot
  exponent := Elkies28.K28Z000.datum973.exponent
  root0 := Elkies28.K28Z000.datum973.root
  root1 := Elkies28.K28Z000.datum974.root
  root2 := Elkies28.K28Z000.datum975.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141733)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48390, by decide⟩ ⟨48391, by decide⟩ ⟨48392, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141733) = [(48390, 2), (48391, 2), (48392, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum973 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum974 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum975 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum973 (mem241 Elkies28.K28Z000.datum973 hm0) ⟨48390, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum974 (mem241 Elkies28.K28Z000.datum974 hm1) ⟨48391, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum975 (mem241 Elkies28.K28Z000.datum975 hm2) ⟨48392, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141733

namespace Row141734
local instance : Fact (Nat.Prime 591023) := ⟨Elkies28.K28Z000.datum979.prime⟩
noncomputable def split : SplitData 591023 where
  t0 := Elkies28.K28Z000.datum979.translatedRoot
  t1 := Elkies28.K28Z000.datum980.translatedRoot
  t2 := Elkies28.K28Z000.datum981.translatedRoot
  exponent := Elkies28.K28Z000.datum979.exponent
  root0 := Elkies28.K28Z000.datum979.root
  root1 := Elkies28.K28Z000.datum980.root
  root2 := Elkies28.K28Z000.datum981.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141734)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48396, by decide⟩ ⟨48397, by decide⟩ ⟨48398, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141734) = [(48396, 2), (48397, 2), (48398, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum979 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum980 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum981 ∈ Elkies28.K28C241.rawData := by simp [Elkies28.K28C241.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum979 (mem241 Elkies28.K28Z000.datum979 hm0) ⟨48396, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum980 (mem241 Elkies28.K28Z000.datum980 hm1) ⟨48397, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum981 (mem241 Elkies28.K28Z000.datum981 hm2) ⟨48398, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141734

namespace Row141735
local instance : Fact (Nat.Prime 591113) := ⟨Elkies28.K28Z000.datum985.prime⟩
noncomputable def split : SplitData 591113 where
  t0 := Elkies28.K28Z000.datum985.translatedRoot
  t1 := Elkies28.K28Z000.datum986.translatedRoot
  t2 := Elkies28.K28Z000.datum987.translatedRoot
  exponent := Elkies28.K28Z000.datum985.exponent
  root0 := Elkies28.K28Z000.datum985.root
  root1 := Elkies28.K28Z000.datum986.root
  root2 := Elkies28.K28Z000.datum987.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141735)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48402, by decide⟩ ⟨48403, by decide⟩ ⟨48404, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141735) = [(48402, 2), (48403, 2), (48404, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum985 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum986 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum987 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum985 (mem242 Elkies28.K28Z000.datum985 hm0) ⟨48402, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum986 (mem242 Elkies28.K28Z000.datum986 hm1) ⟨48403, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum987 (mem242 Elkies28.K28Z000.datum987 hm2) ⟨48404, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141735

namespace Row141736
local instance : Fact (Nat.Prime 591163) := ⟨Elkies28.K28Z000.datum991.prime⟩
noncomputable def split : SplitData 591163 where
  t0 := Elkies28.K28Z000.datum991.translatedRoot
  t1 := Elkies28.K28Z000.datum992.translatedRoot
  t2 := Elkies28.K28Z000.datum993.translatedRoot
  exponent := Elkies28.K28Z000.datum991.exponent
  root0 := Elkies28.K28Z000.datum991.root
  root1 := Elkies28.K28Z000.datum992.root
  root2 := Elkies28.K28Z000.datum993.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141736)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48408, by decide⟩ ⟨48409, by decide⟩ ⟨48410, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141736) = [(48408, 2), (48409, 2), (48410, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum991 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum992 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum993 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum991 (mem242 Elkies28.K28Z000.datum991 hm0) ⟨48408, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum992 (mem242 Elkies28.K28Z000.datum992 hm1) ⟨48409, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum993 (mem242 Elkies28.K28Z000.datum993 hm2) ⟨48410, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141736

namespace Row141737
local instance : Fact (Nat.Prime 591259) := ⟨Elkies28.K28Z000.datum997.prime⟩
noncomputable def split : SplitData 591259 where
  t0 := Elkies28.K28Z000.datum997.translatedRoot
  t1 := Elkies28.K28Z000.datum998.translatedRoot
  t2 := Elkies28.K28Z000.datum999.translatedRoot
  exponent := Elkies28.K28Z000.datum997.exponent
  root0 := Elkies28.K28Z000.datum997.root
  root1 := Elkies28.K28Z000.datum998.root
  root2 := Elkies28.K28Z000.datum999.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141737)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48414, by decide⟩ ⟨48415, by decide⟩ ⟨48416, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141737) = [(48414, 2), (48415, 2), (48416, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum997 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum998 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum999 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum997 (mem242 Elkies28.K28Z000.datum997 hm0) ⟨48414, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum998 (mem242 Elkies28.K28Z000.datum998 hm1) ⟨48415, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum999 (mem242 Elkies28.K28Z000.datum999 hm2) ⟨48416, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141737

namespace Row141738
local instance : Fact (Nat.Prime 591317) := ⟨Elkies28.K28Z001.datum002.prime⟩
noncomputable def split : SplitData 591317 where
  t0 := Elkies28.K28Z001.datum002.translatedRoot
  t1 := Elkies28.K28Z001.datum003.translatedRoot
  t2 := Elkies28.K28Z001.datum004.translatedRoot
  exponent := Elkies28.K28Z001.datum002.exponent
  root0 := Elkies28.K28Z001.datum002.root
  root1 := Elkies28.K28Z001.datum003.root
  root2 := Elkies28.K28Z001.datum004.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141738)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48419, by decide⟩ ⟨48420, by decide⟩ ⟨48421, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141738) = [(48419, 2), (48420, 2), (48421, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum002 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum003 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum004 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum002 (mem242 Elkies28.K28Z001.datum002 hm0) ⟨48419, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum003 (mem242 Elkies28.K28Z001.datum003 hm1) ⟨48420, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum004 (mem242 Elkies28.K28Z001.datum004 hm2) ⟨48421, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141738

namespace Row141739
local instance : Fact (Nat.Prime 591599) := ⟨Elkies28.K28Z001.datum013.prime⟩
noncomputable def split : SplitData 591599 where
  t0 := Elkies28.K28Z001.datum013.translatedRoot
  t1 := Elkies28.K28Z001.datum014.translatedRoot
  t2 := Elkies28.K28Z001.datum015.translatedRoot
  exponent := Elkies28.K28Z001.datum013.exponent
  root0 := Elkies28.K28Z001.datum013.root
  root1 := Elkies28.K28Z001.datum014.root
  root2 := Elkies28.K28Z001.datum015.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141739)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48430, by decide⟩ ⟨48431, by decide⟩ ⟨48432, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141739) = [(48430, 2), (48431, 2), (48432, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum013 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum014 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum015 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum013 (mem242 Elkies28.K28Z001.datum013 hm0) ⟨48430, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum014 (mem242 Elkies28.K28Z001.datum014 hm1) ⟨48431, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum015 (mem242 Elkies28.K28Z001.datum015 hm2) ⟨48432, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141739

namespace Row141740
local instance : Fact (Nat.Prime 591751) := ⟨Elkies28.K28Z001.datum022.prime⟩
noncomputable def split : SplitData 591751 where
  t0 := Elkies28.K28Z001.datum022.translatedRoot
  t1 := Elkies28.K28Z001.datum023.translatedRoot
  t2 := Elkies28.K28Z001.datum024.translatedRoot
  exponent := Elkies28.K28Z001.datum022.exponent
  root0 := Elkies28.K28Z001.datum022.root
  root1 := Elkies28.K28Z001.datum023.root
  root2 := Elkies28.K28Z001.datum024.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141740)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48439, by decide⟩ ⟨48440, by decide⟩ ⟨48441, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141740) = [(48439, 2), (48440, 2), (48441, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum022 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum023 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum024 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum022 (mem242 Elkies28.K28Z001.datum022 hm0) ⟨48439, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum023 (mem242 Elkies28.K28Z001.datum023 hm1) ⟨48440, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum024 (mem242 Elkies28.K28Z001.datum024 hm2) ⟨48441, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141740

namespace Row141741
local instance : Fact (Nat.Prime 591959) := ⟨Elkies28.K28Z001.datum031.prime⟩
noncomputable def split : SplitData 591959 where
  t0 := Elkies28.K28Z001.datum031.translatedRoot
  t1 := Elkies28.K28Z001.datum032.translatedRoot
  t2 := Elkies28.K28Z001.datum033.translatedRoot
  exponent := Elkies28.K28Z001.datum031.exponent
  root0 := Elkies28.K28Z001.datum031.root
  root1 := Elkies28.K28Z001.datum032.root
  root2 := Elkies28.K28Z001.datum033.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141741)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48448, by decide⟩ ⟨48449, by decide⟩ ⟨48450, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141741) = [(48448, 2), (48449, 2), (48450, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum031 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum032 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum033 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum031 (mem242 Elkies28.K28Z001.datum031 hm0) ⟨48448, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum032 (mem242 Elkies28.K28Z001.datum032 hm1) ⟨48449, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum033 (mem242 Elkies28.K28Z001.datum033 hm2) ⟨48450, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141741

namespace Row141742
local instance : Fact (Nat.Prime 592061) := ⟨Elkies28.K28Z001.datum037.prime⟩
noncomputable def split : SplitData 592061 where
  t0 := Elkies28.K28Z001.datum037.translatedRoot
  t1 := Elkies28.K28Z001.datum038.translatedRoot
  t2 := Elkies28.K28Z001.datum039.translatedRoot
  exponent := Elkies28.K28Z001.datum037.exponent
  root0 := Elkies28.K28Z001.datum037.root
  root1 := Elkies28.K28Z001.datum038.root
  root2 := Elkies28.K28Z001.datum039.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141742)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48454, by decide⟩ ⟨48455, by decide⟩ ⟨48456, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141742) = [(48454, 2), (48455, 2), (48456, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum037 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum038 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum039 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum037 (mem242 Elkies28.K28Z001.datum037 hm0) ⟨48454, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum038 (mem242 Elkies28.K28Z001.datum038 hm1) ⟨48455, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum039 (mem242 Elkies28.K28Z001.datum039 hm2) ⟨48456, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141742

namespace Row141743
local instance : Fact (Nat.Prime 592129) := ⟨Elkies28.K28Z001.datum041.prime⟩
noncomputable def split : SplitData 592129 where
  t0 := Elkies28.K28Z001.datum041.translatedRoot
  t1 := Elkies28.K28Z001.datum042.translatedRoot
  t2 := Elkies28.K28Z001.datum043.translatedRoot
  exponent := Elkies28.K28Z001.datum041.exponent
  root0 := Elkies28.K28Z001.datum041.root
  root1 := Elkies28.K28Z001.datum042.root
  root2 := Elkies28.K28Z001.datum043.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141743)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48458, by decide⟩ ⟨48459, by decide⟩ ⟨48460, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141743) = [(48458, 2), (48459, 2), (48460, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum041 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum042 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum043 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum041 (mem242 Elkies28.K28Z001.datum041 hm0) ⟨48458, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum042 (mem242 Elkies28.K28Z001.datum042 hm1) ⟨48459, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum043 (mem242 Elkies28.K28Z001.datum043 hm2) ⟨48460, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141743

namespace Row141744
local instance : Fact (Nat.Prime 592157) := ⟨Elkies28.K28Z001.datum045.prime⟩
noncomputable def split : SplitData 592157 where
  t0 := Elkies28.K28Z001.datum045.translatedRoot
  t1 := Elkies28.K28Z001.datum046.translatedRoot
  t2 := Elkies28.K28Z001.datum047.translatedRoot
  exponent := Elkies28.K28Z001.datum045.exponent
  root0 := Elkies28.K28Z001.datum045.root
  root1 := Elkies28.K28Z001.datum046.root
  root2 := Elkies28.K28Z001.datum047.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141744)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48462, by decide⟩ ⟨48463, by decide⟩ ⟨48464, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141744) = [(48462, 2), (48463, 2), (48464, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum045 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum046 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum047 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum045 (mem242 Elkies28.K28Z001.datum045 hm0) ⟨48462, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum046 (mem242 Elkies28.K28Z001.datum046 hm1) ⟨48463, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum047 (mem242 Elkies28.K28Z001.datum047 hm2) ⟨48464, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141744

namespace Row141745
local instance : Fact (Nat.Prime 592261) := ⟨Elkies28.K28Z001.datum053.prime⟩
noncomputable def split : SplitData 592261 where
  t0 := Elkies28.K28Z001.datum053.translatedRoot
  t1 := Elkies28.K28Z001.datum054.translatedRoot
  t2 := Elkies28.K28Z001.datum055.translatedRoot
  exponent := Elkies28.K28Z001.datum053.exponent
  root0 := Elkies28.K28Z001.datum053.root
  root1 := Elkies28.K28Z001.datum054.root
  root2 := Elkies28.K28Z001.datum055.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141745)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48470, by decide⟩ ⟨48471, by decide⟩ ⟨48472, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141745) = [(48470, 2), (48471, 2), (48472, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum053 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum054 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum055 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum053 (mem242 Elkies28.K28Z001.datum053 hm0) ⟨48470, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum054 (mem242 Elkies28.K28Z001.datum054 hm1) ⟨48471, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum055 (mem242 Elkies28.K28Z001.datum055 hm2) ⟨48472, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141745

namespace Row141746
local instance : Fact (Nat.Prime 592289) := ⟨Elkies28.K28Z001.datum056.prime⟩
noncomputable def split : SplitData 592289 where
  t0 := Elkies28.K28Z001.datum056.translatedRoot
  t1 := Elkies28.K28Z001.datum057.translatedRoot
  t2 := Elkies28.K28Z001.datum058.translatedRoot
  exponent := Elkies28.K28Z001.datum056.exponent
  root0 := Elkies28.K28Z001.datum056.root
  root1 := Elkies28.K28Z001.datum057.root
  root2 := Elkies28.K28Z001.datum058.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141746)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48473, by decide⟩ ⟨48474, by decide⟩ ⟨48475, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141746) = [(48473, 2), (48474, 2), (48475, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum056 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum057 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum058 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum056 (mem242 Elkies28.K28Z001.datum056 hm0) ⟨48473, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum057 (mem242 Elkies28.K28Z001.datum057 hm1) ⟨48474, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum058 (mem242 Elkies28.K28Z001.datum058 hm2) ⟨48475, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141746

namespace Row141747
local instance : Fact (Nat.Prime 592387) := ⟨Elkies28.K28Z001.datum066.prime⟩
noncomputable def split : SplitData 592387 where
  t0 := Elkies28.K28Z001.datum066.translatedRoot
  t1 := Elkies28.K28Z001.datum067.translatedRoot
  t2 := Elkies28.K28Z001.datum068.translatedRoot
  exponent := Elkies28.K28Z001.datum066.exponent
  root0 := Elkies28.K28Z001.datum066.root
  root1 := Elkies28.K28Z001.datum067.root
  root2 := Elkies28.K28Z001.datum068.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141747)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48483, by decide⟩ ⟨48484, by decide⟩ ⟨48485, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141747) = [(48483, 2), (48484, 2), (48485, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum066 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum067 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum068 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum066 (mem242 Elkies28.K28Z001.datum066 hm0) ⟨48483, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum067 (mem242 Elkies28.K28Z001.datum067 hm1) ⟨48484, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum068 (mem242 Elkies28.K28Z001.datum068 hm2) ⟨48485, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141747

def part000 : List (Fin 149155) := [rowFin 141648, rowFin 141649, rowFin 141650, rowFin 141651, rowFin 141652, rowFin 141653, rowFin 141654, rowFin 141655, rowFin 141656, rowFin 141657]

def part001 : List (Fin 149155) := [rowFin 141658, rowFin 141659, rowFin 141660, rowFin 141661, rowFin 141662, rowFin 141663, rowFin 141664, rowFin 141665, rowFin 141666, rowFin 141667]

def part002 : List (Fin 149155) := [rowFin 141668, rowFin 141669, rowFin 141670, rowFin 141671, rowFin 141672, rowFin 141673, rowFin 141674, rowFin 141675, rowFin 141676, rowFin 141677]

def part003 : List (Fin 149155) := [rowFin 141678, rowFin 141679, rowFin 141680, rowFin 141681, rowFin 141682, rowFin 141683, rowFin 141684, rowFin 141685, rowFin 141686, rowFin 141687]

def part004 : List (Fin 149155) := [rowFin 141688, rowFin 141689, rowFin 141690, rowFin 141691, rowFin 141692, rowFin 141693, rowFin 141694, rowFin 141695, rowFin 141696, rowFin 141697]

def part005 : List (Fin 149155) := [rowFin 141698, rowFin 141699, rowFin 141700, rowFin 141701, rowFin 141702, rowFin 141703, rowFin 141704, rowFin 141705, rowFin 141706, rowFin 141707]

def part006 : List (Fin 149155) := [rowFin 141708, rowFin 141709, rowFin 141710, rowFin 141711, rowFin 141712, rowFin 141713, rowFin 141714, rowFin 141715, rowFin 141716, rowFin 141717]

def part007 : List (Fin 149155) := [rowFin 141718, rowFin 141719, rowFin 141720, rowFin 141721, rowFin 141722, rowFin 141723, rowFin 141724, rowFin 141725, rowFin 141726, rowFin 141727]

def part008 : List (Fin 149155) := [rowFin 141728, rowFin 141729, rowFin 141730, rowFin 141731, rowFin 141732, rowFin 141733, rowFin 141734, rowFin 141735, rowFin 141736, rowFin 141737]

def part009 : List (Fin 149155) := [rowFin 141738, rowFin 141739, rowFin 141740, rowFin 141741, rowFin 141742, rowFin 141743, rowFin 141744, rowFin 141745, rowFin 141746, rowFin 141747]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141648.done (And.intro Row141649.done (And.intro Row141650.done (And.intro Row141651.done (And.intro Row141652.done (And.intro Row141653.done (And.intro Row141654.done (And.intro Row141655.done (And.intro Row141656.done (Row141657.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141658.done (And.intro Row141659.done (And.intro Row141660.done (And.intro Row141661.done (And.intro Row141662.done (And.intro Row141663.done (And.intro Row141664.done (And.intro Row141665.done (And.intro Row141666.done (Row141667.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141668.done (And.intro Row141669.done (And.intro Row141670.done (And.intro Row141671.done (And.intro Row141672.done (And.intro Row141673.done (And.intro Row141674.done (And.intro Row141675.done (And.intro Row141676.done (Row141677.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141678.done (And.intro Row141679.done (And.intro Row141680.done (And.intro Row141681.done (And.intro Row141682.done (And.intro Row141683.done (And.intro Row141684.done (And.intro Row141685.done (And.intro Row141686.done (Row141687.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141688.done (And.intro Row141689.done (And.intro Row141690.done (And.intro Row141691.done (And.intro Row141692.done (And.intro Row141693.done (And.intro Row141694.done (And.intro Row141695.done (And.intro Row141696.done (Row141697.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141698.done (And.intro Row141699.done (And.intro Row141700.done (And.intro Row141701.done (And.intro Row141702.done (And.intro Row141703.done (And.intro Row141704.done (And.intro Row141705.done (And.intro Row141706.done (Row141707.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141708.done (And.intro Row141709.done (And.intro Row141710.done (And.intro Row141711.done (And.intro Row141712.done (And.intro Row141713.done (And.intro Row141714.done (And.intro Row141715.done (And.intro Row141716.done (Row141717.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141718.done (And.intro Row141719.done (And.intro Row141720.done (And.intro Row141721.done (And.intro Row141722.done (And.intro Row141723.done (And.intro Row141724.done (And.intro Row141725.done (And.intro Row141726.done (Row141727.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141728.done (And.intro Row141729.done (And.intro Row141730.done (And.intro Row141731.done (And.intro Row141732.done (And.intro Row141733.done (And.intro Row141734.done (And.intro Row141735.done (And.intro Row141736.done (Row141737.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141738.done (And.intro Row141739.done (And.intro Row141740.done (And.intro Row141741.done (And.intro Row141742.done (And.intro Row141743.done (And.intro Row141744.done (And.intro Row141745.done (And.intro Row141746.done (Row141747.done)))))))))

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
end Elkies28.ScalarShards.G081
