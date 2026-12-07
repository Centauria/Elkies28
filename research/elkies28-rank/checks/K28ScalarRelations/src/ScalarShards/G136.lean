import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Z033

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G136
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem404 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C404.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N006.rawData,
    Elkies28.K28T00N050.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))

private lemma mem405 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C405.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N006.rawData,
    Elkies28.K28T00N050.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))

private lemma mem406 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C406.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N006.rawData,
    Elkies28.K28T00N050.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr h)))))))))))))

private lemma mem407 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C407.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N006.rawData,
    Elkies28.K28T00N050.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr h))))))))))))

namespace Row147148
local instance : Fact (Nat.Prime 1032799) := ⟨Elkies28.K28Z033.datum396.prime⟩
noncomputable def split : SplitData 1032799 where
  t0 := Elkies28.K28Z033.datum396.translatedRoot
  t1 := Elkies28.K28Z033.datum397.translatedRoot
  t2 := Elkies28.K28Z033.datum398.translatedRoot
  exponent := Elkies28.K28Z033.datum396.exponent
  root0 := Elkies28.K28Z033.datum396.root
  root1 := Elkies28.K28Z033.datum397.root
  root2 := Elkies28.K28Z033.datum398.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147148)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80813, by decide⟩ ⟨80814, by decide⟩ ⟨80815, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147148) = [(80813, 2), (80814, 2), (80815, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum396 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum397 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum398 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum396 (mem404 Elkies28.K28Z033.datum396 hm0) ⟨80813, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum397 (mem404 Elkies28.K28Z033.datum397 hm1) ⟨80814, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum398 (mem404 Elkies28.K28Z033.datum398 hm2) ⟨80815, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147148

namespace Row147149
local instance : Fact (Nat.Prime 1032881) := ⟨Elkies28.K28Z033.datum404.prime⟩
noncomputable def split : SplitData 1032881 where
  t0 := Elkies28.K28Z033.datum404.translatedRoot
  t1 := Elkies28.K28Z033.datum405.translatedRoot
  t2 := Elkies28.K28Z033.datum406.translatedRoot
  exponent := Elkies28.K28Z033.datum404.exponent
  root0 := Elkies28.K28Z033.datum404.root
  root1 := Elkies28.K28Z033.datum405.root
  root2 := Elkies28.K28Z033.datum406.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147149)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80821, by decide⟩ ⟨80822, by decide⟩ ⟨80823, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147149) = [(80821, 2), (80822, 2), (80823, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum404 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum405 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum406 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum404 (mem404 Elkies28.K28Z033.datum404 hm0) ⟨80821, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum405 (mem404 Elkies28.K28Z033.datum405 hm1) ⟨80822, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum406 (mem404 Elkies28.K28Z033.datum406 hm2) ⟨80823, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147149

namespace Row147150
local instance : Fact (Nat.Prime 1032901) := ⟨Elkies28.K28Z033.datum408.prime⟩
noncomputable def split : SplitData 1032901 where
  t0 := Elkies28.K28Z033.datum408.translatedRoot
  t1 := Elkies28.K28Z033.datum409.translatedRoot
  t2 := Elkies28.K28Z033.datum410.translatedRoot
  exponent := Elkies28.K28Z033.datum408.exponent
  root0 := Elkies28.K28Z033.datum408.root
  root1 := Elkies28.K28Z033.datum409.root
  root2 := Elkies28.K28Z033.datum410.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147150)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80825, by decide⟩ ⟨80826, by decide⟩ ⟨80827, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147150) = [(80825, 2), (80826, 2), (80827, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum408 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum409 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum410 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum408 (mem404 Elkies28.K28Z033.datum408 hm0) ⟨80825, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum409 (mem404 Elkies28.K28Z033.datum409 hm1) ⟨80826, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum410 (mem404 Elkies28.K28Z033.datum410 hm2) ⟨80827, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147150

namespace Row147151
local instance : Fact (Nat.Prime 1032961) := ⟨Elkies28.K28Z033.datum413.prime⟩
noncomputable def split : SplitData 1032961 where
  t0 := Elkies28.K28Z033.datum413.translatedRoot
  t1 := Elkies28.K28Z033.datum414.translatedRoot
  t2 := Elkies28.K28Z033.datum415.translatedRoot
  exponent := Elkies28.K28Z033.datum413.exponent
  root0 := Elkies28.K28Z033.datum413.root
  root1 := Elkies28.K28Z033.datum414.root
  root2 := Elkies28.K28Z033.datum415.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147151)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80830, by decide⟩ ⟨80831, by decide⟩ ⟨80832, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147151) = [(80830, 2), (80831, 2), (80832, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum413 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum414 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum415 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum413 (mem404 Elkies28.K28Z033.datum413 hm0) ⟨80830, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum414 (mem404 Elkies28.K28Z033.datum414 hm1) ⟨80831, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum415 (mem404 Elkies28.K28Z033.datum415 hm2) ⟨80832, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147151

namespace Row147152
local instance : Fact (Nat.Prime 1033007) := ⟨Elkies28.K28Z033.datum416.prime⟩
noncomputable def split : SplitData 1033007 where
  t0 := Elkies28.K28Z033.datum416.translatedRoot
  t1 := Elkies28.K28Z033.datum417.translatedRoot
  t2 := Elkies28.K28Z033.datum418.translatedRoot
  exponent := Elkies28.K28Z033.datum416.exponent
  root0 := Elkies28.K28Z033.datum416.root
  root1 := Elkies28.K28Z033.datum417.root
  root2 := Elkies28.K28Z033.datum418.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147152)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80833, by decide⟩ ⟨80834, by decide⟩ ⟨80835, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147152) = [(80833, 2), (80834, 2), (80835, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum416 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum417 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum418 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum416 (mem404 Elkies28.K28Z033.datum416 hm0) ⟨80833, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum417 (mem404 Elkies28.K28Z033.datum417 hm1) ⟨80834, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum418 (mem404 Elkies28.K28Z033.datum418 hm2) ⟨80835, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147152

namespace Row147153
local instance : Fact (Nat.Prime 1033057) := ⟨Elkies28.K28Z033.datum420.prime⟩
noncomputable def split : SplitData 1033057 where
  t0 := Elkies28.K28Z033.datum420.translatedRoot
  t1 := Elkies28.K28Z033.datum421.translatedRoot
  t2 := Elkies28.K28Z033.datum422.translatedRoot
  exponent := Elkies28.K28Z033.datum420.exponent
  root0 := Elkies28.K28Z033.datum420.root
  root1 := Elkies28.K28Z033.datum421.root
  root2 := Elkies28.K28Z033.datum422.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147153)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80837, by decide⟩ ⟨80838, by decide⟩ ⟨80839, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147153) = [(80837, 2), (80838, 2), (80839, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum420 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum421 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum422 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum420 (mem404 Elkies28.K28Z033.datum420 hm0) ⟨80837, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum421 (mem404 Elkies28.K28Z033.datum421 hm1) ⟨80838, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum422 (mem404 Elkies28.K28Z033.datum422 hm2) ⟨80839, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147153

namespace Row147154
local instance : Fact (Nat.Prime 1033297) := ⟨Elkies28.K28Z033.datum431.prime⟩
noncomputable def split : SplitData 1033297 where
  t0 := Elkies28.K28Z033.datum431.translatedRoot
  t1 := Elkies28.K28Z033.datum432.translatedRoot
  t2 := Elkies28.K28Z033.datum433.translatedRoot
  exponent := Elkies28.K28Z033.datum431.exponent
  root0 := Elkies28.K28Z033.datum431.root
  root1 := Elkies28.K28Z033.datum432.root
  root2 := Elkies28.K28Z033.datum433.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147154)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80848, by decide⟩ ⟨80849, by decide⟩ ⟨80850, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147154) = [(80848, 2), (80849, 2), (80850, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum431 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum432 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum433 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum431 (mem404 Elkies28.K28Z033.datum431 hm0) ⟨80848, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum432 (mem404 Elkies28.K28Z033.datum432 hm1) ⟨80849, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum433 (mem404 Elkies28.K28Z033.datum433 hm2) ⟨80850, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147154

namespace Row147155
local instance : Fact (Nat.Prime 1033309) := ⟨Elkies28.K28Z033.datum435.prime⟩
noncomputable def split : SplitData 1033309 where
  t0 := Elkies28.K28Z033.datum435.translatedRoot
  t1 := Elkies28.K28Z033.datum436.translatedRoot
  t2 := Elkies28.K28Z033.datum437.translatedRoot
  exponent := Elkies28.K28Z033.datum435.exponent
  root0 := Elkies28.K28Z033.datum435.root
  root1 := Elkies28.K28Z033.datum436.root
  root2 := Elkies28.K28Z033.datum437.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147155)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80852, by decide⟩ ⟨80853, by decide⟩ ⟨80854, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147155) = [(80852, 2), (80853, 2), (80854, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum435 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum436 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum437 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum435 (mem404 Elkies28.K28Z033.datum435 hm0) ⟨80852, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum436 (mem404 Elkies28.K28Z033.datum436 hm1) ⟨80853, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum437 (mem404 Elkies28.K28Z033.datum437 hm2) ⟨80854, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147155

namespace Row147156
local instance : Fact (Nat.Prime 1033349) := ⟨Elkies28.K28Z033.datum440.prime⟩
noncomputable def split : SplitData 1033349 where
  t0 := Elkies28.K28Z033.datum440.translatedRoot
  t1 := Elkies28.K28Z033.datum441.translatedRoot
  t2 := Elkies28.K28Z033.datum442.translatedRoot
  exponent := Elkies28.K28Z033.datum440.exponent
  root0 := Elkies28.K28Z033.datum440.root
  root1 := Elkies28.K28Z033.datum441.root
  root2 := Elkies28.K28Z033.datum442.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147156)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80857, by decide⟩ ⟨80858, by decide⟩ ⟨80859, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147156) = [(80857, 2), (80858, 2), (80859, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum440 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum441 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum442 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum440 (mem404 Elkies28.K28Z033.datum440 hm0) ⟨80857, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum441 (mem404 Elkies28.K28Z033.datum441 hm1) ⟨80858, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum442 (mem404 Elkies28.K28Z033.datum442 hm2) ⟨80859, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147156

namespace Row147157
local instance : Fact (Nat.Prime 1033381) := ⟨Elkies28.K28Z033.datum445.prime⟩
noncomputable def split : SplitData 1033381 where
  t0 := Elkies28.K28Z033.datum445.translatedRoot
  t1 := Elkies28.K28Z033.datum446.translatedRoot
  t2 := Elkies28.K28Z033.datum447.translatedRoot
  exponent := Elkies28.K28Z033.datum445.exponent
  root0 := Elkies28.K28Z033.datum445.root
  root1 := Elkies28.K28Z033.datum446.root
  root2 := Elkies28.K28Z033.datum447.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147157)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80862, by decide⟩ ⟨80863, by decide⟩ ⟨80864, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147157) = [(80862, 2), (80863, 2), (80864, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum445 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum446 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum447 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum445 (mem404 Elkies28.K28Z033.datum445 hm0) ⟨80862, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum446 (mem404 Elkies28.K28Z033.datum446 hm1) ⟨80863, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum447 (mem404 Elkies28.K28Z033.datum447 hm2) ⟨80864, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147157

namespace Row147158
local instance : Fact (Nat.Prime 1033421) := ⟨Elkies28.K28Z033.datum448.prime⟩
noncomputable def split : SplitData 1033421 where
  t0 := Elkies28.K28Z033.datum448.translatedRoot
  t1 := Elkies28.K28Z033.datum449.translatedRoot
  t2 := Elkies28.K28Z033.datum450.translatedRoot
  exponent := Elkies28.K28Z033.datum448.exponent
  root0 := Elkies28.K28Z033.datum448.root
  root1 := Elkies28.K28Z033.datum449.root
  root2 := Elkies28.K28Z033.datum450.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147158)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80865, by decide⟩ ⟨80866, by decide⟩ ⟨80867, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147158) = [(80865, 2), (80866, 2), (80867, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum448 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum449 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum450 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum448 (mem404 Elkies28.K28Z033.datum448 hm0) ⟨80865, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum449 (mem404 Elkies28.K28Z033.datum449 hm1) ⟨80866, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum450 (mem404 Elkies28.K28Z033.datum450 hm2) ⟨80867, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147158

namespace Row147159
local instance : Fact (Nat.Prime 1033427) := ⟨Elkies28.K28Z033.datum452.prime⟩
noncomputable def split : SplitData 1033427 where
  t0 := Elkies28.K28Z033.datum452.translatedRoot
  t1 := Elkies28.K28Z033.datum453.translatedRoot
  t2 := Elkies28.K28Z033.datum454.translatedRoot
  exponent := Elkies28.K28Z033.datum452.exponent
  root0 := Elkies28.K28Z033.datum452.root
  root1 := Elkies28.K28Z033.datum453.root
  root2 := Elkies28.K28Z033.datum454.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147159)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80869, by decide⟩ ⟨80870, by decide⟩ ⟨80871, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147159) = [(80869, 2), (80870, 2), (80871, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum452 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum453 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum454 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum452 (mem404 Elkies28.K28Z033.datum452 hm0) ⟨80869, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum453 (mem404 Elkies28.K28Z033.datum453 hm1) ⟨80870, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum454 (mem404 Elkies28.K28Z033.datum454 hm2) ⟨80871, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147159

namespace Row147160
local instance : Fact (Nat.Prime 1033441) := ⟨Elkies28.K28Z033.datum455.prime⟩
noncomputable def split : SplitData 1033441 where
  t0 := Elkies28.K28Z033.datum455.translatedRoot
  t1 := Elkies28.K28Z033.datum456.translatedRoot
  t2 := Elkies28.K28Z033.datum457.translatedRoot
  exponent := Elkies28.K28Z033.datum455.exponent
  root0 := Elkies28.K28Z033.datum455.root
  root1 := Elkies28.K28Z033.datum456.root
  root2 := Elkies28.K28Z033.datum457.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147160)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80872, by decide⟩ ⟨80873, by decide⟩ ⟨80874, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147160) = [(80872, 2), (80873, 2), (80874, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum455 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum456 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum457 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum455 (mem404 Elkies28.K28Z033.datum455 hm0) ⟨80872, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum456 (mem404 Elkies28.K28Z033.datum456 hm1) ⟨80873, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum457 (mem404 Elkies28.K28Z033.datum457 hm2) ⟨80874, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147160

namespace Row147161
local instance : Fact (Nat.Prime 1033469) := ⟨Elkies28.K28Z033.datum460.prime⟩
noncomputable def split : SplitData 1033469 where
  t0 := Elkies28.K28Z033.datum460.translatedRoot
  t1 := Elkies28.K28Z033.datum461.translatedRoot
  t2 := Elkies28.K28Z033.datum462.translatedRoot
  exponent := Elkies28.K28Z033.datum460.exponent
  root0 := Elkies28.K28Z033.datum460.root
  root1 := Elkies28.K28Z033.datum461.root
  root2 := Elkies28.K28Z033.datum462.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147161)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80877, by decide⟩ ⟨80878, by decide⟩ ⟨80879, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147161) = [(80877, 2), (80878, 2), (80879, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum460 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum461 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum462 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum460 (mem404 Elkies28.K28Z033.datum460 hm0) ⟨80877, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum461 (mem404 Elkies28.K28Z033.datum461 hm1) ⟨80878, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum462 (mem404 Elkies28.K28Z033.datum462 hm2) ⟨80879, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147161

namespace Row147162
local instance : Fact (Nat.Prime 1033489) := ⟨Elkies28.K28Z033.datum463.prime⟩
noncomputable def split : SplitData 1033489 where
  t0 := Elkies28.K28Z033.datum463.translatedRoot
  t1 := Elkies28.K28Z033.datum464.translatedRoot
  t2 := Elkies28.K28Z033.datum465.translatedRoot
  exponent := Elkies28.K28Z033.datum463.exponent
  root0 := Elkies28.K28Z033.datum463.root
  root1 := Elkies28.K28Z033.datum464.root
  root2 := Elkies28.K28Z033.datum465.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147162)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80880, by decide⟩ ⟨80881, by decide⟩ ⟨80882, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147162) = [(80880, 2), (80881, 2), (80882, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum463 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum464 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum465 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum463 (mem404 Elkies28.K28Z033.datum463 hm0) ⟨80880, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum464 (mem404 Elkies28.K28Z033.datum464 hm1) ⟨80881, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum465 (mem404 Elkies28.K28Z033.datum465 hm2) ⟨80882, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147162

namespace Row147163
local instance : Fact (Nat.Prime 1033537) := ⟨Elkies28.K28Z033.datum468.prime⟩
noncomputable def split : SplitData 1033537 where
  t0 := Elkies28.K28Z033.datum468.translatedRoot
  t1 := Elkies28.K28Z033.datum469.translatedRoot
  t2 := Elkies28.K28Z033.datum470.translatedRoot
  exponent := Elkies28.K28Z033.datum468.exponent
  root0 := Elkies28.K28Z033.datum468.root
  root1 := Elkies28.K28Z033.datum469.root
  root2 := Elkies28.K28Z033.datum470.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147163)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80885, by decide⟩ ⟨80886, by decide⟩ ⟨80887, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147163) = [(80885, 2), (80886, 2), (80887, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum468 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum469 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum470 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum468 (mem404 Elkies28.K28Z033.datum468 hm0) ⟨80885, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum469 (mem404 Elkies28.K28Z033.datum469 hm1) ⟨80886, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum470 (mem404 Elkies28.K28Z033.datum470 hm2) ⟨80887, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147163

namespace Row147164
local instance : Fact (Nat.Prime 1033567) := ⟨Elkies28.K28Z033.datum473.prime⟩
noncomputable def split : SplitData 1033567 where
  t0 := Elkies28.K28Z033.datum473.translatedRoot
  t1 := Elkies28.K28Z033.datum474.translatedRoot
  t2 := Elkies28.K28Z033.datum475.translatedRoot
  exponent := Elkies28.K28Z033.datum473.exponent
  root0 := Elkies28.K28Z033.datum473.root
  root1 := Elkies28.K28Z033.datum474.root
  root2 := Elkies28.K28Z033.datum475.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147164)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80890, by decide⟩ ⟨80891, by decide⟩ ⟨80892, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147164) = [(80890, 2), (80891, 2), (80892, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum473 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum474 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum475 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum473 (mem404 Elkies28.K28Z033.datum473 hm0) ⟨80890, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum474 (mem404 Elkies28.K28Z033.datum474 hm1) ⟨80891, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum475 (mem404 Elkies28.K28Z033.datum475 hm2) ⟨80892, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147164

namespace Row147165
local instance : Fact (Nat.Prime 1033741) := ⟨Elkies28.K28Z033.datum478.prime⟩
noncomputable def split : SplitData 1033741 where
  t0 := Elkies28.K28Z033.datum478.translatedRoot
  t1 := Elkies28.K28Z033.datum479.translatedRoot
  t2 := Elkies28.K28Z033.datum480.translatedRoot
  exponent := Elkies28.K28Z033.datum478.exponent
  root0 := Elkies28.K28Z033.datum478.root
  root1 := Elkies28.K28Z033.datum479.root
  root2 := Elkies28.K28Z033.datum480.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147165)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80895, by decide⟩ ⟨80896, by decide⟩ ⟨80897, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147165) = [(80895, 2), (80896, 2), (80897, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum478 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum479 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum480 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum478 (mem404 Elkies28.K28Z033.datum478 hm0) ⟨80895, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum479 (mem404 Elkies28.K28Z033.datum479 hm1) ⟨80896, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum480 (mem404 Elkies28.K28Z033.datum480 hm2) ⟨80897, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147165

namespace Row147166
local instance : Fact (Nat.Prime 1033759) := ⟨Elkies28.K28Z033.datum482.prime⟩
noncomputable def split : SplitData 1033759 where
  t0 := Elkies28.K28Z033.datum482.translatedRoot
  t1 := Elkies28.K28Z033.datum483.translatedRoot
  t2 := Elkies28.K28Z033.datum484.translatedRoot
  exponent := Elkies28.K28Z033.datum482.exponent
  root0 := Elkies28.K28Z033.datum482.root
  root1 := Elkies28.K28Z033.datum483.root
  root2 := Elkies28.K28Z033.datum484.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147166)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80899, by decide⟩ ⟨80900, by decide⟩ ⟨80901, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147166) = [(80899, 2), (80900, 2), (80901, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum482 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum483 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum484 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum482 (mem404 Elkies28.K28Z033.datum482 hm0) ⟨80899, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum483 (mem404 Elkies28.K28Z033.datum483 hm1) ⟨80900, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum484 (mem404 Elkies28.K28Z033.datum484 hm2) ⟨80901, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147166

namespace Row147167
local instance : Fact (Nat.Prime 1033777) := ⟨Elkies28.K28Z033.datum485.prime⟩
noncomputable def split : SplitData 1033777 where
  t0 := Elkies28.K28Z033.datum485.translatedRoot
  t1 := Elkies28.K28Z033.datum486.translatedRoot
  t2 := Elkies28.K28Z033.datum487.translatedRoot
  exponent := Elkies28.K28Z033.datum485.exponent
  root0 := Elkies28.K28Z033.datum485.root
  root1 := Elkies28.K28Z033.datum486.root
  root2 := Elkies28.K28Z033.datum487.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147167)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80902, by decide⟩ ⟨80903, by decide⟩ ⟨80904, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147167) = [(80902, 2), (80903, 2), (80904, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum485 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum486 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum487 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum485 (mem404 Elkies28.K28Z033.datum485 hm0) ⟨80902, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum486 (mem404 Elkies28.K28Z033.datum486 hm1) ⟨80903, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum487 (mem404 Elkies28.K28Z033.datum487 hm2) ⟨80904, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147167

namespace Row147168
local instance : Fact (Nat.Prime 1033829) := ⟨Elkies28.K28Z033.datum492.prime⟩
noncomputable def split : SplitData 1033829 where
  t0 := Elkies28.K28Z033.datum492.translatedRoot
  t1 := Elkies28.K28Z033.datum493.translatedRoot
  t2 := Elkies28.K28Z033.datum494.translatedRoot
  exponent := Elkies28.K28Z033.datum492.exponent
  root0 := Elkies28.K28Z033.datum492.root
  root1 := Elkies28.K28Z033.datum493.root
  root2 := Elkies28.K28Z033.datum494.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147168)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80909, by decide⟩ ⟨80910, by decide⟩ ⟨80911, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147168) = [(80909, 2), (80910, 2), (80911, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum492 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum493 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum494 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum492 (mem404 Elkies28.K28Z033.datum492 hm0) ⟨80909, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum493 (mem404 Elkies28.K28Z033.datum493 hm1) ⟨80910, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum494 (mem404 Elkies28.K28Z033.datum494 hm2) ⟨80911, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147168

namespace Row147169
local instance : Fact (Nat.Prime 1034147) := ⟨Elkies28.K28Z033.datum506.prime⟩
noncomputable def split : SplitData 1034147 where
  t0 := Elkies28.K28Z033.datum506.translatedRoot
  t1 := Elkies28.K28Z033.datum507.translatedRoot
  t2 := Elkies28.K28Z033.datum508.translatedRoot
  exponent := Elkies28.K28Z033.datum506.exponent
  root0 := Elkies28.K28Z033.datum506.root
  root1 := Elkies28.K28Z033.datum507.root
  root2 := Elkies28.K28Z033.datum508.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147169)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80923, by decide⟩ ⟨80924, by decide⟩ ⟨80925, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147169) = [(80923, 2), (80924, 2), (80925, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum506 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum507 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum508 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum506 (mem404 Elkies28.K28Z033.datum506 hm0) ⟨80923, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum507 (mem404 Elkies28.K28Z033.datum507 hm1) ⟨80924, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum508 (mem404 Elkies28.K28Z033.datum508 hm2) ⟨80925, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147169

namespace Row147170
local instance : Fact (Nat.Prime 1034167) := ⟨Elkies28.K28Z033.datum509.prime⟩
noncomputable def split : SplitData 1034167 where
  t0 := Elkies28.K28Z033.datum509.translatedRoot
  t1 := Elkies28.K28Z033.datum510.translatedRoot
  t2 := Elkies28.K28Z033.datum511.translatedRoot
  exponent := Elkies28.K28Z033.datum509.exponent
  root0 := Elkies28.K28Z033.datum509.root
  root1 := Elkies28.K28Z033.datum510.root
  root2 := Elkies28.K28Z033.datum511.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147170)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80926, by decide⟩ ⟨80927, by decide⟩ ⟨80928, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147170) = [(80926, 2), (80927, 2), (80928, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum509 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum510 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum511 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum509 (mem404 Elkies28.K28Z033.datum509 hm0) ⟨80926, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum510 (mem404 Elkies28.K28Z033.datum510 hm1) ⟨80927, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum511 (mem404 Elkies28.K28Z033.datum511 hm2) ⟨80928, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147170

namespace Row147171
local instance : Fact (Nat.Prime 1034183) := ⟨Elkies28.K28Z033.datum514.prime⟩
noncomputable def split : SplitData 1034183 where
  t0 := Elkies28.K28Z033.datum514.translatedRoot
  t1 := Elkies28.K28Z033.datum515.translatedRoot
  t2 := Elkies28.K28Z033.datum516.translatedRoot
  exponent := Elkies28.K28Z033.datum514.exponent
  root0 := Elkies28.K28Z033.datum514.root
  root1 := Elkies28.K28Z033.datum515.root
  root2 := Elkies28.K28Z033.datum516.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147171)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80931, by decide⟩ ⟨80932, by decide⟩ ⟨80933, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147171) = [(80931, 2), (80932, 2), (80933, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum514 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum515 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum516 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum514 (mem404 Elkies28.K28Z033.datum514 hm0) ⟨80931, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum515 (mem404 Elkies28.K28Z033.datum515 hm1) ⟨80932, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum516 (mem404 Elkies28.K28Z033.datum516 hm2) ⟨80933, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147171

namespace Row147172
local instance : Fact (Nat.Prime 1034309) := ⟨Elkies28.K28Z033.datum526.prime⟩
noncomputable def split : SplitData 1034309 where
  t0 := Elkies28.K28Z033.datum526.translatedRoot
  t1 := Elkies28.K28Z033.datum527.translatedRoot
  t2 := Elkies28.K28Z033.datum528.translatedRoot
  exponent := Elkies28.K28Z033.datum526.exponent
  root0 := Elkies28.K28Z033.datum526.root
  root1 := Elkies28.K28Z033.datum527.root
  root2 := Elkies28.K28Z033.datum528.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147172)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80943, by decide⟩ ⟨80944, by decide⟩ ⟨80945, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147172) = [(80943, 2), (80944, 2), (80945, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum526 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum527 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum528 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum526 (mem404 Elkies28.K28Z033.datum526 hm0) ⟨80943, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum527 (mem404 Elkies28.K28Z033.datum527 hm1) ⟨80944, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum528 (mem404 Elkies28.K28Z033.datum528 hm2) ⟨80945, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147172

namespace Row147173
local instance : Fact (Nat.Prime 1034419) := ⟨Elkies28.K28Z033.datum531.prime⟩
noncomputable def split : SplitData 1034419 where
  t0 := Elkies28.K28Z033.datum531.translatedRoot
  t1 := Elkies28.K28Z033.datum532.translatedRoot
  t2 := Elkies28.K28Z033.datum533.translatedRoot
  exponent := Elkies28.K28Z033.datum531.exponent
  root0 := Elkies28.K28Z033.datum531.root
  root1 := Elkies28.K28Z033.datum532.root
  root2 := Elkies28.K28Z033.datum533.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147173)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80948, by decide⟩ ⟨80949, by decide⟩ ⟨80950, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147173) = [(80948, 2), (80949, 2), (80950, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum531 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum532 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum533 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum531 (mem404 Elkies28.K28Z033.datum531 hm0) ⟨80948, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum532 (mem404 Elkies28.K28Z033.datum532 hm1) ⟨80949, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum533 (mem404 Elkies28.K28Z033.datum533 hm2) ⟨80950, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147173

namespace Row147174
local instance : Fact (Nat.Prime 1034513) := ⟨Elkies28.K28Z033.datum537.prime⟩
noncomputable def split : SplitData 1034513 where
  t0 := Elkies28.K28Z033.datum537.translatedRoot
  t1 := Elkies28.K28Z033.datum538.translatedRoot
  t2 := Elkies28.K28Z033.datum539.translatedRoot
  exponent := Elkies28.K28Z033.datum537.exponent
  root0 := Elkies28.K28Z033.datum537.root
  root1 := Elkies28.K28Z033.datum538.root
  root2 := Elkies28.K28Z033.datum539.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147174)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80954, by decide⟩ ⟨80955, by decide⟩ ⟨80956, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147174) = [(80954, 2), (80955, 2), (80956, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum537 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum538 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum539 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum537 (mem404 Elkies28.K28Z033.datum537 hm0) ⟨80954, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum538 (mem404 Elkies28.K28Z033.datum538 hm1) ⟨80955, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum539 (mem404 Elkies28.K28Z033.datum539 hm2) ⟨80956, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147174

namespace Row147175
local instance : Fact (Nat.Prime 1034791) := ⟨Elkies28.K28Z033.datum552.prime⟩
noncomputable def split : SplitData 1034791 where
  t0 := Elkies28.K28Z033.datum552.translatedRoot
  t1 := Elkies28.K28Z033.datum553.translatedRoot
  t2 := Elkies28.K28Z033.datum554.translatedRoot
  exponent := Elkies28.K28Z033.datum552.exponent
  root0 := Elkies28.K28Z033.datum552.root
  root1 := Elkies28.K28Z033.datum553.root
  root2 := Elkies28.K28Z033.datum554.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147175)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80969, by decide⟩ ⟨80970, by decide⟩ ⟨80971, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147175) = [(80969, 2), (80970, 2), (80971, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum552 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum553 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum554 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum552 (mem404 Elkies28.K28Z033.datum552 hm0) ⟨80969, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum553 (mem404 Elkies28.K28Z033.datum553 hm1) ⟨80970, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum554 (mem404 Elkies28.K28Z033.datum554 hm2) ⟨80971, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147175

namespace Row147176
local instance : Fact (Nat.Prime 1034867) := ⟨Elkies28.K28Z033.datum560.prime⟩
noncomputable def split : SplitData 1034867 where
  t0 := Elkies28.K28Z033.datum560.translatedRoot
  t1 := Elkies28.K28Z033.datum561.translatedRoot
  t2 := Elkies28.K28Z033.datum562.translatedRoot
  exponent := Elkies28.K28Z033.datum560.exponent
  root0 := Elkies28.K28Z033.datum560.root
  root1 := Elkies28.K28Z033.datum561.root
  root2 := Elkies28.K28Z033.datum562.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147176)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80977, by decide⟩ ⟨80978, by decide⟩ ⟨80979, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147176) = [(80977, 2), (80978, 2), (80979, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum560 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum561 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum562 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum560 (mem404 Elkies28.K28Z033.datum560 hm0) ⟨80977, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum561 (mem404 Elkies28.K28Z033.datum561 hm1) ⟨80978, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum562 (mem404 Elkies28.K28Z033.datum562 hm2) ⟨80979, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147176

namespace Row147177
local instance : Fact (Nat.Prime 1035007) := ⟨Elkies28.K28Z033.datum567.prime⟩
noncomputable def split : SplitData 1035007 where
  t0 := Elkies28.K28Z033.datum567.translatedRoot
  t1 := Elkies28.K28Z033.datum568.translatedRoot
  t2 := Elkies28.K28Z033.datum569.translatedRoot
  exponent := Elkies28.K28Z033.datum567.exponent
  root0 := Elkies28.K28Z033.datum567.root
  root1 := Elkies28.K28Z033.datum568.root
  root2 := Elkies28.K28Z033.datum569.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147177)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80984, by decide⟩ ⟨80985, by decide⟩ ⟨80986, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147177) = [(80984, 2), (80985, 2), (80986, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum567 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum568 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum569 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum567 (mem404 Elkies28.K28Z033.datum567 hm0) ⟨80984, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum568 (mem404 Elkies28.K28Z033.datum568 hm1) ⟨80985, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum569 (mem404 Elkies28.K28Z033.datum569 hm2) ⟨80986, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147177

namespace Row147178
local instance : Fact (Nat.Prime 1035107) := ⟨Elkies28.K28Z033.datum574.prime⟩
noncomputable def split : SplitData 1035107 where
  t0 := Elkies28.K28Z033.datum574.translatedRoot
  t1 := Elkies28.K28Z033.datum575.translatedRoot
  t2 := Elkies28.K28Z033.datum576.translatedRoot
  exponent := Elkies28.K28Z033.datum574.exponent
  root0 := Elkies28.K28Z033.datum574.root
  root1 := Elkies28.K28Z033.datum575.root
  root2 := Elkies28.K28Z033.datum576.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147178)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80991, by decide⟩ ⟨80992, by decide⟩ ⟨80993, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147178) = [(80991, 2), (80992, 2), (80993, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum574 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum575 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum576 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum574 (mem404 Elkies28.K28Z033.datum574 hm0) ⟨80991, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum575 (mem404 Elkies28.K28Z033.datum575 hm1) ⟨80992, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum576 (mem404 Elkies28.K28Z033.datum576 hm2) ⟨80993, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147178

namespace Row147179
local instance : Fact (Nat.Prime 1035211) := ⟨Elkies28.K28Z033.datum582.prime⟩
noncomputable def split : SplitData 1035211 where
  t0 := Elkies28.K28Z033.datum582.translatedRoot
  t1 := Elkies28.K28Z033.datum583.translatedRoot
  t2 := Elkies28.K28Z033.datum584.translatedRoot
  exponent := Elkies28.K28Z033.datum582.exponent
  root0 := Elkies28.K28Z033.datum582.root
  root1 := Elkies28.K28Z033.datum583.root
  root2 := Elkies28.K28Z033.datum584.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147179)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨80999, by decide⟩ ⟨81000, by decide⟩ ⟨81001, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147179) = [(80999, 2), (81000, 2), (81001, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum582 ∈ Elkies28.K28C404.rawData := by simp [Elkies28.K28C404.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum583 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum584 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum582 (mem404 Elkies28.K28Z033.datum582 hm0) ⟨80999, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum583 (mem405 Elkies28.K28Z033.datum583 hm1) ⟨81000, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum584 (mem405 Elkies28.K28Z033.datum584 hm2) ⟨81001, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147179

namespace Row147180
local instance : Fact (Nat.Prime 1035263) := ⟨Elkies28.K28Z033.datum588.prime⟩
noncomputable def split : SplitData 1035263 where
  t0 := Elkies28.K28Z033.datum588.translatedRoot
  t1 := Elkies28.K28Z033.datum589.translatedRoot
  t2 := Elkies28.K28Z033.datum590.translatedRoot
  exponent := Elkies28.K28Z033.datum588.exponent
  root0 := Elkies28.K28Z033.datum588.root
  root1 := Elkies28.K28Z033.datum589.root
  root2 := Elkies28.K28Z033.datum590.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147180)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81005, by decide⟩ ⟨81006, by decide⟩ ⟨81007, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147180) = [(81005, 2), (81006, 2), (81007, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum588 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum589 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum590 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum588 (mem405 Elkies28.K28Z033.datum588 hm0) ⟨81005, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum589 (mem405 Elkies28.K28Z033.datum589 hm1) ⟨81006, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum590 (mem405 Elkies28.K28Z033.datum590 hm2) ⟨81007, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147180

namespace Row147181
local instance : Fact (Nat.Prime 1035547) := ⟨Elkies28.K28Z033.datum602.prime⟩
noncomputable def split : SplitData 1035547 where
  t0 := Elkies28.K28Z033.datum602.translatedRoot
  t1 := Elkies28.K28Z033.datum603.translatedRoot
  t2 := Elkies28.K28Z033.datum604.translatedRoot
  exponent := Elkies28.K28Z033.datum602.exponent
  root0 := Elkies28.K28Z033.datum602.root
  root1 := Elkies28.K28Z033.datum603.root
  root2 := Elkies28.K28Z033.datum604.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147181)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81019, by decide⟩ ⟨81020, by decide⟩ ⟨81021, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147181) = [(81019, 2), (81020, 2), (81021, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum602 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum603 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum604 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum602 (mem405 Elkies28.K28Z033.datum602 hm0) ⟨81019, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum603 (mem405 Elkies28.K28Z033.datum603 hm1) ⟨81020, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum604 (mem405 Elkies28.K28Z033.datum604 hm2) ⟨81021, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147181

namespace Row147182
local instance : Fact (Nat.Prime 1035659) := ⟨Elkies28.K28Z033.datum609.prime⟩
noncomputable def split : SplitData 1035659 where
  t0 := Elkies28.K28Z033.datum609.translatedRoot
  t1 := Elkies28.K28Z033.datum610.translatedRoot
  t2 := Elkies28.K28Z033.datum611.translatedRoot
  exponent := Elkies28.K28Z033.datum609.exponent
  root0 := Elkies28.K28Z033.datum609.root
  root1 := Elkies28.K28Z033.datum610.root
  root2 := Elkies28.K28Z033.datum611.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147182)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81026, by decide⟩ ⟨81027, by decide⟩ ⟨81028, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147182) = [(81026, 2), (81027, 2), (81028, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum609 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum610 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum611 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum609 (mem405 Elkies28.K28Z033.datum609 hm0) ⟨81026, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum610 (mem405 Elkies28.K28Z033.datum610 hm1) ⟨81027, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum611 (mem405 Elkies28.K28Z033.datum611 hm2) ⟨81028, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147182

namespace Row147183
local instance : Fact (Nat.Prime 1035733) := ⟨Elkies28.K28Z033.datum613.prime⟩
noncomputable def split : SplitData 1035733 where
  t0 := Elkies28.K28Z033.datum613.translatedRoot
  t1 := Elkies28.K28Z033.datum614.translatedRoot
  t2 := Elkies28.K28Z033.datum615.translatedRoot
  exponent := Elkies28.K28Z033.datum613.exponent
  root0 := Elkies28.K28Z033.datum613.root
  root1 := Elkies28.K28Z033.datum614.root
  root2 := Elkies28.K28Z033.datum615.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147183)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81030, by decide⟩ ⟨81031, by decide⟩ ⟨81032, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147183) = [(81030, 2), (81031, 2), (81032, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum613 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum614 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum615 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum613 (mem405 Elkies28.K28Z033.datum613 hm0) ⟨81030, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum614 (mem405 Elkies28.K28Z033.datum614 hm1) ⟨81031, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum615 (mem405 Elkies28.K28Z033.datum615 hm2) ⟨81032, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147183

namespace Row147184
local instance : Fact (Nat.Prime 1035743) := ⟨Elkies28.K28Z033.datum616.prime⟩
noncomputable def split : SplitData 1035743 where
  t0 := Elkies28.K28Z033.datum616.translatedRoot
  t1 := Elkies28.K28Z033.datum617.translatedRoot
  t2 := Elkies28.K28Z033.datum618.translatedRoot
  exponent := Elkies28.K28Z033.datum616.exponent
  root0 := Elkies28.K28Z033.datum616.root
  root1 := Elkies28.K28Z033.datum617.root
  root2 := Elkies28.K28Z033.datum618.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147184)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81033, by decide⟩ ⟨81034, by decide⟩ ⟨81035, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147184) = [(81033, 2), (81034, 2), (81035, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum616 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum617 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum618 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum616 (mem405 Elkies28.K28Z033.datum616 hm0) ⟨81033, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum617 (mem405 Elkies28.K28Z033.datum617 hm1) ⟨81034, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum618 (mem405 Elkies28.K28Z033.datum618 hm2) ⟨81035, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147184

namespace Row147185
local instance : Fact (Nat.Prime 1035761) := ⟨Elkies28.K28Z033.datum619.prime⟩
noncomputable def split : SplitData 1035761 where
  t0 := Elkies28.K28Z033.datum619.translatedRoot
  t1 := Elkies28.K28Z033.datum620.translatedRoot
  t2 := Elkies28.K28Z033.datum621.translatedRoot
  exponent := Elkies28.K28Z033.datum619.exponent
  root0 := Elkies28.K28Z033.datum619.root
  root1 := Elkies28.K28Z033.datum620.root
  root2 := Elkies28.K28Z033.datum621.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147185)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81036, by decide⟩ ⟨81037, by decide⟩ ⟨81038, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147185) = [(81036, 2), (81037, 2), (81038, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum619 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum620 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum621 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum619 (mem405 Elkies28.K28Z033.datum619 hm0) ⟨81036, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum620 (mem405 Elkies28.K28Z033.datum620 hm1) ⟨81037, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum621 (mem405 Elkies28.K28Z033.datum621 hm2) ⟨81038, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147185

namespace Row147186
local instance : Fact (Nat.Prime 1035829) := ⟨Elkies28.K28Z033.datum624.prime⟩
noncomputable def split : SplitData 1035829 where
  t0 := Elkies28.K28Z033.datum624.translatedRoot
  t1 := Elkies28.K28Z033.datum625.translatedRoot
  t2 := Elkies28.K28Z033.datum626.translatedRoot
  exponent := Elkies28.K28Z033.datum624.exponent
  root0 := Elkies28.K28Z033.datum624.root
  root1 := Elkies28.K28Z033.datum625.root
  root2 := Elkies28.K28Z033.datum626.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147186)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81041, by decide⟩ ⟨81042, by decide⟩ ⟨81043, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147186) = [(81041, 2), (81042, 2), (81043, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum624 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum625 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum626 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum624 (mem405 Elkies28.K28Z033.datum624 hm0) ⟨81041, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum625 (mem405 Elkies28.K28Z033.datum625 hm1) ⟨81042, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum626 (mem405 Elkies28.K28Z033.datum626 hm2) ⟨81043, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147186

namespace Row147187
local instance : Fact (Nat.Prime 1035893) := ⟨Elkies28.K28Z033.datum628.prime⟩
noncomputable def split : SplitData 1035893 where
  t0 := Elkies28.K28Z033.datum628.translatedRoot
  t1 := Elkies28.K28Z033.datum629.translatedRoot
  t2 := Elkies28.K28Z033.datum630.translatedRoot
  exponent := Elkies28.K28Z033.datum628.exponent
  root0 := Elkies28.K28Z033.datum628.root
  root1 := Elkies28.K28Z033.datum629.root
  root2 := Elkies28.K28Z033.datum630.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147187)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81045, by decide⟩ ⟨81046, by decide⟩ ⟨81047, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147187) = [(81045, 2), (81046, 2), (81047, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum628 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum629 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum630 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum628 (mem405 Elkies28.K28Z033.datum628 hm0) ⟨81045, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum629 (mem405 Elkies28.K28Z033.datum629 hm1) ⟨81046, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum630 (mem405 Elkies28.K28Z033.datum630 hm2) ⟨81047, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147187

namespace Row147188
local instance : Fact (Nat.Prime 1035953) := ⟨Elkies28.K28Z033.datum631.prime⟩
noncomputable def split : SplitData 1035953 where
  t0 := Elkies28.K28Z033.datum631.translatedRoot
  t1 := Elkies28.K28Z033.datum632.translatedRoot
  t2 := Elkies28.K28Z033.datum633.translatedRoot
  exponent := Elkies28.K28Z033.datum631.exponent
  root0 := Elkies28.K28Z033.datum631.root
  root1 := Elkies28.K28Z033.datum632.root
  root2 := Elkies28.K28Z033.datum633.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147188)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81048, by decide⟩ ⟨81049, by decide⟩ ⟨81050, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147188) = [(81048, 2), (81049, 2), (81050, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum631 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum632 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum633 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum631 (mem405 Elkies28.K28Z033.datum631 hm0) ⟨81048, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum632 (mem405 Elkies28.K28Z033.datum632 hm1) ⟨81049, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum633 (mem405 Elkies28.K28Z033.datum633 hm2) ⟨81050, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147188

namespace Row147189
local instance : Fact (Nat.Prime 1035959) := ⟨Elkies28.K28Z033.datum634.prime⟩
noncomputable def split : SplitData 1035959 where
  t0 := Elkies28.K28Z033.datum634.translatedRoot
  t1 := Elkies28.K28Z033.datum635.translatedRoot
  t2 := Elkies28.K28Z033.datum636.translatedRoot
  exponent := Elkies28.K28Z033.datum634.exponent
  root0 := Elkies28.K28Z033.datum634.root
  root1 := Elkies28.K28Z033.datum635.root
  root2 := Elkies28.K28Z033.datum636.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147189)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81051, by decide⟩ ⟨81052, by decide⟩ ⟨81053, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147189) = [(81051, 2), (81052, 2), (81053, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum634 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum635 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum636 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum634 (mem405 Elkies28.K28Z033.datum634 hm0) ⟨81051, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum635 (mem405 Elkies28.K28Z033.datum635 hm1) ⟨81052, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum636 (mem405 Elkies28.K28Z033.datum636 hm2) ⟨81053, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147189

namespace Row147190
local instance : Fact (Nat.Prime 1036067) := ⟨Elkies28.K28Z033.datum640.prime⟩
noncomputable def split : SplitData 1036067 where
  t0 := Elkies28.K28Z033.datum640.translatedRoot
  t1 := Elkies28.K28Z033.datum641.translatedRoot
  t2 := Elkies28.K28Z033.datum642.translatedRoot
  exponent := Elkies28.K28Z033.datum640.exponent
  root0 := Elkies28.K28Z033.datum640.root
  root1 := Elkies28.K28Z033.datum641.root
  root2 := Elkies28.K28Z033.datum642.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147190)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81057, by decide⟩ ⟨81058, by decide⟩ ⟨81059, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147190) = [(81057, 2), (81058, 2), (81059, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum640 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum641 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum642 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum640 (mem405 Elkies28.K28Z033.datum640 hm0) ⟨81057, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum641 (mem405 Elkies28.K28Z033.datum641 hm1) ⟨81058, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum642 (mem405 Elkies28.K28Z033.datum642 hm2) ⟨81059, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147190

namespace Row147191
local instance : Fact (Nat.Prime 1036129) := ⟨Elkies28.K28Z033.datum646.prime⟩
noncomputable def split : SplitData 1036129 where
  t0 := Elkies28.K28Z033.datum646.translatedRoot
  t1 := Elkies28.K28Z033.datum647.translatedRoot
  t2 := Elkies28.K28Z033.datum648.translatedRoot
  exponent := Elkies28.K28Z033.datum646.exponent
  root0 := Elkies28.K28Z033.datum646.root
  root1 := Elkies28.K28Z033.datum647.root
  root2 := Elkies28.K28Z033.datum648.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147191)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81063, by decide⟩ ⟨81064, by decide⟩ ⟨81065, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147191) = [(81063, 2), (81064, 2), (81065, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum646 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum647 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum648 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum646 (mem405 Elkies28.K28Z033.datum646 hm0) ⟨81063, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum647 (mem405 Elkies28.K28Z033.datum647 hm1) ⟨81064, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum648 (mem405 Elkies28.K28Z033.datum648 hm2) ⟨81065, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147191

namespace Row147192
local instance : Fact (Nat.Prime 1036183) := ⟨Elkies28.K28Z033.datum649.prime⟩
noncomputable def split : SplitData 1036183 where
  t0 := Elkies28.K28Z033.datum649.translatedRoot
  t1 := Elkies28.K28Z033.datum650.translatedRoot
  t2 := Elkies28.K28Z033.datum651.translatedRoot
  exponent := Elkies28.K28Z033.datum649.exponent
  root0 := Elkies28.K28Z033.datum649.root
  root1 := Elkies28.K28Z033.datum650.root
  root2 := Elkies28.K28Z033.datum651.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147192)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81066, by decide⟩ ⟨81067, by decide⟩ ⟨81068, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147192) = [(81066, 2), (81067, 2), (81068, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum649 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum650 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum651 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum649 (mem405 Elkies28.K28Z033.datum649 hm0) ⟨81066, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum650 (mem405 Elkies28.K28Z033.datum650 hm1) ⟨81067, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum651 (mem405 Elkies28.K28Z033.datum651 hm2) ⟨81068, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147192

namespace Row147193
local instance : Fact (Nat.Prime 1036247) := ⟨Elkies28.K28Z033.datum652.prime⟩
noncomputable def split : SplitData 1036247 where
  t0 := Elkies28.K28Z033.datum652.translatedRoot
  t1 := Elkies28.K28Z033.datum653.translatedRoot
  t2 := Elkies28.K28Z033.datum654.translatedRoot
  exponent := Elkies28.K28Z033.datum652.exponent
  root0 := Elkies28.K28Z033.datum652.root
  root1 := Elkies28.K28Z033.datum653.root
  root2 := Elkies28.K28Z033.datum654.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147193)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81069, by decide⟩ ⟨81070, by decide⟩ ⟨81071, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147193) = [(81069, 2), (81070, 2), (81071, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum652 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum653 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum654 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum652 (mem405 Elkies28.K28Z033.datum652 hm0) ⟨81069, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum653 (mem405 Elkies28.K28Z033.datum653 hm1) ⟨81070, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum654 (mem405 Elkies28.K28Z033.datum654 hm2) ⟨81071, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147193

namespace Row147194
local instance : Fact (Nat.Prime 1036319) := ⟨Elkies28.K28Z033.datum660.prime⟩
noncomputable def split : SplitData 1036319 where
  t0 := Elkies28.K28Z033.datum660.translatedRoot
  t1 := Elkies28.K28Z033.datum661.translatedRoot
  t2 := Elkies28.K28Z033.datum662.translatedRoot
  exponent := Elkies28.K28Z033.datum660.exponent
  root0 := Elkies28.K28Z033.datum660.root
  root1 := Elkies28.K28Z033.datum661.root
  root2 := Elkies28.K28Z033.datum662.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147194)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81077, by decide⟩ ⟨81078, by decide⟩ ⟨81079, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147194) = [(81077, 2), (81078, 2), (81079, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum660 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum661 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum662 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum660 (mem405 Elkies28.K28Z033.datum660 hm0) ⟨81077, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum661 (mem405 Elkies28.K28Z033.datum661 hm1) ⟨81078, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum662 (mem405 Elkies28.K28Z033.datum662 hm2) ⟨81079, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147194

namespace Row147195
local instance : Fact (Nat.Prime 1036411) := ⟨Elkies28.K28Z033.datum669.prime⟩
noncomputable def split : SplitData 1036411 where
  t0 := Elkies28.K28Z033.datum669.translatedRoot
  t1 := Elkies28.K28Z033.datum670.translatedRoot
  t2 := Elkies28.K28Z033.datum671.translatedRoot
  exponent := Elkies28.K28Z033.datum669.exponent
  root0 := Elkies28.K28Z033.datum669.root
  root1 := Elkies28.K28Z033.datum670.root
  root2 := Elkies28.K28Z033.datum671.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147195)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81086, by decide⟩ ⟨81087, by decide⟩ ⟨81088, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147195) = [(81086, 2), (81087, 2), (81088, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum669 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum670 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum671 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum669 (mem405 Elkies28.K28Z033.datum669 hm0) ⟨81086, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum670 (mem405 Elkies28.K28Z033.datum670 hm1) ⟨81087, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum671 (mem405 Elkies28.K28Z033.datum671 hm2) ⟨81088, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147195

namespace Row147196
local instance : Fact (Nat.Prime 1036613) := ⟨Elkies28.K28Z033.datum677.prime⟩
noncomputable def split : SplitData 1036613 where
  t0 := Elkies28.K28Z033.datum677.translatedRoot
  t1 := Elkies28.K28Z033.datum678.translatedRoot
  t2 := Elkies28.K28Z033.datum679.translatedRoot
  exponent := Elkies28.K28Z033.datum677.exponent
  root0 := Elkies28.K28Z033.datum677.root
  root1 := Elkies28.K28Z033.datum678.root
  root2 := Elkies28.K28Z033.datum679.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147196)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81094, by decide⟩ ⟨81095, by decide⟩ ⟨81096, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147196) = [(81094, 2), (81095, 2), (81096, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum677 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum678 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum679 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum677 (mem405 Elkies28.K28Z033.datum677 hm0) ⟨81094, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum678 (mem405 Elkies28.K28Z033.datum678 hm1) ⟨81095, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum679 (mem405 Elkies28.K28Z033.datum679 hm2) ⟨81096, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147196

namespace Row147197
local instance : Fact (Nat.Prime 1036619) := ⟨Elkies28.K28Z033.datum680.prime⟩
noncomputable def split : SplitData 1036619 where
  t0 := Elkies28.K28Z033.datum680.translatedRoot
  t1 := Elkies28.K28Z033.datum681.translatedRoot
  t2 := Elkies28.K28Z033.datum682.translatedRoot
  exponent := Elkies28.K28Z033.datum680.exponent
  root0 := Elkies28.K28Z033.datum680.root
  root1 := Elkies28.K28Z033.datum681.root
  root2 := Elkies28.K28Z033.datum682.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147197)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81097, by decide⟩ ⟨81098, by decide⟩ ⟨81099, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147197) = [(81097, 2), (81098, 2), (81099, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum680 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum681 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum682 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum680 (mem405 Elkies28.K28Z033.datum680 hm0) ⟨81097, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum681 (mem405 Elkies28.K28Z033.datum681 hm1) ⟨81098, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum682 (mem405 Elkies28.K28Z033.datum682 hm2) ⟨81099, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147197

namespace Row147198
local instance : Fact (Nat.Prime 1036669) := ⟨Elkies28.K28Z033.datum685.prime⟩
noncomputable def split : SplitData 1036669 where
  t0 := Elkies28.K28Z033.datum685.translatedRoot
  t1 := Elkies28.K28Z033.datum686.translatedRoot
  t2 := Elkies28.K28Z033.datum687.translatedRoot
  exponent := Elkies28.K28Z033.datum685.exponent
  root0 := Elkies28.K28Z033.datum685.root
  root1 := Elkies28.K28Z033.datum686.root
  root2 := Elkies28.K28Z033.datum687.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147198)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81102, by decide⟩ ⟨81103, by decide⟩ ⟨81104, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147198) = [(81102, 2), (81103, 2), (81104, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum685 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum686 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum687 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum685 (mem405 Elkies28.K28Z033.datum685 hm0) ⟨81102, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum686 (mem405 Elkies28.K28Z033.datum686 hm1) ⟨81103, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum687 (mem405 Elkies28.K28Z033.datum687 hm2) ⟨81104, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147198

namespace Row147199
local instance : Fact (Nat.Prime 1036681) := ⟨Elkies28.K28Z033.datum688.prime⟩
noncomputable def split : SplitData 1036681 where
  t0 := Elkies28.K28Z033.datum688.translatedRoot
  t1 := Elkies28.K28Z033.datum689.translatedRoot
  t2 := Elkies28.K28Z033.datum690.translatedRoot
  exponent := Elkies28.K28Z033.datum688.exponent
  root0 := Elkies28.K28Z033.datum688.root
  root1 := Elkies28.K28Z033.datum689.root
  root2 := Elkies28.K28Z033.datum690.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147199)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81105, by decide⟩ ⟨81106, by decide⟩ ⟨81107, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147199) = [(81105, 2), (81106, 2), (81107, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum688 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum689 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum690 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum688 (mem405 Elkies28.K28Z033.datum688 hm0) ⟨81105, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum689 (mem405 Elkies28.K28Z033.datum689 hm1) ⟨81106, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum690 (mem405 Elkies28.K28Z033.datum690 hm2) ⟨81107, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147199

namespace Row147200
local instance : Fact (Nat.Prime 1036747) := ⟨Elkies28.K28Z033.datum692.prime⟩
noncomputable def split : SplitData 1036747 where
  t0 := Elkies28.K28Z033.datum692.translatedRoot
  t1 := Elkies28.K28Z033.datum693.translatedRoot
  t2 := Elkies28.K28Z033.datum694.translatedRoot
  exponent := Elkies28.K28Z033.datum692.exponent
  root0 := Elkies28.K28Z033.datum692.root
  root1 := Elkies28.K28Z033.datum693.root
  root2 := Elkies28.K28Z033.datum694.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147200)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81109, by decide⟩ ⟨81110, by decide⟩ ⟨81111, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147200) = [(81109, 2), (81110, 2), (81111, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum692 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum693 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum694 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum692 (mem405 Elkies28.K28Z033.datum692 hm0) ⟨81109, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum693 (mem405 Elkies28.K28Z033.datum693 hm1) ⟨81110, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum694 (mem405 Elkies28.K28Z033.datum694 hm2) ⟨81111, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147200

namespace Row147201
local instance : Fact (Nat.Prime 1036799) := ⟨Elkies28.K28Z033.datum699.prime⟩
noncomputable def split : SplitData 1036799 where
  t0 := Elkies28.K28Z033.datum699.translatedRoot
  t1 := Elkies28.K28Z033.datum700.translatedRoot
  t2 := Elkies28.K28Z033.datum701.translatedRoot
  exponent := Elkies28.K28Z033.datum699.exponent
  root0 := Elkies28.K28Z033.datum699.root
  root1 := Elkies28.K28Z033.datum700.root
  root2 := Elkies28.K28Z033.datum701.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147201)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81116, by decide⟩ ⟨81117, by decide⟩ ⟨81118, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147201) = [(81116, 2), (81117, 2), (81118, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum699 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum700 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum701 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum699 (mem405 Elkies28.K28Z033.datum699 hm0) ⟨81116, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum700 (mem405 Elkies28.K28Z033.datum700 hm1) ⟨81117, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum701 (mem405 Elkies28.K28Z033.datum701 hm2) ⟨81118, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147201

namespace Row147202
local instance : Fact (Nat.Prime 1036829) := ⟨Elkies28.K28Z033.datum702.prime⟩
noncomputable def split : SplitData 1036829 where
  t0 := Elkies28.K28Z033.datum702.translatedRoot
  t1 := Elkies28.K28Z033.datum703.translatedRoot
  t2 := Elkies28.K28Z033.datum704.translatedRoot
  exponent := Elkies28.K28Z033.datum702.exponent
  root0 := Elkies28.K28Z033.datum702.root
  root1 := Elkies28.K28Z033.datum703.root
  root2 := Elkies28.K28Z033.datum704.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147202)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81119, by decide⟩ ⟨81120, by decide⟩ ⟨81121, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147202) = [(81119, 2), (81120, 2), (81121, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum702 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum703 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum704 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum702 (mem405 Elkies28.K28Z033.datum702 hm0) ⟨81119, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum703 (mem405 Elkies28.K28Z033.datum703 hm1) ⟨81120, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum704 (mem405 Elkies28.K28Z033.datum704 hm2) ⟨81121, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147202

namespace Row147203
local instance : Fact (Nat.Prime 1036831) := ⟨Elkies28.K28Z033.datum705.prime⟩
noncomputable def split : SplitData 1036831 where
  t0 := Elkies28.K28Z033.datum705.translatedRoot
  t1 := Elkies28.K28Z033.datum706.translatedRoot
  t2 := Elkies28.K28Z033.datum707.translatedRoot
  exponent := Elkies28.K28Z033.datum705.exponent
  root0 := Elkies28.K28Z033.datum705.root
  root1 := Elkies28.K28Z033.datum706.root
  root2 := Elkies28.K28Z033.datum707.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147203)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81122, by decide⟩ ⟨81123, by decide⟩ ⟨81124, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147203) = [(81122, 2), (81123, 2), (81124, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum705 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum706 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum707 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum705 (mem405 Elkies28.K28Z033.datum705 hm0) ⟨81122, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum706 (mem405 Elkies28.K28Z033.datum706 hm1) ⟨81123, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum707 (mem405 Elkies28.K28Z033.datum707 hm2) ⟨81124, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147203

namespace Row147204
local instance : Fact (Nat.Prime 1036951) := ⟨Elkies28.K28Z033.datum714.prime⟩
noncomputable def split : SplitData 1036951 where
  t0 := Elkies28.K28Z033.datum714.translatedRoot
  t1 := Elkies28.K28Z033.datum715.translatedRoot
  t2 := Elkies28.K28Z033.datum716.translatedRoot
  exponent := Elkies28.K28Z033.datum714.exponent
  root0 := Elkies28.K28Z033.datum714.root
  root1 := Elkies28.K28Z033.datum715.root
  root2 := Elkies28.K28Z033.datum716.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147204)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81131, by decide⟩ ⟨81132, by decide⟩ ⟨81133, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147204) = [(81131, 2), (81132, 2), (81133, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum714 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum715 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum716 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum714 (mem405 Elkies28.K28Z033.datum714 hm0) ⟨81131, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum715 (mem405 Elkies28.K28Z033.datum715 hm1) ⟨81132, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum716 (mem405 Elkies28.K28Z033.datum716 hm2) ⟨81133, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147204

namespace Row147205
local instance : Fact (Nat.Prime 1036991) := ⟨Elkies28.K28Z033.datum719.prime⟩
noncomputable def split : SplitData 1036991 where
  t0 := Elkies28.K28Z033.datum719.translatedRoot
  t1 := Elkies28.K28Z033.datum720.translatedRoot
  t2 := Elkies28.K28Z033.datum721.translatedRoot
  exponent := Elkies28.K28Z033.datum719.exponent
  root0 := Elkies28.K28Z033.datum719.root
  root1 := Elkies28.K28Z033.datum720.root
  root2 := Elkies28.K28Z033.datum721.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147205)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81136, by decide⟩ ⟨81137, by decide⟩ ⟨81138, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147205) = [(81136, 2), (81137, 2), (81138, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum719 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum720 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum721 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum719 (mem405 Elkies28.K28Z033.datum719 hm0) ⟨81136, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum720 (mem405 Elkies28.K28Z033.datum720 hm1) ⟨81137, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum721 (mem405 Elkies28.K28Z033.datum721 hm2) ⟨81138, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147205

namespace Row147206
local instance : Fact (Nat.Prime 1037089) := ⟨Elkies28.K28Z033.datum725.prime⟩
noncomputable def split : SplitData 1037089 where
  t0 := Elkies28.K28Z033.datum725.translatedRoot
  t1 := Elkies28.K28Z033.datum726.translatedRoot
  t2 := Elkies28.K28Z033.datum727.translatedRoot
  exponent := Elkies28.K28Z033.datum725.exponent
  root0 := Elkies28.K28Z033.datum725.root
  root1 := Elkies28.K28Z033.datum726.root
  root2 := Elkies28.K28Z033.datum727.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147206)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81142, by decide⟩ ⟨81143, by decide⟩ ⟨81144, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147206) = [(81142, 2), (81143, 2), (81144, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum725 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum726 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum727 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum725 (mem405 Elkies28.K28Z033.datum725 hm0) ⟨81142, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum726 (mem405 Elkies28.K28Z033.datum726 hm1) ⟨81143, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum727 (mem405 Elkies28.K28Z033.datum727 hm2) ⟨81144, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147206

namespace Row147207
local instance : Fact (Nat.Prime 1037329) := ⟨Elkies28.K28Z033.datum736.prime⟩
noncomputable def split : SplitData 1037329 where
  t0 := Elkies28.K28Z033.datum736.translatedRoot
  t1 := Elkies28.K28Z033.datum737.translatedRoot
  t2 := Elkies28.K28Z033.datum738.translatedRoot
  exponent := Elkies28.K28Z033.datum736.exponent
  root0 := Elkies28.K28Z033.datum736.root
  root1 := Elkies28.K28Z033.datum737.root
  root2 := Elkies28.K28Z033.datum738.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147207)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81153, by decide⟩ ⟨81154, by decide⟩ ⟨81155, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147207) = [(81153, 2), (81154, 2), (81155, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum736 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum737 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum738 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum736 (mem405 Elkies28.K28Z033.datum736 hm0) ⟨81153, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum737 (mem405 Elkies28.K28Z033.datum737 hm1) ⟨81154, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum738 (mem405 Elkies28.K28Z033.datum738 hm2) ⟨81155, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147207

namespace Row147208
local instance : Fact (Nat.Prime 1037447) := ⟨Elkies28.K28Z033.datum742.prime⟩
noncomputable def split : SplitData 1037447 where
  t0 := Elkies28.K28Z033.datum742.translatedRoot
  t1 := Elkies28.K28Z033.datum743.translatedRoot
  t2 := Elkies28.K28Z033.datum744.translatedRoot
  exponent := Elkies28.K28Z033.datum742.exponent
  root0 := Elkies28.K28Z033.datum742.root
  root1 := Elkies28.K28Z033.datum743.root
  root2 := Elkies28.K28Z033.datum744.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147208)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81159, by decide⟩ ⟨81160, by decide⟩ ⟨81161, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147208) = [(81159, 2), (81160, 2), (81161, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum742 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum743 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum744 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum742 (mem405 Elkies28.K28Z033.datum742 hm0) ⟨81159, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum743 (mem405 Elkies28.K28Z033.datum743 hm1) ⟨81160, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum744 (mem405 Elkies28.K28Z033.datum744 hm2) ⟨81161, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147208

namespace Row147209
local instance : Fact (Nat.Prime 1037627) := ⟨Elkies28.K28Z033.datum752.prime⟩
noncomputable def split : SplitData 1037627 where
  t0 := Elkies28.K28Z033.datum752.translatedRoot
  t1 := Elkies28.K28Z033.datum753.translatedRoot
  t2 := Elkies28.K28Z033.datum754.translatedRoot
  exponent := Elkies28.K28Z033.datum752.exponent
  root0 := Elkies28.K28Z033.datum752.root
  root1 := Elkies28.K28Z033.datum753.root
  root2 := Elkies28.K28Z033.datum754.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147209)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81169, by decide⟩ ⟨81170, by decide⟩ ⟨81171, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147209) = [(81169, 2), (81170, 2), (81171, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum752 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum753 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum754 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum752 (mem405 Elkies28.K28Z033.datum752 hm0) ⟨81169, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum753 (mem405 Elkies28.K28Z033.datum753 hm1) ⟨81170, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum754 (mem405 Elkies28.K28Z033.datum754 hm2) ⟨81171, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147209

namespace Row147210
local instance : Fact (Nat.Prime 1037657) := ⟨Elkies28.K28Z033.datum756.prime⟩
noncomputable def split : SplitData 1037657 where
  t0 := Elkies28.K28Z033.datum756.translatedRoot
  t1 := Elkies28.K28Z033.datum757.translatedRoot
  t2 := Elkies28.K28Z033.datum758.translatedRoot
  exponent := Elkies28.K28Z033.datum756.exponent
  root0 := Elkies28.K28Z033.datum756.root
  root1 := Elkies28.K28Z033.datum757.root
  root2 := Elkies28.K28Z033.datum758.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147210)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81173, by decide⟩ ⟨81174, by decide⟩ ⟨81175, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147210) = [(81173, 2), (81174, 2), (81175, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum756 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum757 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum758 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum756 (mem405 Elkies28.K28Z033.datum756 hm0) ⟨81173, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum757 (mem405 Elkies28.K28Z033.datum757 hm1) ⟨81174, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum758 (mem405 Elkies28.K28Z033.datum758 hm2) ⟨81175, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147210

namespace Row147211
local instance : Fact (Nat.Prime 1037873) := ⟨Elkies28.K28Z033.datum765.prime⟩
noncomputable def split : SplitData 1037873 where
  t0 := Elkies28.K28Z033.datum765.translatedRoot
  t1 := Elkies28.K28Z033.datum766.translatedRoot
  t2 := Elkies28.K28Z033.datum767.translatedRoot
  exponent := Elkies28.K28Z033.datum765.exponent
  root0 := Elkies28.K28Z033.datum765.root
  root1 := Elkies28.K28Z033.datum766.root
  root2 := Elkies28.K28Z033.datum767.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147211)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81182, by decide⟩ ⟨81183, by decide⟩ ⟨81184, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147211) = [(81182, 2), (81183, 2), (81184, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum765 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum766 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum767 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum765 (mem405 Elkies28.K28Z033.datum765 hm0) ⟨81182, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum766 (mem405 Elkies28.K28Z033.datum766 hm1) ⟨81183, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum767 (mem405 Elkies28.K28Z033.datum767 hm2) ⟨81184, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147211

namespace Row147212
local instance : Fact (Nat.Prime 1037941) := ⟨Elkies28.K28Z033.datum772.prime⟩
noncomputable def split : SplitData 1037941 where
  t0 := Elkies28.K28Z033.datum772.translatedRoot
  t1 := Elkies28.K28Z033.datum773.translatedRoot
  t2 := Elkies28.K28Z033.datum774.translatedRoot
  exponent := Elkies28.K28Z033.datum772.exponent
  root0 := Elkies28.K28Z033.datum772.root
  root1 := Elkies28.K28Z033.datum773.root
  root2 := Elkies28.K28Z033.datum774.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147212)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81189, by decide⟩ ⟨81190, by decide⟩ ⟨81191, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147212) = [(81189, 2), (81190, 2), (81191, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum772 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum773 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum774 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum772 (mem405 Elkies28.K28Z033.datum772 hm0) ⟨81189, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum773 (mem405 Elkies28.K28Z033.datum773 hm1) ⟨81190, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum774 (mem405 Elkies28.K28Z033.datum774 hm2) ⟨81191, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147212

namespace Row147213
local instance : Fact (Nat.Prime 1037983) := ⟨Elkies28.K28Z033.datum777.prime⟩
noncomputable def split : SplitData 1037983 where
  t0 := Elkies28.K28Z033.datum777.translatedRoot
  t1 := Elkies28.K28Z033.datum778.translatedRoot
  t2 := Elkies28.K28Z033.datum779.translatedRoot
  exponent := Elkies28.K28Z033.datum777.exponent
  root0 := Elkies28.K28Z033.datum777.root
  root1 := Elkies28.K28Z033.datum778.root
  root2 := Elkies28.K28Z033.datum779.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147213)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81194, by decide⟩ ⟨81195, by decide⟩ ⟨81196, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147213) = [(81194, 2), (81195, 2), (81196, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum777 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum778 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum779 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum777 (mem405 Elkies28.K28Z033.datum777 hm0) ⟨81194, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum778 (mem405 Elkies28.K28Z033.datum778 hm1) ⟨81195, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum779 (mem405 Elkies28.K28Z033.datum779 hm2) ⟨81196, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147213

namespace Row147214
local instance : Fact (Nat.Prime 1038029) := ⟨Elkies28.K28Z033.datum780.prime⟩
noncomputable def split : SplitData 1038029 where
  t0 := Elkies28.K28Z033.datum780.translatedRoot
  t1 := Elkies28.K28Z033.datum781.translatedRoot
  t2 := Elkies28.K28Z033.datum782.translatedRoot
  exponent := Elkies28.K28Z033.datum780.exponent
  root0 := Elkies28.K28Z033.datum780.root
  root1 := Elkies28.K28Z033.datum781.root
  root2 := Elkies28.K28Z033.datum782.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147214)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81197, by decide⟩ ⟨81198, by decide⟩ ⟨81199, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147214) = [(81197, 2), (81198, 2), (81199, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum780 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum781 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum782 ∈ Elkies28.K28C405.rawData := by simp [Elkies28.K28C405.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum780 (mem405 Elkies28.K28Z033.datum780 hm0) ⟨81197, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum781 (mem405 Elkies28.K28Z033.datum781 hm1) ⟨81198, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum782 (mem405 Elkies28.K28Z033.datum782 hm2) ⟨81199, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147214

namespace Row147215
local instance : Fact (Nat.Prime 1038047) := ⟨Elkies28.K28Z033.datum783.prime⟩
noncomputable def split : SplitData 1038047 where
  t0 := Elkies28.K28Z033.datum783.translatedRoot
  t1 := Elkies28.K28Z033.datum784.translatedRoot
  t2 := Elkies28.K28Z033.datum785.translatedRoot
  exponent := Elkies28.K28Z033.datum783.exponent
  root0 := Elkies28.K28Z033.datum783.root
  root1 := Elkies28.K28Z033.datum784.root
  root2 := Elkies28.K28Z033.datum785.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147215)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81200, by decide⟩ ⟨81201, by decide⟩ ⟨81202, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147215) = [(81200, 2), (81201, 2), (81202, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum783 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum784 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum785 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum783 (mem406 Elkies28.K28Z033.datum783 hm0) ⟨81200, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum784 (mem406 Elkies28.K28Z033.datum784 hm1) ⟨81201, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum785 (mem406 Elkies28.K28Z033.datum785 hm2) ⟨81202, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147215

namespace Row147216
local instance : Fact (Nat.Prime 1038157) := ⟨Elkies28.K28Z033.datum789.prime⟩
noncomputable def split : SplitData 1038157 where
  t0 := Elkies28.K28Z033.datum789.translatedRoot
  t1 := Elkies28.K28Z033.datum790.translatedRoot
  t2 := Elkies28.K28Z033.datum791.translatedRoot
  exponent := Elkies28.K28Z033.datum789.exponent
  root0 := Elkies28.K28Z033.datum789.root
  root1 := Elkies28.K28Z033.datum790.root
  root2 := Elkies28.K28Z033.datum791.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147216)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81206, by decide⟩ ⟨81207, by decide⟩ ⟨81208, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147216) = [(81206, 2), (81207, 2), (81208, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum789 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum790 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum791 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum789 (mem406 Elkies28.K28Z033.datum789 hm0) ⟨81206, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum790 (mem406 Elkies28.K28Z033.datum790 hm1) ⟨81207, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum791 (mem406 Elkies28.K28Z033.datum791 hm2) ⟨81208, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147216

namespace Row147217
local instance : Fact (Nat.Prime 1038199) := ⟨Elkies28.K28Z033.datum793.prime⟩
noncomputable def split : SplitData 1038199 where
  t0 := Elkies28.K28Z033.datum793.translatedRoot
  t1 := Elkies28.K28Z033.datum794.translatedRoot
  t2 := Elkies28.K28Z033.datum795.translatedRoot
  exponent := Elkies28.K28Z033.datum793.exponent
  root0 := Elkies28.K28Z033.datum793.root
  root1 := Elkies28.K28Z033.datum794.root
  root2 := Elkies28.K28Z033.datum795.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147217)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81210, by decide⟩ ⟨81211, by decide⟩ ⟨81212, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147217) = [(81210, 2), (81211, 2), (81212, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum793 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum794 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum795 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum793 (mem406 Elkies28.K28Z033.datum793 hm0) ⟨81210, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum794 (mem406 Elkies28.K28Z033.datum794 hm1) ⟨81211, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum795 (mem406 Elkies28.K28Z033.datum795 hm2) ⟨81212, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147217

namespace Row147218
local instance : Fact (Nat.Prime 1038211) := ⟨Elkies28.K28Z033.datum796.prime⟩
noncomputable def split : SplitData 1038211 where
  t0 := Elkies28.K28Z033.datum796.translatedRoot
  t1 := Elkies28.K28Z033.datum797.translatedRoot
  t2 := Elkies28.K28Z033.datum798.translatedRoot
  exponent := Elkies28.K28Z033.datum796.exponent
  root0 := Elkies28.K28Z033.datum796.root
  root1 := Elkies28.K28Z033.datum797.root
  root2 := Elkies28.K28Z033.datum798.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147218)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81213, by decide⟩ ⟨81214, by decide⟩ ⟨81215, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147218) = [(81213, 2), (81214, 2), (81215, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum796 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum797 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum798 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum796 (mem406 Elkies28.K28Z033.datum796 hm0) ⟨81213, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum797 (mem406 Elkies28.K28Z033.datum797 hm1) ⟨81214, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum798 (mem406 Elkies28.K28Z033.datum798 hm2) ⟨81215, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147218

namespace Row147219
local instance : Fact (Nat.Prime 1038253) := ⟨Elkies28.K28Z033.datum800.prime⟩
noncomputable def split : SplitData 1038253 where
  t0 := Elkies28.K28Z033.datum800.translatedRoot
  t1 := Elkies28.K28Z033.datum801.translatedRoot
  t2 := Elkies28.K28Z033.datum802.translatedRoot
  exponent := Elkies28.K28Z033.datum800.exponent
  root0 := Elkies28.K28Z033.datum800.root
  root1 := Elkies28.K28Z033.datum801.root
  root2 := Elkies28.K28Z033.datum802.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147219)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81217, by decide⟩ ⟨81218, by decide⟩ ⟨81219, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147219) = [(81217, 2), (81218, 2), (81219, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum800 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum801 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum802 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum800 (mem406 Elkies28.K28Z033.datum800 hm0) ⟨81217, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum801 (mem406 Elkies28.K28Z033.datum801 hm1) ⟨81218, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum802 (mem406 Elkies28.K28Z033.datum802 hm2) ⟨81219, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147219

namespace Row147220
local instance : Fact (Nat.Prime 1038383) := ⟨Elkies28.K28Z033.datum806.prime⟩
noncomputable def split : SplitData 1038383 where
  t0 := Elkies28.K28Z033.datum806.translatedRoot
  t1 := Elkies28.K28Z033.datum807.translatedRoot
  t2 := Elkies28.K28Z033.datum808.translatedRoot
  exponent := Elkies28.K28Z033.datum806.exponent
  root0 := Elkies28.K28Z033.datum806.root
  root1 := Elkies28.K28Z033.datum807.root
  root2 := Elkies28.K28Z033.datum808.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147220)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81223, by decide⟩ ⟨81224, by decide⟩ ⟨81225, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147220) = [(81223, 2), (81224, 2), (81225, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum806 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum807 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum808 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum806 (mem406 Elkies28.K28Z033.datum806 hm0) ⟨81223, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum807 (mem406 Elkies28.K28Z033.datum807 hm1) ⟨81224, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum808 (mem406 Elkies28.K28Z033.datum808 hm2) ⟨81225, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147220

namespace Row147221
local instance : Fact (Nat.Prime 1038449) := ⟨Elkies28.K28Z033.datum811.prime⟩
noncomputable def split : SplitData 1038449 where
  t0 := Elkies28.K28Z033.datum811.translatedRoot
  t1 := Elkies28.K28Z033.datum812.translatedRoot
  t2 := Elkies28.K28Z033.datum813.translatedRoot
  exponent := Elkies28.K28Z033.datum811.exponent
  root0 := Elkies28.K28Z033.datum811.root
  root1 := Elkies28.K28Z033.datum812.root
  root2 := Elkies28.K28Z033.datum813.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147221)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81228, by decide⟩ ⟨81229, by decide⟩ ⟨81230, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147221) = [(81228, 2), (81229, 2), (81230, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum811 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum812 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum813 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum811 (mem406 Elkies28.K28Z033.datum811 hm0) ⟨81228, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum812 (mem406 Elkies28.K28Z033.datum812 hm1) ⟨81229, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum813 (mem406 Elkies28.K28Z033.datum813 hm2) ⟨81230, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147221

namespace Row147222
local instance : Fact (Nat.Prime 1038563) := ⟨Elkies28.K28Z033.datum819.prime⟩
noncomputable def split : SplitData 1038563 where
  t0 := Elkies28.K28Z033.datum819.translatedRoot
  t1 := Elkies28.K28Z033.datum820.translatedRoot
  t2 := Elkies28.K28Z033.datum821.translatedRoot
  exponent := Elkies28.K28Z033.datum819.exponent
  root0 := Elkies28.K28Z033.datum819.root
  root1 := Elkies28.K28Z033.datum820.root
  root2 := Elkies28.K28Z033.datum821.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147222)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81236, by decide⟩ ⟨81237, by decide⟩ ⟨81238, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147222) = [(81236, 2), (81237, 2), (81238, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum819 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum820 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum821 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum819 (mem406 Elkies28.K28Z033.datum819 hm0) ⟨81236, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum820 (mem406 Elkies28.K28Z033.datum820 hm1) ⟨81237, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum821 (mem406 Elkies28.K28Z033.datum821 hm2) ⟨81238, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147222

namespace Row147223
local instance : Fact (Nat.Prime 1038617) := ⟨Elkies28.K28Z033.datum822.prime⟩
noncomputable def split : SplitData 1038617 where
  t0 := Elkies28.K28Z033.datum822.translatedRoot
  t1 := Elkies28.K28Z033.datum823.translatedRoot
  t2 := Elkies28.K28Z033.datum824.translatedRoot
  exponent := Elkies28.K28Z033.datum822.exponent
  root0 := Elkies28.K28Z033.datum822.root
  root1 := Elkies28.K28Z033.datum823.root
  root2 := Elkies28.K28Z033.datum824.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147223)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81239, by decide⟩ ⟨81240, by decide⟩ ⟨81241, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147223) = [(81239, 2), (81240, 2), (81241, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum822 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum823 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum824 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum822 (mem406 Elkies28.K28Z033.datum822 hm0) ⟨81239, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum823 (mem406 Elkies28.K28Z033.datum823 hm1) ⟨81240, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum824 (mem406 Elkies28.K28Z033.datum824 hm2) ⟨81241, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147223

namespace Row147224
local instance : Fact (Nat.Prime 1038623) := ⟨Elkies28.K28Z033.datum826.prime⟩
noncomputable def split : SplitData 1038623 where
  t0 := Elkies28.K28Z033.datum826.translatedRoot
  t1 := Elkies28.K28Z033.datum827.translatedRoot
  t2 := Elkies28.K28Z033.datum828.translatedRoot
  exponent := Elkies28.K28Z033.datum826.exponent
  root0 := Elkies28.K28Z033.datum826.root
  root1 := Elkies28.K28Z033.datum827.root
  root2 := Elkies28.K28Z033.datum828.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147224)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81243, by decide⟩ ⟨81244, by decide⟩ ⟨81245, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147224) = [(81243, 2), (81244, 2), (81245, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum826 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum827 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum828 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum826 (mem406 Elkies28.K28Z033.datum826 hm0) ⟨81243, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum827 (mem406 Elkies28.K28Z033.datum827 hm1) ⟨81244, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum828 (mem406 Elkies28.K28Z033.datum828 hm2) ⟨81245, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147224

namespace Row147225
local instance : Fact (Nat.Prime 1038637) := ⟨Elkies28.K28Z033.datum830.prime⟩
noncomputable def split : SplitData 1038637 where
  t0 := Elkies28.K28Z033.datum830.translatedRoot
  t1 := Elkies28.K28Z033.datum831.translatedRoot
  t2 := Elkies28.K28Z033.datum832.translatedRoot
  exponent := Elkies28.K28Z033.datum830.exponent
  root0 := Elkies28.K28Z033.datum830.root
  root1 := Elkies28.K28Z033.datum831.root
  root2 := Elkies28.K28Z033.datum832.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147225)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81247, by decide⟩ ⟨81248, by decide⟩ ⟨81249, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147225) = [(81247, 2), (81248, 2), (81249, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum830 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum831 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum832 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum830 (mem406 Elkies28.K28Z033.datum830 hm0) ⟨81247, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum831 (mem406 Elkies28.K28Z033.datum831 hm1) ⟨81248, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum832 (mem406 Elkies28.K28Z033.datum832 hm2) ⟨81249, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147225

namespace Row147226
local instance : Fact (Nat.Prime 1038727) := ⟨Elkies28.K28Z033.datum836.prime⟩
noncomputable def split : SplitData 1038727 where
  t0 := Elkies28.K28Z033.datum836.translatedRoot
  t1 := Elkies28.K28Z033.datum837.translatedRoot
  t2 := Elkies28.K28Z033.datum838.translatedRoot
  exponent := Elkies28.K28Z033.datum836.exponent
  root0 := Elkies28.K28Z033.datum836.root
  root1 := Elkies28.K28Z033.datum837.root
  root2 := Elkies28.K28Z033.datum838.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147226)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81253, by decide⟩ ⟨81254, by decide⟩ ⟨81255, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147226) = [(81253, 2), (81254, 2), (81255, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum836 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum837 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum838 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum836 (mem406 Elkies28.K28Z033.datum836 hm0) ⟨81253, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum837 (mem406 Elkies28.K28Z033.datum837 hm1) ⟨81254, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum838 (mem406 Elkies28.K28Z033.datum838 hm2) ⟨81255, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147226

namespace Row147227
local instance : Fact (Nat.Prime 1038833) := ⟨Elkies28.K28Z033.datum845.prime⟩
noncomputable def split : SplitData 1038833 where
  t0 := Elkies28.K28Z033.datum845.translatedRoot
  t1 := Elkies28.K28Z033.datum846.translatedRoot
  t2 := Elkies28.K28Z033.datum847.translatedRoot
  exponent := Elkies28.K28Z033.datum845.exponent
  root0 := Elkies28.K28Z033.datum845.root
  root1 := Elkies28.K28Z033.datum846.root
  root2 := Elkies28.K28Z033.datum847.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147227)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81262, by decide⟩ ⟨81263, by decide⟩ ⟨81264, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147227) = [(81262, 2), (81263, 2), (81264, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum845 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum846 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum847 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum845 (mem406 Elkies28.K28Z033.datum845 hm0) ⟨81262, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum846 (mem406 Elkies28.K28Z033.datum846 hm1) ⟨81263, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum847 (mem406 Elkies28.K28Z033.datum847 hm2) ⟨81264, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147227

namespace Row147228
local instance : Fact (Nat.Prime 1038937) := ⟨Elkies28.K28Z033.datum848.prime⟩
noncomputable def split : SplitData 1038937 where
  t0 := Elkies28.K28Z033.datum848.translatedRoot
  t1 := Elkies28.K28Z033.datum849.translatedRoot
  t2 := Elkies28.K28Z033.datum850.translatedRoot
  exponent := Elkies28.K28Z033.datum848.exponent
  root0 := Elkies28.K28Z033.datum848.root
  root1 := Elkies28.K28Z033.datum849.root
  root2 := Elkies28.K28Z033.datum850.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147228)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81265, by decide⟩ ⟨81266, by decide⟩ ⟨81267, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147228) = [(81265, 2), (81266, 2), (81267, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum848 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum849 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum850 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum848 (mem406 Elkies28.K28Z033.datum848 hm0) ⟨81265, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum849 (mem406 Elkies28.K28Z033.datum849 hm1) ⟨81266, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum850 (mem406 Elkies28.K28Z033.datum850 hm2) ⟨81267, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147228

namespace Row147229
local instance : Fact (Nat.Prime 1039067) := ⟨Elkies28.K28Z033.datum859.prime⟩
noncomputable def split : SplitData 1039067 where
  t0 := Elkies28.K28Z033.datum859.translatedRoot
  t1 := Elkies28.K28Z033.datum860.translatedRoot
  t2 := Elkies28.K28Z033.datum861.translatedRoot
  exponent := Elkies28.K28Z033.datum859.exponent
  root0 := Elkies28.K28Z033.datum859.root
  root1 := Elkies28.K28Z033.datum860.root
  root2 := Elkies28.K28Z033.datum861.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147229)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81276, by decide⟩ ⟨81277, by decide⟩ ⟨81278, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147229) = [(81276, 2), (81277, 2), (81278, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum859 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum860 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum861 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum859 (mem406 Elkies28.K28Z033.datum859 hm0) ⟨81276, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum860 (mem406 Elkies28.K28Z033.datum860 hm1) ⟨81277, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum861 (mem406 Elkies28.K28Z033.datum861 hm2) ⟨81278, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147229

namespace Row147230
local instance : Fact (Nat.Prime 1039139) := ⟨Elkies28.K28Z033.datum864.prime⟩
noncomputable def split : SplitData 1039139 where
  t0 := Elkies28.K28Z033.datum864.translatedRoot
  t1 := Elkies28.K28Z033.datum865.translatedRoot
  t2 := Elkies28.K28Z033.datum866.translatedRoot
  exponent := Elkies28.K28Z033.datum864.exponent
  root0 := Elkies28.K28Z033.datum864.root
  root1 := Elkies28.K28Z033.datum865.root
  root2 := Elkies28.K28Z033.datum866.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147230)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81281, by decide⟩ ⟨81282, by decide⟩ ⟨81283, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147230) = [(81281, 2), (81282, 2), (81283, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum864 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum865 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum866 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum864 (mem406 Elkies28.K28Z033.datum864 hm0) ⟨81281, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum865 (mem406 Elkies28.K28Z033.datum865 hm1) ⟨81282, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum866 (mem406 Elkies28.K28Z033.datum866 hm2) ⟨81283, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147230

namespace Row147231
local instance : Fact (Nat.Prime 1039481) := ⟨Elkies28.K28Z033.datum881.prime⟩
noncomputable def split : SplitData 1039481 where
  t0 := Elkies28.K28Z033.datum881.translatedRoot
  t1 := Elkies28.K28Z033.datum882.translatedRoot
  t2 := Elkies28.K28Z033.datum883.translatedRoot
  exponent := Elkies28.K28Z033.datum881.exponent
  root0 := Elkies28.K28Z033.datum881.root
  root1 := Elkies28.K28Z033.datum882.root
  root2 := Elkies28.K28Z033.datum883.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147231)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81298, by decide⟩ ⟨81299, by decide⟩ ⟨81300, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147231) = [(81298, 2), (81299, 2), (81300, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum881 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum882 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum883 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum881 (mem406 Elkies28.K28Z033.datum881 hm0) ⟨81298, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum882 (mem406 Elkies28.K28Z033.datum882 hm1) ⟨81299, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum883 (mem406 Elkies28.K28Z033.datum883 hm2) ⟨81300, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147231

namespace Row147232
local instance : Fact (Nat.Prime 1039837) := ⟨Elkies28.K28Z033.datum892.prime⟩
noncomputable def split : SplitData 1039837 where
  t0 := Elkies28.K28Z033.datum892.translatedRoot
  t1 := Elkies28.K28Z033.datum893.translatedRoot
  t2 := Elkies28.K28Z033.datum894.translatedRoot
  exponent := Elkies28.K28Z033.datum892.exponent
  root0 := Elkies28.K28Z033.datum892.root
  root1 := Elkies28.K28Z033.datum893.root
  root2 := Elkies28.K28Z033.datum894.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147232)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81309, by decide⟩ ⟨81310, by decide⟩ ⟨81311, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147232) = [(81309, 2), (81310, 2), (81311, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum892 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum893 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum894 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum892 (mem406 Elkies28.K28Z033.datum892 hm0) ⟨81309, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum893 (mem406 Elkies28.K28Z033.datum893 hm1) ⟨81310, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum894 (mem406 Elkies28.K28Z033.datum894 hm2) ⟨81311, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147232

namespace Row147233
local instance : Fact (Nat.Prime 1039901) := ⟨Elkies28.K28Z033.datum896.prime⟩
noncomputable def split : SplitData 1039901 where
  t0 := Elkies28.K28Z033.datum896.translatedRoot
  t1 := Elkies28.K28Z033.datum897.translatedRoot
  t2 := Elkies28.K28Z033.datum898.translatedRoot
  exponent := Elkies28.K28Z033.datum896.exponent
  root0 := Elkies28.K28Z033.datum896.root
  root1 := Elkies28.K28Z033.datum897.root
  root2 := Elkies28.K28Z033.datum898.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147233)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81313, by decide⟩ ⟨81314, by decide⟩ ⟨81315, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147233) = [(81313, 2), (81314, 2), (81315, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum896 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum897 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum898 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum896 (mem406 Elkies28.K28Z033.datum896 hm0) ⟨81313, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum897 (mem406 Elkies28.K28Z033.datum897 hm1) ⟨81314, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum898 (mem406 Elkies28.K28Z033.datum898 hm2) ⟨81315, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147233

namespace Row147234
local instance : Fact (Nat.Prime 1040051) := ⟨Elkies28.K28Z033.datum903.prime⟩
noncomputable def split : SplitData 1040051 where
  t0 := Elkies28.K28Z033.datum903.translatedRoot
  t1 := Elkies28.K28Z033.datum904.translatedRoot
  t2 := Elkies28.K28Z033.datum905.translatedRoot
  exponent := Elkies28.K28Z033.datum903.exponent
  root0 := Elkies28.K28Z033.datum903.root
  root1 := Elkies28.K28Z033.datum904.root
  root2 := Elkies28.K28Z033.datum905.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147234)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81320, by decide⟩ ⟨81321, by decide⟩ ⟨81322, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147234) = [(81320, 2), (81321, 2), (81322, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum903 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum904 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum905 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum903 (mem406 Elkies28.K28Z033.datum903 hm0) ⟨81320, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum904 (mem406 Elkies28.K28Z033.datum904 hm1) ⟨81321, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum905 (mem406 Elkies28.K28Z033.datum905 hm2) ⟨81322, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147234

namespace Row147235
local instance : Fact (Nat.Prime 1040071) := ⟨Elkies28.K28Z033.datum908.prime⟩
noncomputable def split : SplitData 1040071 where
  t0 := Elkies28.K28Z033.datum908.translatedRoot
  t1 := Elkies28.K28Z033.datum909.translatedRoot
  t2 := Elkies28.K28Z033.datum910.translatedRoot
  exponent := Elkies28.K28Z033.datum908.exponent
  root0 := Elkies28.K28Z033.datum908.root
  root1 := Elkies28.K28Z033.datum909.root
  root2 := Elkies28.K28Z033.datum910.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147235)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81325, by decide⟩ ⟨81326, by decide⟩ ⟨81327, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147235) = [(81325, 2), (81326, 2), (81327, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum908 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum909 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum910 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum908 (mem406 Elkies28.K28Z033.datum908 hm0) ⟨81325, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum909 (mem406 Elkies28.K28Z033.datum909 hm1) ⟨81326, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum910 (mem406 Elkies28.K28Z033.datum910 hm2) ⟨81327, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147235

namespace Row147236
local instance : Fact (Nat.Prime 1040161) := ⟨Elkies28.K28Z033.datum916.prime⟩
noncomputable def split : SplitData 1040161 where
  t0 := Elkies28.K28Z033.datum916.translatedRoot
  t1 := Elkies28.K28Z033.datum917.translatedRoot
  t2 := Elkies28.K28Z033.datum918.translatedRoot
  exponent := Elkies28.K28Z033.datum916.exponent
  root0 := Elkies28.K28Z033.datum916.root
  root1 := Elkies28.K28Z033.datum917.root
  root2 := Elkies28.K28Z033.datum918.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147236)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81333, by decide⟩ ⟨81334, by decide⟩ ⟨81335, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147236) = [(81333, 2), (81334, 2), (81335, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum916 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum917 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum918 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum916 (mem406 Elkies28.K28Z033.datum916 hm0) ⟨81333, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum917 (mem406 Elkies28.K28Z033.datum917 hm1) ⟨81334, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum918 (mem406 Elkies28.K28Z033.datum918 hm2) ⟨81335, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147236

namespace Row147237
local instance : Fact (Nat.Prime 1040183) := ⟨Elkies28.K28Z033.datum919.prime⟩
noncomputable def split : SplitData 1040183 where
  t0 := Elkies28.K28Z033.datum919.translatedRoot
  t1 := Elkies28.K28Z033.datum920.translatedRoot
  t2 := Elkies28.K28Z033.datum921.translatedRoot
  exponent := Elkies28.K28Z033.datum919.exponent
  root0 := Elkies28.K28Z033.datum919.root
  root1 := Elkies28.K28Z033.datum920.root
  root2 := Elkies28.K28Z033.datum921.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147237)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81336, by decide⟩ ⟨81337, by decide⟩ ⟨81338, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147237) = [(81336, 2), (81337, 2), (81338, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum919 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum920 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum921 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum919 (mem406 Elkies28.K28Z033.datum919 hm0) ⟨81336, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum920 (mem406 Elkies28.K28Z033.datum920 hm1) ⟨81337, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum921 (mem406 Elkies28.K28Z033.datum921 hm2) ⟨81338, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147237

namespace Row147238
local instance : Fact (Nat.Prime 1040191) := ⟨Elkies28.K28Z033.datum923.prime⟩
noncomputable def split : SplitData 1040191 where
  t0 := Elkies28.K28Z033.datum923.translatedRoot
  t1 := Elkies28.K28Z033.datum924.translatedRoot
  t2 := Elkies28.K28Z033.datum925.translatedRoot
  exponent := Elkies28.K28Z033.datum923.exponent
  root0 := Elkies28.K28Z033.datum923.root
  root1 := Elkies28.K28Z033.datum924.root
  root2 := Elkies28.K28Z033.datum925.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147238)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81340, by decide⟩ ⟨81341, by decide⟩ ⟨81342, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147238) = [(81340, 2), (81341, 2), (81342, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum923 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum924 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum925 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum923 (mem406 Elkies28.K28Z033.datum923 hm0) ⟨81340, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum924 (mem406 Elkies28.K28Z033.datum924 hm1) ⟨81341, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum925 (mem406 Elkies28.K28Z033.datum925 hm2) ⟨81342, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147238

namespace Row147239
local instance : Fact (Nat.Prime 1040387) := ⟨Elkies28.K28Z033.datum931.prime⟩
noncomputable def split : SplitData 1040387 where
  t0 := Elkies28.K28Z033.datum931.translatedRoot
  t1 := Elkies28.K28Z033.datum932.translatedRoot
  t2 := Elkies28.K28Z033.datum933.translatedRoot
  exponent := Elkies28.K28Z033.datum931.exponent
  root0 := Elkies28.K28Z033.datum931.root
  root1 := Elkies28.K28Z033.datum932.root
  root2 := Elkies28.K28Z033.datum933.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147239)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81348, by decide⟩ ⟨81349, by decide⟩ ⟨81350, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147239) = [(81348, 2), (81349, 2), (81350, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum931 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum932 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum933 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum931 (mem406 Elkies28.K28Z033.datum931 hm0) ⟨81348, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum932 (mem406 Elkies28.K28Z033.datum932 hm1) ⟨81349, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum933 (mem406 Elkies28.K28Z033.datum933 hm2) ⟨81350, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147239

namespace Row147240
local instance : Fact (Nat.Prime 1040411) := ⟨Elkies28.K28Z033.datum935.prime⟩
noncomputable def split : SplitData 1040411 where
  t0 := Elkies28.K28Z033.datum935.translatedRoot
  t1 := Elkies28.K28Z033.datum936.translatedRoot
  t2 := Elkies28.K28Z033.datum937.translatedRoot
  exponent := Elkies28.K28Z033.datum935.exponent
  root0 := Elkies28.K28Z033.datum935.root
  root1 := Elkies28.K28Z033.datum936.root
  root2 := Elkies28.K28Z033.datum937.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147240)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81352, by decide⟩ ⟨81353, by decide⟩ ⟨81354, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147240) = [(81352, 2), (81353, 2), (81354, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum935 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum936 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum937 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum935 (mem406 Elkies28.K28Z033.datum935 hm0) ⟨81352, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum936 (mem406 Elkies28.K28Z033.datum936 hm1) ⟨81353, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum937 (mem406 Elkies28.K28Z033.datum937 hm2) ⟨81354, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147240

namespace Row147241
local instance : Fact (Nat.Prime 1040489) := ⟨Elkies28.K28Z033.datum941.prime⟩
noncomputable def split : SplitData 1040489 where
  t0 := Elkies28.K28Z033.datum941.translatedRoot
  t1 := Elkies28.K28Z033.datum942.translatedRoot
  t2 := Elkies28.K28Z033.datum943.translatedRoot
  exponent := Elkies28.K28Z033.datum941.exponent
  root0 := Elkies28.K28Z033.datum941.root
  root1 := Elkies28.K28Z033.datum942.root
  root2 := Elkies28.K28Z033.datum943.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147241)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81358, by decide⟩ ⟨81359, by decide⟩ ⟨81360, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147241) = [(81358, 2), (81359, 2), (81360, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum941 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum942 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum943 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum941 (mem406 Elkies28.K28Z033.datum941 hm0) ⟨81358, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum942 (mem406 Elkies28.K28Z033.datum942 hm1) ⟨81359, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum943 (mem406 Elkies28.K28Z033.datum943 hm2) ⟨81360, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147241

namespace Row147242
local instance : Fact (Nat.Prime 1040717) := ⟨Elkies28.K28Z033.datum952.prime⟩
noncomputable def split : SplitData 1040717 where
  t0 := Elkies28.K28Z033.datum952.translatedRoot
  t1 := Elkies28.K28Z033.datum953.translatedRoot
  t2 := Elkies28.K28Z033.datum954.translatedRoot
  exponent := Elkies28.K28Z033.datum952.exponent
  root0 := Elkies28.K28Z033.datum952.root
  root1 := Elkies28.K28Z033.datum953.root
  root2 := Elkies28.K28Z033.datum954.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147242)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81369, by decide⟩ ⟨81370, by decide⟩ ⟨81371, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147242) = [(81369, 2), (81370, 2), (81371, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum952 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum953 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum954 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum952 (mem406 Elkies28.K28Z033.datum952 hm0) ⟨81369, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum953 (mem406 Elkies28.K28Z033.datum953 hm1) ⟨81370, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum954 (mem406 Elkies28.K28Z033.datum954 hm2) ⟨81371, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147242

namespace Row147243
local instance : Fact (Nat.Prime 1040779) := ⟨Elkies28.K28Z033.datum958.prime⟩
noncomputable def split : SplitData 1040779 where
  t0 := Elkies28.K28Z033.datum958.translatedRoot
  t1 := Elkies28.K28Z033.datum959.translatedRoot
  t2 := Elkies28.K28Z033.datum960.translatedRoot
  exponent := Elkies28.K28Z033.datum958.exponent
  root0 := Elkies28.K28Z033.datum958.root
  root1 := Elkies28.K28Z033.datum959.root
  root2 := Elkies28.K28Z033.datum960.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147243)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81375, by decide⟩ ⟨81376, by decide⟩ ⟨81377, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147243) = [(81375, 2), (81376, 2), (81377, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum958 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum959 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum960 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum958 (mem406 Elkies28.K28Z033.datum958 hm0) ⟨81375, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum959 (mem406 Elkies28.K28Z033.datum959 hm1) ⟨81376, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum960 (mem406 Elkies28.K28Z033.datum960 hm2) ⟨81377, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147243

namespace Row147244
local instance : Fact (Nat.Prime 1040833) := ⟨Elkies28.K28Z033.datum966.prime⟩
noncomputable def split : SplitData 1040833 where
  t0 := Elkies28.K28Z033.datum966.translatedRoot
  t1 := Elkies28.K28Z033.datum967.translatedRoot
  t2 := Elkies28.K28Z033.datum968.translatedRoot
  exponent := Elkies28.K28Z033.datum966.exponent
  root0 := Elkies28.K28Z033.datum966.root
  root1 := Elkies28.K28Z033.datum967.root
  root2 := Elkies28.K28Z033.datum968.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147244)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81383, by decide⟩ ⟨81384, by decide⟩ ⟨81385, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147244) = [(81383, 2), (81384, 2), (81385, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum966 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum967 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum968 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum966 (mem406 Elkies28.K28Z033.datum966 hm0) ⟨81383, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum967 (mem406 Elkies28.K28Z033.datum967 hm1) ⟨81384, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum968 (mem406 Elkies28.K28Z033.datum968 hm2) ⟨81385, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147244

namespace Row147245
local instance : Fact (Nat.Prime 1040989) := ⟨Elkies28.K28Z033.datum975.prime⟩
noncomputable def split : SplitData 1040989 where
  t0 := Elkies28.K28Z033.datum975.translatedRoot
  t1 := Elkies28.K28Z033.datum976.translatedRoot
  t2 := Elkies28.K28Z033.datum977.translatedRoot
  exponent := Elkies28.K28Z033.datum975.exponent
  root0 := Elkies28.K28Z033.datum975.root
  root1 := Elkies28.K28Z033.datum976.root
  root2 := Elkies28.K28Z033.datum977.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147245)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81392, by decide⟩ ⟨81393, by decide⟩ ⟨81394, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147245) = [(81392, 2), (81393, 2), (81394, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum975 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum976 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum977 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum975 (mem406 Elkies28.K28Z033.datum975 hm0) ⟨81392, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum976 (mem406 Elkies28.K28Z033.datum976 hm1) ⟨81393, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum977 (mem406 Elkies28.K28Z033.datum977 hm2) ⟨81394, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147245

namespace Row147246
local instance : Fact (Nat.Prime 1041121) := ⟨Elkies28.K28Z033.datum982.prime⟩
noncomputable def split : SplitData 1041121 where
  t0 := Elkies28.K28Z033.datum982.translatedRoot
  t1 := Elkies28.K28Z033.datum983.translatedRoot
  t2 := Elkies28.K28Z033.datum984.translatedRoot
  exponent := Elkies28.K28Z033.datum982.exponent
  root0 := Elkies28.K28Z033.datum982.root
  root1 := Elkies28.K28Z033.datum983.root
  root2 := Elkies28.K28Z033.datum984.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147246)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81399, by decide⟩ ⟨81400, by decide⟩ ⟨81401, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147246) = [(81399, 2), (81400, 2), (81401, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum982 ∈ Elkies28.K28C406.rawData := by simp [Elkies28.K28C406.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum983 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum984 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum982 (mem406 Elkies28.K28Z033.datum982 hm0) ⟨81399, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum983 (mem407 Elkies28.K28Z033.datum983 hm1) ⟨81400, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum984 (mem407 Elkies28.K28Z033.datum984 hm2) ⟨81401, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147246

namespace Row147247
local instance : Fact (Nat.Prime 1041127) := ⟨Elkies28.K28Z033.datum985.prime⟩
noncomputable def split : SplitData 1041127 where
  t0 := Elkies28.K28Z033.datum985.translatedRoot
  t1 := Elkies28.K28Z033.datum986.translatedRoot
  t2 := Elkies28.K28Z033.datum987.translatedRoot
  exponent := Elkies28.K28Z033.datum985.exponent
  root0 := Elkies28.K28Z033.datum985.root
  root1 := Elkies28.K28Z033.datum986.root
  root2 := Elkies28.K28Z033.datum987.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147247)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨81402, by decide⟩ ⟨81403, by decide⟩ ⟨81404, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147247) = [(81402, 2), (81403, 2), (81404, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum985 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum986 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum987 ∈ Elkies28.K28C407.rawData := by simp [Elkies28.K28C407.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z033.datum985 (mem407 Elkies28.K28Z033.datum985 hm0) ⟨81402, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum986 (mem407 Elkies28.K28Z033.datum986 hm1) ⟨81403, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z033.datum987 (mem407 Elkies28.K28Z033.datum987 hm2) ⟨81404, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147247

def part000 : List (Fin 149155) := [rowFin 147148, rowFin 147149, rowFin 147150, rowFin 147151, rowFin 147152, rowFin 147153, rowFin 147154, rowFin 147155, rowFin 147156, rowFin 147157]

def part001 : List (Fin 149155) := [rowFin 147158, rowFin 147159, rowFin 147160, rowFin 147161, rowFin 147162, rowFin 147163, rowFin 147164, rowFin 147165, rowFin 147166, rowFin 147167]

def part002 : List (Fin 149155) := [rowFin 147168, rowFin 147169, rowFin 147170, rowFin 147171, rowFin 147172, rowFin 147173, rowFin 147174, rowFin 147175, rowFin 147176, rowFin 147177]

def part003 : List (Fin 149155) := [rowFin 147178, rowFin 147179, rowFin 147180, rowFin 147181, rowFin 147182, rowFin 147183, rowFin 147184, rowFin 147185, rowFin 147186, rowFin 147187]

def part004 : List (Fin 149155) := [rowFin 147188, rowFin 147189, rowFin 147190, rowFin 147191, rowFin 147192, rowFin 147193, rowFin 147194, rowFin 147195, rowFin 147196, rowFin 147197]

def part005 : List (Fin 149155) := [rowFin 147198, rowFin 147199, rowFin 147200, rowFin 147201, rowFin 147202, rowFin 147203, rowFin 147204, rowFin 147205, rowFin 147206, rowFin 147207]

def part006 : List (Fin 149155) := [rowFin 147208, rowFin 147209, rowFin 147210, rowFin 147211, rowFin 147212, rowFin 147213, rowFin 147214, rowFin 147215, rowFin 147216, rowFin 147217]

def part007 : List (Fin 149155) := [rowFin 147218, rowFin 147219, rowFin 147220, rowFin 147221, rowFin 147222, rowFin 147223, rowFin 147224, rowFin 147225, rowFin 147226, rowFin 147227]

def part008 : List (Fin 149155) := [rowFin 147228, rowFin 147229, rowFin 147230, rowFin 147231, rowFin 147232, rowFin 147233, rowFin 147234, rowFin 147235, rowFin 147236, rowFin 147237]

def part009 : List (Fin 149155) := [rowFin 147238, rowFin 147239, rowFin 147240, rowFin 147241, rowFin 147242, rowFin 147243, rowFin 147244, rowFin 147245, rowFin 147246, rowFin 147247]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147148.done (And.intro Row147149.done (And.intro Row147150.done (And.intro Row147151.done (And.intro Row147152.done (And.intro Row147153.done (And.intro Row147154.done (And.intro Row147155.done (And.intro Row147156.done (Row147157.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147158.done (And.intro Row147159.done (And.intro Row147160.done (And.intro Row147161.done (And.intro Row147162.done (And.intro Row147163.done (And.intro Row147164.done (And.intro Row147165.done (And.intro Row147166.done (Row147167.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147168.done (And.intro Row147169.done (And.intro Row147170.done (And.intro Row147171.done (And.intro Row147172.done (And.intro Row147173.done (And.intro Row147174.done (And.intro Row147175.done (And.intro Row147176.done (Row147177.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147178.done (And.intro Row147179.done (And.intro Row147180.done (And.intro Row147181.done (And.intro Row147182.done (And.intro Row147183.done (And.intro Row147184.done (And.intro Row147185.done (And.intro Row147186.done (Row147187.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147188.done (And.intro Row147189.done (And.intro Row147190.done (And.intro Row147191.done (And.intro Row147192.done (And.intro Row147193.done (And.intro Row147194.done (And.intro Row147195.done (And.intro Row147196.done (Row147197.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147198.done (And.intro Row147199.done (And.intro Row147200.done (And.intro Row147201.done (And.intro Row147202.done (And.intro Row147203.done (And.intro Row147204.done (And.intro Row147205.done (And.intro Row147206.done (Row147207.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147208.done (And.intro Row147209.done (And.intro Row147210.done (And.intro Row147211.done (And.intro Row147212.done (And.intro Row147213.done (And.intro Row147214.done (And.intro Row147215.done (And.intro Row147216.done (Row147217.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147218.done (And.intro Row147219.done (And.intro Row147220.done (And.intro Row147221.done (And.intro Row147222.done (And.intro Row147223.done (And.intro Row147224.done (And.intro Row147225.done (And.intro Row147226.done (Row147227.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147228.done (And.intro Row147229.done (And.intro Row147230.done (And.intro Row147231.done (And.intro Row147232.done (And.intro Row147233.done (And.intro Row147234.done (And.intro Row147235.done (And.intro Row147236.done (Row147237.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147238.done (And.intro Row147239.done (And.intro Row147240.done (And.intro Row147241.done (And.intro Row147242.done (And.intro Row147243.done (And.intro Row147244.done (And.intro Row147245.done (And.intro Row147246.done (Row147247.done)))))))))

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
end Elkies28.ScalarShards.G136
