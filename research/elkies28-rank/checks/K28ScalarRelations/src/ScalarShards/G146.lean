import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Z039
import roots.K28Z040

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G146
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem433 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C433.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N006.rawData,
    Elkies28.K28T00N054.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))

private lemma mem434 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C434.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N006.rawData,
    Elkies28.K28T00N054.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))

private lemma mem435 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C435.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N006.rawData,
    Elkies28.K28T00N054.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))

private lemma mem436 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C436.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N006.rawData,
    Elkies28.K28T00N054.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))

private lemma mem437 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C437.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N006.rawData,
    Elkies28.K28T00N054.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))

namespace Row148148
local instance : Fact (Nat.Prime 1115011) := ⟨Elkies28.K28Z039.datum364.prime⟩
noncomputable def split : SplitData 1115011 where
  t0 := Elkies28.K28Z039.datum364.translatedRoot
  t1 := Elkies28.K28Z039.datum365.translatedRoot
  t2 := Elkies28.K28Z039.datum366.translatedRoot
  exponent := Elkies28.K28Z039.datum364.exponent
  root0 := Elkies28.K28Z039.datum364.root
  root1 := Elkies28.K28Z039.datum365.root
  root2 := Elkies28.K28Z039.datum366.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148148)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86781, by decide⟩ ⟨86782, by decide⟩ ⟨86783, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148148) = [(86781, 2), (86782, 2), (86783, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum364 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum365 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum366 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum364 (mem433 Elkies28.K28Z039.datum364 hm0) ⟨86781, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum365 (mem433 Elkies28.K28Z039.datum365 hm1) ⟨86782, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum366 (mem433 Elkies28.K28Z039.datum366 hm2) ⟨86783, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148148

namespace Row148149
local instance : Fact (Nat.Prime 1115027) := ⟨Elkies28.K28Z039.datum367.prime⟩
noncomputable def split : SplitData 1115027 where
  t0 := Elkies28.K28Z039.datum367.translatedRoot
  t1 := Elkies28.K28Z039.datum368.translatedRoot
  t2 := Elkies28.K28Z039.datum369.translatedRoot
  exponent := Elkies28.K28Z039.datum367.exponent
  root0 := Elkies28.K28Z039.datum367.root
  root1 := Elkies28.K28Z039.datum368.root
  root2 := Elkies28.K28Z039.datum369.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148149)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86784, by decide⟩ ⟨86785, by decide⟩ ⟨86786, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148149) = [(86784, 2), (86785, 2), (86786, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum367 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum368 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum369 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum367 (mem433 Elkies28.K28Z039.datum367 hm0) ⟨86784, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum368 (mem433 Elkies28.K28Z039.datum368 hm1) ⟨86785, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum369 (mem433 Elkies28.K28Z039.datum369 hm2) ⟨86786, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148149

namespace Row148150
local instance : Fact (Nat.Prime 1115237) := ⟨Elkies28.K28Z039.datum376.prime⟩
noncomputable def split : SplitData 1115237 where
  t0 := Elkies28.K28Z039.datum376.translatedRoot
  t1 := Elkies28.K28Z039.datum377.translatedRoot
  t2 := Elkies28.K28Z039.datum378.translatedRoot
  exponent := Elkies28.K28Z039.datum376.exponent
  root0 := Elkies28.K28Z039.datum376.root
  root1 := Elkies28.K28Z039.datum377.root
  root2 := Elkies28.K28Z039.datum378.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148150)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86793, by decide⟩ ⟨86794, by decide⟩ ⟨86795, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148150) = [(86793, 2), (86794, 2), (86795, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum376 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum377 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum378 ∈ Elkies28.K28C433.rawData := by simp [Elkies28.K28C433.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum376 (mem433 Elkies28.K28Z039.datum376 hm0) ⟨86793, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum377 (mem433 Elkies28.K28Z039.datum377 hm1) ⟨86794, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum378 (mem433 Elkies28.K28Z039.datum378 hm2) ⟨86795, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148150

namespace Row148151
local instance : Fact (Nat.Prime 1115351) := ⟨Elkies28.K28Z039.datum386.prime⟩
noncomputable def split : SplitData 1115351 where
  t0 := Elkies28.K28Z039.datum386.translatedRoot
  t1 := Elkies28.K28Z039.datum387.translatedRoot
  t2 := Elkies28.K28Z039.datum388.translatedRoot
  exponent := Elkies28.K28Z039.datum386.exponent
  root0 := Elkies28.K28Z039.datum386.root
  root1 := Elkies28.K28Z039.datum387.root
  root2 := Elkies28.K28Z039.datum388.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148151)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86803, by decide⟩ ⟨86804, by decide⟩ ⟨86805, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148151) = [(86803, 2), (86804, 2), (86805, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum386 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum387 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum388 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum386 (mem434 Elkies28.K28Z039.datum386 hm0) ⟨86803, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum387 (mem434 Elkies28.K28Z039.datum387 hm1) ⟨86804, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum388 (mem434 Elkies28.K28Z039.datum388 hm2) ⟨86805, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148151

namespace Row148152
local instance : Fact (Nat.Prime 1115407) := ⟨Elkies28.K28Z039.datum391.prime⟩
noncomputable def split : SplitData 1115407 where
  t0 := Elkies28.K28Z039.datum391.translatedRoot
  t1 := Elkies28.K28Z039.datum392.translatedRoot
  t2 := Elkies28.K28Z039.datum393.translatedRoot
  exponent := Elkies28.K28Z039.datum391.exponent
  root0 := Elkies28.K28Z039.datum391.root
  root1 := Elkies28.K28Z039.datum392.root
  root2 := Elkies28.K28Z039.datum393.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148152)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86808, by decide⟩ ⟨86809, by decide⟩ ⟨86810, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148152) = [(86808, 2), (86809, 2), (86810, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum391 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum392 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum393 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum391 (mem434 Elkies28.K28Z039.datum391 hm0) ⟨86808, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum392 (mem434 Elkies28.K28Z039.datum392 hm1) ⟨86809, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum393 (mem434 Elkies28.K28Z039.datum393 hm2) ⟨86810, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148152

namespace Row148153
local instance : Fact (Nat.Prime 1115497) := ⟨Elkies28.K28Z039.datum396.prime⟩
noncomputable def split : SplitData 1115497 where
  t0 := Elkies28.K28Z039.datum396.translatedRoot
  t1 := Elkies28.K28Z039.datum397.translatedRoot
  t2 := Elkies28.K28Z039.datum398.translatedRoot
  exponent := Elkies28.K28Z039.datum396.exponent
  root0 := Elkies28.K28Z039.datum396.root
  root1 := Elkies28.K28Z039.datum397.root
  root2 := Elkies28.K28Z039.datum398.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148153)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86813, by decide⟩ ⟨86814, by decide⟩ ⟨86815, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148153) = [(86813, 2), (86814, 2), (86815, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum396 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum397 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum398 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum396 (mem434 Elkies28.K28Z039.datum396 hm0) ⟨86813, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum397 (mem434 Elkies28.K28Z039.datum397 hm1) ⟨86814, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum398 (mem434 Elkies28.K28Z039.datum398 hm2) ⟨86815, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148153

namespace Row148154
local instance : Fact (Nat.Prime 1115533) := ⟨Elkies28.K28Z039.datum401.prime⟩
noncomputable def split : SplitData 1115533 where
  t0 := Elkies28.K28Z039.datum401.translatedRoot
  t1 := Elkies28.K28Z039.datum402.translatedRoot
  t2 := Elkies28.K28Z039.datum403.translatedRoot
  exponent := Elkies28.K28Z039.datum401.exponent
  root0 := Elkies28.K28Z039.datum401.root
  root1 := Elkies28.K28Z039.datum402.root
  root2 := Elkies28.K28Z039.datum403.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148154)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86818, by decide⟩ ⟨86819, by decide⟩ ⟨86820, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148154) = [(86818, 2), (86819, 2), (86820, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum401 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum402 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum403 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum401 (mem434 Elkies28.K28Z039.datum401 hm0) ⟨86818, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum402 (mem434 Elkies28.K28Z039.datum402 hm1) ⟨86819, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum403 (mem434 Elkies28.K28Z039.datum403 hm2) ⟨86820, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148154

namespace Row148155
local instance : Fact (Nat.Prime 1115633) := ⟨Elkies28.K28Z039.datum409.prime⟩
noncomputable def split : SplitData 1115633 where
  t0 := Elkies28.K28Z039.datum409.translatedRoot
  t1 := Elkies28.K28Z039.datum410.translatedRoot
  t2 := Elkies28.K28Z039.datum411.translatedRoot
  exponent := Elkies28.K28Z039.datum409.exponent
  root0 := Elkies28.K28Z039.datum409.root
  root1 := Elkies28.K28Z039.datum410.root
  root2 := Elkies28.K28Z039.datum411.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148155)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86826, by decide⟩ ⟨86827, by decide⟩ ⟨86828, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148155) = [(86826, 2), (86827, 2), (86828, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum409 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum410 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum411 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum409 (mem434 Elkies28.K28Z039.datum409 hm0) ⟨86826, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum410 (mem434 Elkies28.K28Z039.datum410 hm1) ⟨86827, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum411 (mem434 Elkies28.K28Z039.datum411 hm2) ⟨86828, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148155

namespace Row148156
local instance : Fact (Nat.Prime 1115711) := ⟨Elkies28.K28Z039.datum416.prime⟩
noncomputable def split : SplitData 1115711 where
  t0 := Elkies28.K28Z039.datum416.translatedRoot
  t1 := Elkies28.K28Z039.datum417.translatedRoot
  t2 := Elkies28.K28Z039.datum418.translatedRoot
  exponent := Elkies28.K28Z039.datum416.exponent
  root0 := Elkies28.K28Z039.datum416.root
  root1 := Elkies28.K28Z039.datum417.root
  root2 := Elkies28.K28Z039.datum418.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148156)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86833, by decide⟩ ⟨86834, by decide⟩ ⟨86835, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148156) = [(86833, 2), (86834, 2), (86835, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum416 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum417 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum418 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum416 (mem434 Elkies28.K28Z039.datum416 hm0) ⟨86833, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum417 (mem434 Elkies28.K28Z039.datum417 hm1) ⟨86834, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum418 (mem434 Elkies28.K28Z039.datum418 hm2) ⟨86835, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148156

namespace Row148157
local instance : Fact (Nat.Prime 1115911) := ⟨Elkies28.K28Z039.datum426.prime⟩
noncomputable def split : SplitData 1115911 where
  t0 := Elkies28.K28Z039.datum426.translatedRoot
  t1 := Elkies28.K28Z039.datum427.translatedRoot
  t2 := Elkies28.K28Z039.datum428.translatedRoot
  exponent := Elkies28.K28Z039.datum426.exponent
  root0 := Elkies28.K28Z039.datum426.root
  root1 := Elkies28.K28Z039.datum427.root
  root2 := Elkies28.K28Z039.datum428.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148157)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86843, by decide⟩ ⟨86844, by decide⟩ ⟨86845, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148157) = [(86843, 2), (86844, 2), (86845, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum426 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum427 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum428 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum426 (mem434 Elkies28.K28Z039.datum426 hm0) ⟨86843, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum427 (mem434 Elkies28.K28Z039.datum427 hm1) ⟨86844, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum428 (mem434 Elkies28.K28Z039.datum428 hm2) ⟨86845, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148157

namespace Row148158
local instance : Fact (Nat.Prime 1116107) := ⟨Elkies28.K28Z039.datum435.prime⟩
noncomputable def split : SplitData 1116107 where
  t0 := Elkies28.K28Z039.datum435.translatedRoot
  t1 := Elkies28.K28Z039.datum436.translatedRoot
  t2 := Elkies28.K28Z039.datum437.translatedRoot
  exponent := Elkies28.K28Z039.datum435.exponent
  root0 := Elkies28.K28Z039.datum435.root
  root1 := Elkies28.K28Z039.datum436.root
  root2 := Elkies28.K28Z039.datum437.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148158)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86852, by decide⟩ ⟨86853, by decide⟩ ⟨86854, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148158) = [(86852, 2), (86853, 2), (86854, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum435 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum436 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum437 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum435 (mem434 Elkies28.K28Z039.datum435 hm0) ⟨86852, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum436 (mem434 Elkies28.K28Z039.datum436 hm1) ⟨86853, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum437 (mem434 Elkies28.K28Z039.datum437 hm2) ⟨86854, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148158

namespace Row148159
local instance : Fact (Nat.Prime 1116229) := ⟨Elkies28.K28Z039.datum441.prime⟩
noncomputable def split : SplitData 1116229 where
  t0 := Elkies28.K28Z039.datum441.translatedRoot
  t1 := Elkies28.K28Z039.datum442.translatedRoot
  t2 := Elkies28.K28Z039.datum443.translatedRoot
  exponent := Elkies28.K28Z039.datum441.exponent
  root0 := Elkies28.K28Z039.datum441.root
  root1 := Elkies28.K28Z039.datum442.root
  root2 := Elkies28.K28Z039.datum443.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148159)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86858, by decide⟩ ⟨86859, by decide⟩ ⟨86860, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148159) = [(86858, 2), (86859, 2), (86860, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum441 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum442 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum443 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum441 (mem434 Elkies28.K28Z039.datum441 hm0) ⟨86858, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum442 (mem434 Elkies28.K28Z039.datum442 hm1) ⟨86859, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum443 (mem434 Elkies28.K28Z039.datum443 hm2) ⟨86860, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148159

namespace Row148160
local instance : Fact (Nat.Prime 1116439) := ⟨Elkies28.K28Z039.datum455.prime⟩
noncomputable def split : SplitData 1116439 where
  t0 := Elkies28.K28Z039.datum455.translatedRoot
  t1 := Elkies28.K28Z039.datum456.translatedRoot
  t2 := Elkies28.K28Z039.datum457.translatedRoot
  exponent := Elkies28.K28Z039.datum455.exponent
  root0 := Elkies28.K28Z039.datum455.root
  root1 := Elkies28.K28Z039.datum456.root
  root2 := Elkies28.K28Z039.datum457.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148160)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86872, by decide⟩ ⟨86873, by decide⟩ ⟨86874, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148160) = [(86872, 2), (86873, 2), (86874, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum455 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum456 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum457 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum455 (mem434 Elkies28.K28Z039.datum455 hm0) ⟨86872, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum456 (mem434 Elkies28.K28Z039.datum456 hm1) ⟨86873, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum457 (mem434 Elkies28.K28Z039.datum457 hm2) ⟨86874, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148160

namespace Row148161
local instance : Fact (Nat.Prime 1116449) := ⟨Elkies28.K28Z039.datum458.prime⟩
noncomputable def split : SplitData 1116449 where
  t0 := Elkies28.K28Z039.datum458.translatedRoot
  t1 := Elkies28.K28Z039.datum459.translatedRoot
  t2 := Elkies28.K28Z039.datum460.translatedRoot
  exponent := Elkies28.K28Z039.datum458.exponent
  root0 := Elkies28.K28Z039.datum458.root
  root1 := Elkies28.K28Z039.datum459.root
  root2 := Elkies28.K28Z039.datum460.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148161)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86875, by decide⟩ ⟨86876, by decide⟩ ⟨86877, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148161) = [(86875, 2), (86876, 2), (86877, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum458 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum459 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum460 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum458 (mem434 Elkies28.K28Z039.datum458 hm0) ⟨86875, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum459 (mem434 Elkies28.K28Z039.datum459 hm1) ⟨86876, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum460 (mem434 Elkies28.K28Z039.datum460 hm2) ⟨86877, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148161

namespace Row148162
local instance : Fact (Nat.Prime 1116523) := ⟨Elkies28.K28Z039.datum463.prime⟩
noncomputable def split : SplitData 1116523 where
  t0 := Elkies28.K28Z039.datum463.translatedRoot
  t1 := Elkies28.K28Z039.datum464.translatedRoot
  t2 := Elkies28.K28Z039.datum465.translatedRoot
  exponent := Elkies28.K28Z039.datum463.exponent
  root0 := Elkies28.K28Z039.datum463.root
  root1 := Elkies28.K28Z039.datum464.root
  root2 := Elkies28.K28Z039.datum465.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148162)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86880, by decide⟩ ⟨86881, by decide⟩ ⟨86882, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148162) = [(86880, 2), (86881, 2), (86882, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum463 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum464 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum465 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum463 (mem434 Elkies28.K28Z039.datum463 hm0) ⟨86880, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum464 (mem434 Elkies28.K28Z039.datum464 hm1) ⟨86881, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum465 (mem434 Elkies28.K28Z039.datum465 hm2) ⟨86882, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148162

namespace Row148163
local instance : Fact (Nat.Prime 1116569) := ⟨Elkies28.K28Z039.datum467.prime⟩
noncomputable def split : SplitData 1116569 where
  t0 := Elkies28.K28Z039.datum467.translatedRoot
  t1 := Elkies28.K28Z039.datum468.translatedRoot
  t2 := Elkies28.K28Z039.datum469.translatedRoot
  exponent := Elkies28.K28Z039.datum467.exponent
  root0 := Elkies28.K28Z039.datum467.root
  root1 := Elkies28.K28Z039.datum468.root
  root2 := Elkies28.K28Z039.datum469.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148163)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86884, by decide⟩ ⟨86885, by decide⟩ ⟨86886, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148163) = [(86884, 2), (86885, 2), (86886, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum467 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum468 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum469 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum467 (mem434 Elkies28.K28Z039.datum467 hm0) ⟨86884, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum468 (mem434 Elkies28.K28Z039.datum468 hm1) ⟨86885, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum469 (mem434 Elkies28.K28Z039.datum469 hm2) ⟨86886, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148163

namespace Row148164
local instance : Fact (Nat.Prime 1116677) := ⟨Elkies28.K28Z039.datum475.prime⟩
noncomputable def split : SplitData 1116677 where
  t0 := Elkies28.K28Z039.datum475.translatedRoot
  t1 := Elkies28.K28Z039.datum476.translatedRoot
  t2 := Elkies28.K28Z039.datum477.translatedRoot
  exponent := Elkies28.K28Z039.datum475.exponent
  root0 := Elkies28.K28Z039.datum475.root
  root1 := Elkies28.K28Z039.datum476.root
  root2 := Elkies28.K28Z039.datum477.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148164)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86892, by decide⟩ ⟨86893, by decide⟩ ⟨86894, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148164) = [(86892, 2), (86893, 2), (86894, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum475 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum476 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum477 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum475 (mem434 Elkies28.K28Z039.datum475 hm0) ⟨86892, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum476 (mem434 Elkies28.K28Z039.datum476 hm1) ⟨86893, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum477 (mem434 Elkies28.K28Z039.datum477 hm2) ⟨86894, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148164

namespace Row148165
local instance : Fact (Nat.Prime 1116859) := ⟨Elkies28.K28Z039.datum484.prime⟩
noncomputable def split : SplitData 1116859 where
  t0 := Elkies28.K28Z039.datum484.translatedRoot
  t1 := Elkies28.K28Z039.datum485.translatedRoot
  t2 := Elkies28.K28Z039.datum486.translatedRoot
  exponent := Elkies28.K28Z039.datum484.exponent
  root0 := Elkies28.K28Z039.datum484.root
  root1 := Elkies28.K28Z039.datum485.root
  root2 := Elkies28.K28Z039.datum486.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148165)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86901, by decide⟩ ⟨86902, by decide⟩ ⟨86903, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148165) = [(86901, 2), (86902, 2), (86903, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum484 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum485 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum486 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum484 (mem434 Elkies28.K28Z039.datum484 hm0) ⟨86901, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum485 (mem434 Elkies28.K28Z039.datum485 hm1) ⟨86902, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum486 (mem434 Elkies28.K28Z039.datum486 hm2) ⟨86903, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148165

namespace Row148166
local instance : Fact (Nat.Prime 1116911) := ⟨Elkies28.K28Z039.datum488.prime⟩
noncomputable def split : SplitData 1116911 where
  t0 := Elkies28.K28Z039.datum488.translatedRoot
  t1 := Elkies28.K28Z039.datum489.translatedRoot
  t2 := Elkies28.K28Z039.datum490.translatedRoot
  exponent := Elkies28.K28Z039.datum488.exponent
  root0 := Elkies28.K28Z039.datum488.root
  root1 := Elkies28.K28Z039.datum489.root
  root2 := Elkies28.K28Z039.datum490.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148166)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86905, by decide⟩ ⟨86906, by decide⟩ ⟨86907, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148166) = [(86905, 2), (86906, 2), (86907, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum488 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum489 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum490 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum488 (mem434 Elkies28.K28Z039.datum488 hm0) ⟨86905, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum489 (mem434 Elkies28.K28Z039.datum489 hm1) ⟨86906, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum490 (mem434 Elkies28.K28Z039.datum490 hm2) ⟨86907, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148166

namespace Row148167
local instance : Fact (Nat.Prime 1117013) := ⟨Elkies28.K28Z039.datum496.prime⟩
noncomputable def split : SplitData 1117013 where
  t0 := Elkies28.K28Z039.datum496.translatedRoot
  t1 := Elkies28.K28Z039.datum497.translatedRoot
  t2 := Elkies28.K28Z039.datum498.translatedRoot
  exponent := Elkies28.K28Z039.datum496.exponent
  root0 := Elkies28.K28Z039.datum496.root
  root1 := Elkies28.K28Z039.datum497.root
  root2 := Elkies28.K28Z039.datum498.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148167)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86913, by decide⟩ ⟨86914, by decide⟩ ⟨86915, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148167) = [(86913, 2), (86914, 2), (86915, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum496 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum497 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum498 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum496 (mem434 Elkies28.K28Z039.datum496 hm0) ⟨86913, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum497 (mem434 Elkies28.K28Z039.datum497 hm1) ⟨86914, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum498 (mem434 Elkies28.K28Z039.datum498 hm2) ⟨86915, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148167

namespace Row148168
local instance : Fact (Nat.Prime 1117027) := ⟨Elkies28.K28Z039.datum499.prime⟩
noncomputable def split : SplitData 1117027 where
  t0 := Elkies28.K28Z039.datum499.translatedRoot
  t1 := Elkies28.K28Z039.datum500.translatedRoot
  t2 := Elkies28.K28Z039.datum501.translatedRoot
  exponent := Elkies28.K28Z039.datum499.exponent
  root0 := Elkies28.K28Z039.datum499.root
  root1 := Elkies28.K28Z039.datum500.root
  root2 := Elkies28.K28Z039.datum501.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148168)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86916, by decide⟩ ⟨86917, by decide⟩ ⟨86918, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148168) = [(86916, 2), (86917, 2), (86918, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum499 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum500 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum501 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum499 (mem434 Elkies28.K28Z039.datum499 hm0) ⟨86916, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum500 (mem434 Elkies28.K28Z039.datum500 hm1) ⟨86917, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum501 (mem434 Elkies28.K28Z039.datum501 hm2) ⟨86918, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148168

namespace Row148169
local instance : Fact (Nat.Prime 1117247) := ⟨Elkies28.K28Z039.datum508.prime⟩
noncomputable def split : SplitData 1117247 where
  t0 := Elkies28.K28Z039.datum508.translatedRoot
  t1 := Elkies28.K28Z039.datum509.translatedRoot
  t2 := Elkies28.K28Z039.datum510.translatedRoot
  exponent := Elkies28.K28Z039.datum508.exponent
  root0 := Elkies28.K28Z039.datum508.root
  root1 := Elkies28.K28Z039.datum509.root
  root2 := Elkies28.K28Z039.datum510.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148169)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86925, by decide⟩ ⟨86926, by decide⟩ ⟨86927, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148169) = [(86925, 2), (86926, 2), (86927, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum508 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum509 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum510 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum508 (mem434 Elkies28.K28Z039.datum508 hm0) ⟨86925, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum509 (mem434 Elkies28.K28Z039.datum509 hm1) ⟨86926, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum510 (mem434 Elkies28.K28Z039.datum510 hm2) ⟨86927, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148169

namespace Row148170
local instance : Fact (Nat.Prime 1117253) := ⟨Elkies28.K28Z039.datum511.prime⟩
noncomputable def split : SplitData 1117253 where
  t0 := Elkies28.K28Z039.datum511.translatedRoot
  t1 := Elkies28.K28Z039.datum512.translatedRoot
  t2 := Elkies28.K28Z039.datum513.translatedRoot
  exponent := Elkies28.K28Z039.datum511.exponent
  root0 := Elkies28.K28Z039.datum511.root
  root1 := Elkies28.K28Z039.datum512.root
  root2 := Elkies28.K28Z039.datum513.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148170)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86928, by decide⟩ ⟨86929, by decide⟩ ⟨86930, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148170) = [(86928, 2), (86929, 2), (86930, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum511 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum512 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum513 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum511 (mem434 Elkies28.K28Z039.datum511 hm0) ⟨86928, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum512 (mem434 Elkies28.K28Z039.datum512 hm1) ⟨86929, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum513 (mem434 Elkies28.K28Z039.datum513 hm2) ⟨86930, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148170

namespace Row148171
local instance : Fact (Nat.Prime 1117321) := ⟨Elkies28.K28Z039.datum517.prime⟩
noncomputable def split : SplitData 1117321 where
  t0 := Elkies28.K28Z039.datum517.translatedRoot
  t1 := Elkies28.K28Z039.datum518.translatedRoot
  t2 := Elkies28.K28Z039.datum519.translatedRoot
  exponent := Elkies28.K28Z039.datum517.exponent
  root0 := Elkies28.K28Z039.datum517.root
  root1 := Elkies28.K28Z039.datum518.root
  root2 := Elkies28.K28Z039.datum519.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148171)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86934, by decide⟩ ⟨86935, by decide⟩ ⟨86936, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148171) = [(86934, 2), (86935, 2), (86936, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum517 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum518 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum519 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum517 (mem434 Elkies28.K28Z039.datum517 hm0) ⟨86934, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum518 (mem434 Elkies28.K28Z039.datum518 hm1) ⟨86935, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum519 (mem434 Elkies28.K28Z039.datum519 hm2) ⟨86936, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148171

namespace Row148172
local instance : Fact (Nat.Prime 1117483) := ⟨Elkies28.K28Z039.datum528.prime⟩
noncomputable def split : SplitData 1117483 where
  t0 := Elkies28.K28Z039.datum528.translatedRoot
  t1 := Elkies28.K28Z039.datum529.translatedRoot
  t2 := Elkies28.K28Z039.datum530.translatedRoot
  exponent := Elkies28.K28Z039.datum528.exponent
  root0 := Elkies28.K28Z039.datum528.root
  root1 := Elkies28.K28Z039.datum529.root
  root2 := Elkies28.K28Z039.datum530.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148172)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86945, by decide⟩ ⟨86946, by decide⟩ ⟨86947, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148172) = [(86945, 2), (86946, 2), (86947, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum528 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum529 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum530 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum528 (mem434 Elkies28.K28Z039.datum528 hm0) ⟨86945, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum529 (mem434 Elkies28.K28Z039.datum529 hm1) ⟨86946, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum530 (mem434 Elkies28.K28Z039.datum530 hm2) ⟨86947, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148172

namespace Row148173
local instance : Fact (Nat.Prime 1117553) := ⟨Elkies28.K28Z039.datum533.prime⟩
noncomputable def split : SplitData 1117553 where
  t0 := Elkies28.K28Z039.datum533.translatedRoot
  t1 := Elkies28.K28Z039.datum534.translatedRoot
  t2 := Elkies28.K28Z039.datum535.translatedRoot
  exponent := Elkies28.K28Z039.datum533.exponent
  root0 := Elkies28.K28Z039.datum533.root
  root1 := Elkies28.K28Z039.datum534.root
  root2 := Elkies28.K28Z039.datum535.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148173)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86950, by decide⟩ ⟨86951, by decide⟩ ⟨86952, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148173) = [(86950, 2), (86951, 2), (86952, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum533 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum534 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum535 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum533 (mem434 Elkies28.K28Z039.datum533 hm0) ⟨86950, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum534 (mem434 Elkies28.K28Z039.datum534 hm1) ⟨86951, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum535 (mem434 Elkies28.K28Z039.datum535 hm2) ⟨86952, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148173

namespace Row148174
local instance : Fact (Nat.Prime 1117609) := ⟨Elkies28.K28Z039.datum539.prime⟩
noncomputable def split : SplitData 1117609 where
  t0 := Elkies28.K28Z039.datum539.translatedRoot
  t1 := Elkies28.K28Z039.datum540.translatedRoot
  t2 := Elkies28.K28Z039.datum541.translatedRoot
  exponent := Elkies28.K28Z039.datum539.exponent
  root0 := Elkies28.K28Z039.datum539.root
  root1 := Elkies28.K28Z039.datum540.root
  root2 := Elkies28.K28Z039.datum541.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148174)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86956, by decide⟩ ⟨86957, by decide⟩ ⟨86958, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148174) = [(86956, 2), (86957, 2), (86958, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum539 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum540 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum541 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum539 (mem434 Elkies28.K28Z039.datum539 hm0) ⟨86956, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum540 (mem434 Elkies28.K28Z039.datum540 hm1) ⟨86957, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum541 (mem434 Elkies28.K28Z039.datum541 hm2) ⟨86958, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148174

namespace Row148175
local instance : Fact (Nat.Prime 1117741) := ⟨Elkies28.K28Z039.datum548.prime⟩
noncomputable def split : SplitData 1117741 where
  t0 := Elkies28.K28Z039.datum548.translatedRoot
  t1 := Elkies28.K28Z039.datum549.translatedRoot
  t2 := Elkies28.K28Z039.datum550.translatedRoot
  exponent := Elkies28.K28Z039.datum548.exponent
  root0 := Elkies28.K28Z039.datum548.root
  root1 := Elkies28.K28Z039.datum549.root
  root2 := Elkies28.K28Z039.datum550.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148175)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86965, by decide⟩ ⟨86966, by decide⟩ ⟨86967, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148175) = [(86965, 2), (86966, 2), (86967, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum548 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum549 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum550 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum548 (mem434 Elkies28.K28Z039.datum548 hm0) ⟨86965, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum549 (mem434 Elkies28.K28Z039.datum549 hm1) ⟨86966, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum550 (mem434 Elkies28.K28Z039.datum550 hm2) ⟨86967, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148175

namespace Row148176
local instance : Fact (Nat.Prime 1117769) := ⟨Elkies28.K28Z039.datum552.prime⟩
noncomputable def split : SplitData 1117769 where
  t0 := Elkies28.K28Z039.datum552.translatedRoot
  t1 := Elkies28.K28Z039.datum553.translatedRoot
  t2 := Elkies28.K28Z039.datum554.translatedRoot
  exponent := Elkies28.K28Z039.datum552.exponent
  root0 := Elkies28.K28Z039.datum552.root
  root1 := Elkies28.K28Z039.datum553.root
  root2 := Elkies28.K28Z039.datum554.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148176)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86969, by decide⟩ ⟨86970, by decide⟩ ⟨86971, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148176) = [(86969, 2), (86970, 2), (86971, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum552 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum553 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum554 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum552 (mem434 Elkies28.K28Z039.datum552 hm0) ⟨86969, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum553 (mem434 Elkies28.K28Z039.datum553 hm1) ⟨86970, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum554 (mem434 Elkies28.K28Z039.datum554 hm2) ⟨86971, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148176

namespace Row148177
local instance : Fact (Nat.Prime 1117877) := ⟨Elkies28.K28Z039.datum561.prime⟩
noncomputable def split : SplitData 1117877 where
  t0 := Elkies28.K28Z039.datum561.translatedRoot
  t1 := Elkies28.K28Z039.datum562.translatedRoot
  t2 := Elkies28.K28Z039.datum563.translatedRoot
  exponent := Elkies28.K28Z039.datum561.exponent
  root0 := Elkies28.K28Z039.datum561.root
  root1 := Elkies28.K28Z039.datum562.root
  root2 := Elkies28.K28Z039.datum563.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148177)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86978, by decide⟩ ⟨86979, by decide⟩ ⟨86980, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148177) = [(86978, 2), (86979, 2), (86980, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum561 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum562 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum563 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum561 (mem434 Elkies28.K28Z039.datum561 hm0) ⟨86978, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum562 (mem434 Elkies28.K28Z039.datum562 hm1) ⟨86979, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum563 (mem434 Elkies28.K28Z039.datum563 hm2) ⟨86980, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148177

namespace Row148178
local instance : Fact (Nat.Prime 1117901) := ⟨Elkies28.K28Z039.datum564.prime⟩
noncomputable def split : SplitData 1117901 where
  t0 := Elkies28.K28Z039.datum564.translatedRoot
  t1 := Elkies28.K28Z039.datum565.translatedRoot
  t2 := Elkies28.K28Z039.datum566.translatedRoot
  exponent := Elkies28.K28Z039.datum564.exponent
  root0 := Elkies28.K28Z039.datum564.root
  root1 := Elkies28.K28Z039.datum565.root
  root2 := Elkies28.K28Z039.datum566.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148178)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86981, by decide⟩ ⟨86982, by decide⟩ ⟨86983, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148178) = [(86981, 2), (86982, 2), (86983, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum564 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum565 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum566 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum564 (mem434 Elkies28.K28Z039.datum564 hm0) ⟨86981, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum565 (mem434 Elkies28.K28Z039.datum565 hm1) ⟨86982, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum566 (mem434 Elkies28.K28Z039.datum566 hm2) ⟨86983, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148178

namespace Row148179
local instance : Fact (Nat.Prime 1118003) := ⟨Elkies28.K28Z039.datum571.prime⟩
noncomputable def split : SplitData 1118003 where
  t0 := Elkies28.K28Z039.datum571.translatedRoot
  t1 := Elkies28.K28Z039.datum572.translatedRoot
  t2 := Elkies28.K28Z039.datum573.translatedRoot
  exponent := Elkies28.K28Z039.datum571.exponent
  root0 := Elkies28.K28Z039.datum571.root
  root1 := Elkies28.K28Z039.datum572.root
  root2 := Elkies28.K28Z039.datum573.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148179)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86988, by decide⟩ ⟨86989, by decide⟩ ⟨86990, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148179) = [(86988, 2), (86989, 2), (86990, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum571 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum572 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum573 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum571 (mem434 Elkies28.K28Z039.datum571 hm0) ⟨86988, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum572 (mem434 Elkies28.K28Z039.datum572 hm1) ⟨86989, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum573 (mem434 Elkies28.K28Z039.datum573 hm2) ⟨86990, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148179

namespace Row148180
local instance : Fact (Nat.Prime 1118063) := ⟨Elkies28.K28Z039.datum576.prime⟩
noncomputable def split : SplitData 1118063 where
  t0 := Elkies28.K28Z039.datum576.translatedRoot
  t1 := Elkies28.K28Z039.datum577.translatedRoot
  t2 := Elkies28.K28Z039.datum578.translatedRoot
  exponent := Elkies28.K28Z039.datum576.exponent
  root0 := Elkies28.K28Z039.datum576.root
  root1 := Elkies28.K28Z039.datum577.root
  root2 := Elkies28.K28Z039.datum578.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148180)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨86993, by decide⟩ ⟨86994, by decide⟩ ⟨86995, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148180) = [(86993, 2), (86994, 2), (86995, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum576 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum577 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum578 ∈ Elkies28.K28C434.rawData := by simp [Elkies28.K28C434.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum576 (mem434 Elkies28.K28Z039.datum576 hm0) ⟨86993, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum577 (mem434 Elkies28.K28Z039.datum577 hm1) ⟨86994, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum578 (mem434 Elkies28.K28Z039.datum578 hm2) ⟨86995, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148180

namespace Row148181
local instance : Fact (Nat.Prime 1118197) := ⟨Elkies28.K28Z039.datum584.prime⟩
noncomputable def split : SplitData 1118197 where
  t0 := Elkies28.K28Z039.datum584.translatedRoot
  t1 := Elkies28.K28Z039.datum585.translatedRoot
  t2 := Elkies28.K28Z039.datum586.translatedRoot
  exponent := Elkies28.K28Z039.datum584.exponent
  root0 := Elkies28.K28Z039.datum584.root
  root1 := Elkies28.K28Z039.datum585.root
  root2 := Elkies28.K28Z039.datum586.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148181)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87001, by decide⟩ ⟨87002, by decide⟩ ⟨87003, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148181) = [(87001, 2), (87002, 2), (87003, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum584 ∈ Elkies28.K28C435.rawData := by simp [Elkies28.K28C435.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum585 ∈ Elkies28.K28C435.rawData := by simp [Elkies28.K28C435.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum586 ∈ Elkies28.K28C435.rawData := by simp [Elkies28.K28C435.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum584 (mem435 Elkies28.K28Z039.datum584 hm0) ⟨87001, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum585 (mem435 Elkies28.K28Z039.datum585 hm1) ⟨87002, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum586 (mem435 Elkies28.K28Z039.datum586 hm2) ⟨87003, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148181

namespace Row148182
local instance : Fact (Nat.Prime 1118339) := ⟨Elkies28.K28Z039.datum591.prime⟩
noncomputable def split : SplitData 1118339 where
  t0 := Elkies28.K28Z039.datum591.translatedRoot
  t1 := Elkies28.K28Z039.datum592.translatedRoot
  t2 := Elkies28.K28Z039.datum593.translatedRoot
  exponent := Elkies28.K28Z039.datum591.exponent
  root0 := Elkies28.K28Z039.datum591.root
  root1 := Elkies28.K28Z039.datum592.root
  root2 := Elkies28.K28Z039.datum593.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148182)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87008, by decide⟩ ⟨87009, by decide⟩ ⟨87010, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148182) = [(87008, 2), (87009, 2), (87010, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum591 ∈ Elkies28.K28C435.rawData := by simp [Elkies28.K28C435.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum592 ∈ Elkies28.K28C435.rawData := by simp [Elkies28.K28C435.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum593 ∈ Elkies28.K28C435.rawData := by simp [Elkies28.K28C435.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum591 (mem435 Elkies28.K28Z039.datum591 hm0) ⟨87008, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum592 (mem435 Elkies28.K28Z039.datum592 hm1) ⟨87009, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum593 (mem435 Elkies28.K28Z039.datum593 hm2) ⟨87010, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148182

namespace Row148183
local instance : Fact (Nat.Prime 1118837) := ⟨Elkies28.K28Z039.datum614.prime⟩
noncomputable def split : SplitData 1118837 where
  t0 := Elkies28.K28Z039.datum614.translatedRoot
  t1 := Elkies28.K28Z039.datum615.translatedRoot
  t2 := Elkies28.K28Z039.datum616.translatedRoot
  exponent := Elkies28.K28Z039.datum614.exponent
  root0 := Elkies28.K28Z039.datum614.root
  root1 := Elkies28.K28Z039.datum615.root
  root2 := Elkies28.K28Z039.datum616.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148183)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87031, by decide⟩ ⟨87032, by decide⟩ ⟨87033, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148183) = [(87031, 2), (87032, 2), (87033, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum614 ∈ Elkies28.K28C435.rawData := by simp [Elkies28.K28C435.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum615 ∈ Elkies28.K28C435.rawData := by simp [Elkies28.K28C435.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum616 ∈ Elkies28.K28C435.rawData := by simp [Elkies28.K28C435.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum614 (mem435 Elkies28.K28Z039.datum614 hm0) ⟨87031, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum615 (mem435 Elkies28.K28Z039.datum615 hm1) ⟨87032, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum616 (mem435 Elkies28.K28Z039.datum616 hm2) ⟨87033, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148183

namespace Row148184
local instance : Fact (Nat.Prime 1118921) := ⟨Elkies28.K28Z039.datum621.prime⟩
noncomputable def split : SplitData 1118921 where
  t0 := Elkies28.K28Z039.datum621.translatedRoot
  t1 := Elkies28.K28Z039.datum622.translatedRoot
  t2 := Elkies28.K28Z039.datum623.translatedRoot
  exponent := Elkies28.K28Z039.datum621.exponent
  root0 := Elkies28.K28Z039.datum621.root
  root1 := Elkies28.K28Z039.datum622.root
  root2 := Elkies28.K28Z039.datum623.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148184)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87038, by decide⟩ ⟨87039, by decide⟩ ⟨87040, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148184) = [(87038, 2), (87039, 2), (87040, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum621 ∈ Elkies28.K28C435.rawData := by simp [Elkies28.K28C435.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum622 ∈ Elkies28.K28C435.rawData := by simp [Elkies28.K28C435.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum623 ∈ Elkies28.K28C435.rawData := by simp [Elkies28.K28C435.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum621 (mem435 Elkies28.K28Z039.datum621 hm0) ⟨87038, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum622 (mem435 Elkies28.K28Z039.datum622 hm1) ⟨87039, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum623 (mem435 Elkies28.K28Z039.datum623 hm2) ⟨87040, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148184

namespace Row148185
local instance : Fact (Nat.Prime 1119169) := ⟨Elkies28.K28Z039.datum628.prime⟩
noncomputable def split : SplitData 1119169 where
  t0 := Elkies28.K28Z039.datum628.translatedRoot
  t1 := Elkies28.K28Z039.datum629.translatedRoot
  t2 := Elkies28.K28Z039.datum630.translatedRoot
  exponent := Elkies28.K28Z039.datum628.exponent
  root0 := Elkies28.K28Z039.datum628.root
  root1 := Elkies28.K28Z039.datum629.root
  root2 := Elkies28.K28Z039.datum630.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148185)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87045, by decide⟩ ⟨87046, by decide⟩ ⟨87047, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148185) = [(87045, 2), (87046, 2), (87047, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum628 ∈ Elkies28.K28C435.rawData := by simp [Elkies28.K28C435.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum629 ∈ Elkies28.K28C435.rawData := by simp [Elkies28.K28C435.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum630 ∈ Elkies28.K28C435.rawData := by simp [Elkies28.K28C435.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum628 (mem435 Elkies28.K28Z039.datum628 hm0) ⟨87045, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum629 (mem435 Elkies28.K28Z039.datum629 hm1) ⟨87046, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum630 (mem435 Elkies28.K28Z039.datum630 hm2) ⟨87047, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148185

namespace Row148186
local instance : Fact (Nat.Prime 1119227) := ⟨Elkies28.K28Z039.datum633.prime⟩
noncomputable def split : SplitData 1119227 where
  t0 := Elkies28.K28Z039.datum633.translatedRoot
  t1 := Elkies28.K28Z039.datum634.translatedRoot
  t2 := Elkies28.K28Z039.datum635.translatedRoot
  exponent := Elkies28.K28Z039.datum633.exponent
  root0 := Elkies28.K28Z039.datum633.root
  root1 := Elkies28.K28Z039.datum634.root
  root2 := Elkies28.K28Z039.datum635.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148186)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87050, by decide⟩ ⟨87051, by decide⟩ ⟨87052, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148186) = [(87050, 2), (87051, 2), (87052, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum633 ∈ Elkies28.K28C435.rawData := by simp [Elkies28.K28C435.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum634 ∈ Elkies28.K28C435.rawData := by simp [Elkies28.K28C435.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum635 ∈ Elkies28.K28C435.rawData := by simp [Elkies28.K28C435.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum633 (mem435 Elkies28.K28Z039.datum633 hm0) ⟨87050, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum634 (mem435 Elkies28.K28Z039.datum634 hm1) ⟨87051, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum635 (mem435 Elkies28.K28Z039.datum635 hm2) ⟨87052, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148186

namespace Row148187
local instance : Fact (Nat.Prime 1119397) := ⟨Elkies28.K28Z039.datum642.prime⟩
noncomputable def split : SplitData 1119397 where
  t0 := Elkies28.K28Z039.datum642.translatedRoot
  t1 := Elkies28.K28Z039.datum643.translatedRoot
  t2 := Elkies28.K28Z039.datum644.translatedRoot
  exponent := Elkies28.K28Z039.datum642.exponent
  root0 := Elkies28.K28Z039.datum642.root
  root1 := Elkies28.K28Z039.datum643.root
  root2 := Elkies28.K28Z039.datum644.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148187)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87059, by decide⟩ ⟨87060, by decide⟩ ⟨87061, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148187) = [(87059, 2), (87060, 2), (87061, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum642 ∈ Elkies28.K28C435.rawData := by simp [Elkies28.K28C435.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum643 ∈ Elkies28.K28C435.rawData := by simp [Elkies28.K28C435.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum644 ∈ Elkies28.K28C435.rawData := by simp [Elkies28.K28C435.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum642 (mem435 Elkies28.K28Z039.datum642 hm0) ⟨87059, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum643 (mem435 Elkies28.K28Z039.datum643 hm1) ⟨87060, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum644 (mem435 Elkies28.K28Z039.datum644 hm2) ⟨87061, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148187

namespace Row148188
local instance : Fact (Nat.Prime 1119449) := ⟨Elkies28.K28Z039.datum646.prime⟩
noncomputable def split : SplitData 1119449 where
  t0 := Elkies28.K28Z039.datum646.translatedRoot
  t1 := Elkies28.K28Z039.datum647.translatedRoot
  t2 := Elkies28.K28Z039.datum648.translatedRoot
  exponent := Elkies28.K28Z039.datum646.exponent
  root0 := Elkies28.K28Z039.datum646.root
  root1 := Elkies28.K28Z039.datum647.root
  root2 := Elkies28.K28Z039.datum648.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148188)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87063, by decide⟩ ⟨87064, by decide⟩ ⟨87065, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148188) = [(87063, 2), (87064, 2), (87065, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum646 ∈ Elkies28.K28C435.rawData := by simp [Elkies28.K28C435.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum647 ∈ Elkies28.K28C435.rawData := by simp [Elkies28.K28C435.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum648 ∈ Elkies28.K28C435.rawData := by simp [Elkies28.K28C435.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum646 (mem435 Elkies28.K28Z039.datum646 hm0) ⟨87063, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum647 (mem435 Elkies28.K28Z039.datum647 hm1) ⟨87064, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum648 (mem435 Elkies28.K28Z039.datum648 hm2) ⟨87065, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148188

namespace Row148189
local instance : Fact (Nat.Prime 1119557) := ⟨Elkies28.K28Z039.datum650.prime⟩
noncomputable def split : SplitData 1119557 where
  t0 := Elkies28.K28Z039.datum650.translatedRoot
  t1 := Elkies28.K28Z039.datum651.translatedRoot
  t2 := Elkies28.K28Z039.datum652.translatedRoot
  exponent := Elkies28.K28Z039.datum650.exponent
  root0 := Elkies28.K28Z039.datum650.root
  root1 := Elkies28.K28Z039.datum651.root
  root2 := Elkies28.K28Z039.datum652.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148189)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87067, by decide⟩ ⟨87068, by decide⟩ ⟨87069, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148189) = [(87067, 2), (87068, 2), (87069, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum650 ∈ Elkies28.K28C435.rawData := by simp [Elkies28.K28C435.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum651 ∈ Elkies28.K28C435.rawData := by simp [Elkies28.K28C435.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum652 ∈ Elkies28.K28C435.rawData := by simp [Elkies28.K28C435.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum650 (mem435 Elkies28.K28Z039.datum650 hm0) ⟨87067, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum651 (mem435 Elkies28.K28Z039.datum651 hm1) ⟨87068, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum652 (mem435 Elkies28.K28Z039.datum652 hm2) ⟨87069, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148189

namespace Row148190
local instance : Fact (Nat.Prime 1119793) := ⟨Elkies28.K28Z039.datum663.prime⟩
noncomputable def split : SplitData 1119793 where
  t0 := Elkies28.K28Z039.datum663.translatedRoot
  t1 := Elkies28.K28Z039.datum664.translatedRoot
  t2 := Elkies28.K28Z039.datum665.translatedRoot
  exponent := Elkies28.K28Z039.datum663.exponent
  root0 := Elkies28.K28Z039.datum663.root
  root1 := Elkies28.K28Z039.datum664.root
  root2 := Elkies28.K28Z039.datum665.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148190)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87080, by decide⟩ ⟨87081, by decide⟩ ⟨87082, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148190) = [(87080, 2), (87081, 2), (87082, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum663 ∈ Elkies28.K28C435.rawData := by simp [Elkies28.K28C435.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum664 ∈ Elkies28.K28C435.rawData := by simp [Elkies28.K28C435.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum665 ∈ Elkies28.K28C435.rawData := by simp [Elkies28.K28C435.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum663 (mem435 Elkies28.K28Z039.datum663 hm0) ⟨87080, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum664 (mem435 Elkies28.K28Z039.datum664 hm1) ⟨87081, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum665 (mem435 Elkies28.K28Z039.datum665 hm2) ⟨87082, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148190

namespace Row148191
local instance : Fact (Nat.Prime 1119913) := ⟨Elkies28.K28Z039.datum673.prime⟩
noncomputable def split : SplitData 1119913 where
  t0 := Elkies28.K28Z039.datum673.translatedRoot
  t1 := Elkies28.K28Z039.datum674.translatedRoot
  t2 := Elkies28.K28Z039.datum675.translatedRoot
  exponent := Elkies28.K28Z039.datum673.exponent
  root0 := Elkies28.K28Z039.datum673.root
  root1 := Elkies28.K28Z039.datum674.root
  root2 := Elkies28.K28Z039.datum675.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148191)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87090, by decide⟩ ⟨87091, by decide⟩ ⟨87092, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148191) = [(87090, 2), (87091, 2), (87092, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum673 ∈ Elkies28.K28C435.rawData := by simp [Elkies28.K28C435.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum674 ∈ Elkies28.K28C435.rawData := by simp [Elkies28.K28C435.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum675 ∈ Elkies28.K28C435.rawData := by simp [Elkies28.K28C435.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum673 (mem435 Elkies28.K28Z039.datum673 hm0) ⟨87090, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum674 (mem435 Elkies28.K28Z039.datum674 hm1) ⟨87091, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum675 (mem435 Elkies28.K28Z039.datum675 hm2) ⟨87092, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148191

namespace Row148192
local instance : Fact (Nat.Prime 1120313) := ⟨Elkies28.K28Z039.datum692.prime⟩
noncomputable def split : SplitData 1120313 where
  t0 := Elkies28.K28Z039.datum692.translatedRoot
  t1 := Elkies28.K28Z039.datum693.translatedRoot
  t2 := Elkies28.K28Z039.datum694.translatedRoot
  exponent := Elkies28.K28Z039.datum692.exponent
  root0 := Elkies28.K28Z039.datum692.root
  root1 := Elkies28.K28Z039.datum693.root
  root2 := Elkies28.K28Z039.datum694.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148192)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87109, by decide⟩ ⟨87110, by decide⟩ ⟨87111, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148192) = [(87109, 2), (87110, 2), (87111, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum692 ∈ Elkies28.K28C435.rawData := by simp [Elkies28.K28C435.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum693 ∈ Elkies28.K28C435.rawData := by simp [Elkies28.K28C435.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum694 ∈ Elkies28.K28C435.rawData := by simp [Elkies28.K28C435.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum692 (mem435 Elkies28.K28Z039.datum692 hm0) ⟨87109, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum693 (mem435 Elkies28.K28Z039.datum693 hm1) ⟨87110, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum694 (mem435 Elkies28.K28Z039.datum694 hm2) ⟨87111, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148192

namespace Row148193
local instance : Fact (Nat.Prime 1120319) := ⟨Elkies28.K28Z039.datum695.prime⟩
noncomputable def split : SplitData 1120319 where
  t0 := Elkies28.K28Z039.datum695.translatedRoot
  t1 := Elkies28.K28Z039.datum696.translatedRoot
  t2 := Elkies28.K28Z039.datum697.translatedRoot
  exponent := Elkies28.K28Z039.datum695.exponent
  root0 := Elkies28.K28Z039.datum695.root
  root1 := Elkies28.K28Z039.datum696.root
  root2 := Elkies28.K28Z039.datum697.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148193)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87112, by decide⟩ ⟨87113, by decide⟩ ⟨87114, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148193) = [(87112, 2), (87113, 2), (87114, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum695 ∈ Elkies28.K28C435.rawData := by simp [Elkies28.K28C435.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum696 ∈ Elkies28.K28C435.rawData := by simp [Elkies28.K28C435.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum697 ∈ Elkies28.K28C435.rawData := by simp [Elkies28.K28C435.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum695 (mem435 Elkies28.K28Z039.datum695 hm0) ⟨87112, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum696 (mem435 Elkies28.K28Z039.datum696 hm1) ⟨87113, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum697 (mem435 Elkies28.K28Z039.datum697 hm2) ⟨87114, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148193

namespace Row148194
local instance : Fact (Nat.Prime 1120501) := ⟨Elkies28.K28Z039.datum707.prime⟩
noncomputable def split : SplitData 1120501 where
  t0 := Elkies28.K28Z039.datum707.translatedRoot
  t1 := Elkies28.K28Z039.datum708.translatedRoot
  t2 := Elkies28.K28Z039.datum709.translatedRoot
  exponent := Elkies28.K28Z039.datum707.exponent
  root0 := Elkies28.K28Z039.datum707.root
  root1 := Elkies28.K28Z039.datum708.root
  root2 := Elkies28.K28Z039.datum709.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148194)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87124, by decide⟩ ⟨87125, by decide⟩ ⟨87126, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148194) = [(87124, 2), (87125, 2), (87126, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum707 ∈ Elkies28.K28C435.rawData := by simp [Elkies28.K28C435.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum708 ∈ Elkies28.K28C435.rawData := by simp [Elkies28.K28C435.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum709 ∈ Elkies28.K28C435.rawData := by simp [Elkies28.K28C435.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum707 (mem435 Elkies28.K28Z039.datum707 hm0) ⟨87124, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum708 (mem435 Elkies28.K28Z039.datum708 hm1) ⟨87125, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum709 (mem435 Elkies28.K28Z039.datum709 hm2) ⟨87126, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148194

namespace Row148195
local instance : Fact (Nat.Prime 1120507) := ⟨Elkies28.K28Z039.datum710.prime⟩
noncomputable def split : SplitData 1120507 where
  t0 := Elkies28.K28Z039.datum710.translatedRoot
  t1 := Elkies28.K28Z039.datum711.translatedRoot
  t2 := Elkies28.K28Z039.datum712.translatedRoot
  exponent := Elkies28.K28Z039.datum710.exponent
  root0 := Elkies28.K28Z039.datum710.root
  root1 := Elkies28.K28Z039.datum711.root
  root2 := Elkies28.K28Z039.datum712.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148195)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87127, by decide⟩ ⟨87128, by decide⟩ ⟨87129, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148195) = [(87127, 2), (87128, 2), (87129, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum710 ∈ Elkies28.K28C435.rawData := by simp [Elkies28.K28C435.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum711 ∈ Elkies28.K28C435.rawData := by simp [Elkies28.K28C435.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum712 ∈ Elkies28.K28C435.rawData := by simp [Elkies28.K28C435.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum710 (mem435 Elkies28.K28Z039.datum710 hm0) ⟨87127, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum711 (mem435 Elkies28.K28Z039.datum711 hm1) ⟨87128, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum712 (mem435 Elkies28.K28Z039.datum712 hm2) ⟨87129, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148195

namespace Row148196
local instance : Fact (Nat.Prime 1120633) := ⟨Elkies28.K28Z039.datum722.prime⟩
noncomputable def split : SplitData 1120633 where
  t0 := Elkies28.K28Z039.datum722.translatedRoot
  t1 := Elkies28.K28Z039.datum723.translatedRoot
  t2 := Elkies28.K28Z039.datum724.translatedRoot
  exponent := Elkies28.K28Z039.datum722.exponent
  root0 := Elkies28.K28Z039.datum722.root
  root1 := Elkies28.K28Z039.datum723.root
  root2 := Elkies28.K28Z039.datum724.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148196)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87139, by decide⟩ ⟨87140, by decide⟩ ⟨87141, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148196) = [(87139, 2), (87140, 2), (87141, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum722 ∈ Elkies28.K28C435.rawData := by simp [Elkies28.K28C435.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum723 ∈ Elkies28.K28C435.rawData := by simp [Elkies28.K28C435.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum724 ∈ Elkies28.K28C435.rawData := by simp [Elkies28.K28C435.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum722 (mem435 Elkies28.K28Z039.datum722 hm0) ⟨87139, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum723 (mem435 Elkies28.K28Z039.datum723 hm1) ⟨87140, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum724 (mem435 Elkies28.K28Z039.datum724 hm2) ⟨87141, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148196

namespace Row148197
local instance : Fact (Nat.Prime 1120771) := ⟨Elkies28.K28Z039.datum734.prime⟩
noncomputable def split : SplitData 1120771 where
  t0 := Elkies28.K28Z039.datum734.translatedRoot
  t1 := Elkies28.K28Z039.datum735.translatedRoot
  t2 := Elkies28.K28Z039.datum736.translatedRoot
  exponent := Elkies28.K28Z039.datum734.exponent
  root0 := Elkies28.K28Z039.datum734.root
  root1 := Elkies28.K28Z039.datum735.root
  root2 := Elkies28.K28Z039.datum736.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148197)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87151, by decide⟩ ⟨87152, by decide⟩ ⟨87153, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148197) = [(87151, 2), (87152, 2), (87153, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum734 ∈ Elkies28.K28C435.rawData := by simp [Elkies28.K28C435.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum735 ∈ Elkies28.K28C435.rawData := by simp [Elkies28.K28C435.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum736 ∈ Elkies28.K28C435.rawData := by simp [Elkies28.K28C435.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum734 (mem435 Elkies28.K28Z039.datum734 hm0) ⟨87151, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum735 (mem435 Elkies28.K28Z039.datum735 hm1) ⟨87152, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum736 (mem435 Elkies28.K28Z039.datum736 hm2) ⟨87153, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148197

namespace Row148198
local instance : Fact (Nat.Prime 1120957) := ⟨Elkies28.K28Z039.datum747.prime⟩
noncomputable def split : SplitData 1120957 where
  t0 := Elkies28.K28Z039.datum747.translatedRoot
  t1 := Elkies28.K28Z039.datum748.translatedRoot
  t2 := Elkies28.K28Z039.datum749.translatedRoot
  exponent := Elkies28.K28Z039.datum747.exponent
  root0 := Elkies28.K28Z039.datum747.root
  root1 := Elkies28.K28Z039.datum748.root
  root2 := Elkies28.K28Z039.datum749.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148198)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87164, by decide⟩ ⟨87165, by decide⟩ ⟨87166, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148198) = [(87164, 2), (87165, 2), (87166, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum747 ∈ Elkies28.K28C435.rawData := by simp [Elkies28.K28C435.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum748 ∈ Elkies28.K28C435.rawData := by simp [Elkies28.K28C435.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum749 ∈ Elkies28.K28C435.rawData := by simp [Elkies28.K28C435.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum747 (mem435 Elkies28.K28Z039.datum747 hm0) ⟨87164, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum748 (mem435 Elkies28.K28Z039.datum748 hm1) ⟨87165, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum749 (mem435 Elkies28.K28Z039.datum749 hm2) ⟨87166, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148198

namespace Row148199
local instance : Fact (Nat.Prime 1120969) := ⟨Elkies28.K28Z039.datum750.prime⟩
noncomputable def split : SplitData 1120969 where
  t0 := Elkies28.K28Z039.datum750.translatedRoot
  t1 := Elkies28.K28Z039.datum751.translatedRoot
  t2 := Elkies28.K28Z039.datum752.translatedRoot
  exponent := Elkies28.K28Z039.datum750.exponent
  root0 := Elkies28.K28Z039.datum750.root
  root1 := Elkies28.K28Z039.datum751.root
  root2 := Elkies28.K28Z039.datum752.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148199)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87167, by decide⟩ ⟨87168, by decide⟩ ⟨87169, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148199) = [(87167, 2), (87168, 2), (87169, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum750 ∈ Elkies28.K28C435.rawData := by simp [Elkies28.K28C435.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum751 ∈ Elkies28.K28C435.rawData := by simp [Elkies28.K28C435.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum752 ∈ Elkies28.K28C435.rawData := by simp [Elkies28.K28C435.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum750 (mem435 Elkies28.K28Z039.datum750 hm0) ⟨87167, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum751 (mem435 Elkies28.K28Z039.datum751 hm1) ⟨87168, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum752 (mem435 Elkies28.K28Z039.datum752 hm2) ⟨87169, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148199

namespace Row148200
local instance : Fact (Nat.Prime 1120993) := ⟨Elkies28.K28Z039.datum753.prime⟩
noncomputable def split : SplitData 1120993 where
  t0 := Elkies28.K28Z039.datum753.translatedRoot
  t1 := Elkies28.K28Z039.datum754.translatedRoot
  t2 := Elkies28.K28Z039.datum755.translatedRoot
  exponent := Elkies28.K28Z039.datum753.exponent
  root0 := Elkies28.K28Z039.datum753.root
  root1 := Elkies28.K28Z039.datum754.root
  root2 := Elkies28.K28Z039.datum755.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148200)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87170, by decide⟩ ⟨87171, by decide⟩ ⟨87172, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148200) = [(87170, 2), (87171, 2), (87172, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum753 ∈ Elkies28.K28C435.rawData := by simp [Elkies28.K28C435.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum754 ∈ Elkies28.K28C435.rawData := by simp [Elkies28.K28C435.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum755 ∈ Elkies28.K28C435.rawData := by simp [Elkies28.K28C435.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum753 (mem435 Elkies28.K28Z039.datum753 hm0) ⟨87170, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum754 (mem435 Elkies28.K28Z039.datum754 hm1) ⟨87171, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum755 (mem435 Elkies28.K28Z039.datum755 hm2) ⟨87172, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148200

namespace Row148201
local instance : Fact (Nat.Prime 1121033) := ⟨Elkies28.K28Z039.datum757.prime⟩
noncomputable def split : SplitData 1121033 where
  t0 := Elkies28.K28Z039.datum757.translatedRoot
  t1 := Elkies28.K28Z039.datum758.translatedRoot
  t2 := Elkies28.K28Z039.datum759.translatedRoot
  exponent := Elkies28.K28Z039.datum757.exponent
  root0 := Elkies28.K28Z039.datum757.root
  root1 := Elkies28.K28Z039.datum758.root
  root2 := Elkies28.K28Z039.datum759.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148201)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87174, by decide⟩ ⟨87175, by decide⟩ ⟨87176, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148201) = [(87174, 2), (87175, 2), (87176, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum757 ∈ Elkies28.K28C435.rawData := by simp [Elkies28.K28C435.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum758 ∈ Elkies28.K28C435.rawData := by simp [Elkies28.K28C435.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum759 ∈ Elkies28.K28C435.rawData := by simp [Elkies28.K28C435.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum757 (mem435 Elkies28.K28Z039.datum757 hm0) ⟨87174, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum758 (mem435 Elkies28.K28Z039.datum758 hm1) ⟨87175, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum759 (mem435 Elkies28.K28Z039.datum759 hm2) ⟨87176, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148201

namespace Row148202
local instance : Fact (Nat.Prime 1121191) := ⟨Elkies28.K28Z039.datum766.prime⟩
noncomputable def split : SplitData 1121191 where
  t0 := Elkies28.K28Z039.datum766.translatedRoot
  t1 := Elkies28.K28Z039.datum767.translatedRoot
  t2 := Elkies28.K28Z039.datum768.translatedRoot
  exponent := Elkies28.K28Z039.datum766.exponent
  root0 := Elkies28.K28Z039.datum766.root
  root1 := Elkies28.K28Z039.datum767.root
  root2 := Elkies28.K28Z039.datum768.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148202)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87183, by decide⟩ ⟨87184, by decide⟩ ⟨87185, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148202) = [(87183, 2), (87184, 2), (87185, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum766 ∈ Elkies28.K28C435.rawData := by simp [Elkies28.K28C435.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum767 ∈ Elkies28.K28C435.rawData := by simp [Elkies28.K28C435.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum768 ∈ Elkies28.K28C435.rawData := by simp [Elkies28.K28C435.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum766 (mem435 Elkies28.K28Z039.datum766 hm0) ⟨87183, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum767 (mem435 Elkies28.K28Z039.datum767 hm1) ⟨87184, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum768 (mem435 Elkies28.K28Z039.datum768 hm2) ⟨87185, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148202

namespace Row148203
local instance : Fact (Nat.Prime 1121257) := ⟨Elkies28.K28Z039.datum770.prime⟩
noncomputable def split : SplitData 1121257 where
  t0 := Elkies28.K28Z039.datum770.translatedRoot
  t1 := Elkies28.K28Z039.datum771.translatedRoot
  t2 := Elkies28.K28Z039.datum772.translatedRoot
  exponent := Elkies28.K28Z039.datum770.exponent
  root0 := Elkies28.K28Z039.datum770.root
  root1 := Elkies28.K28Z039.datum771.root
  root2 := Elkies28.K28Z039.datum772.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148203)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87187, by decide⟩ ⟨87188, by decide⟩ ⟨87189, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148203) = [(87187, 2), (87188, 2), (87189, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum770 ∈ Elkies28.K28C435.rawData := by simp [Elkies28.K28C435.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum771 ∈ Elkies28.K28C435.rawData := by simp [Elkies28.K28C435.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum772 ∈ Elkies28.K28C435.rawData := by simp [Elkies28.K28C435.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum770 (mem435 Elkies28.K28Z039.datum770 hm0) ⟨87187, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum771 (mem435 Elkies28.K28Z039.datum771 hm1) ⟨87188, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum772 (mem435 Elkies28.K28Z039.datum772 hm2) ⟨87189, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148203

namespace Row148204
local instance : Fact (Nat.Prime 1121423) := ⟨Elkies28.K28Z039.datum780.prime⟩
noncomputable def split : SplitData 1121423 where
  t0 := Elkies28.K28Z039.datum780.translatedRoot
  t1 := Elkies28.K28Z039.datum781.translatedRoot
  t2 := Elkies28.K28Z039.datum782.translatedRoot
  exponent := Elkies28.K28Z039.datum780.exponent
  root0 := Elkies28.K28Z039.datum780.root
  root1 := Elkies28.K28Z039.datum781.root
  root2 := Elkies28.K28Z039.datum782.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148204)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87197, by decide⟩ ⟨87198, by decide⟩ ⟨87199, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148204) = [(87197, 2), (87198, 2), (87199, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum780 ∈ Elkies28.K28C435.rawData := by simp [Elkies28.K28C435.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum781 ∈ Elkies28.K28C435.rawData := by simp [Elkies28.K28C435.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum782 ∈ Elkies28.K28C435.rawData := by simp [Elkies28.K28C435.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum780 (mem435 Elkies28.K28Z039.datum780 hm0) ⟨87197, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum781 (mem435 Elkies28.K28Z039.datum781 hm1) ⟨87198, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum782 (mem435 Elkies28.K28Z039.datum782 hm2) ⟨87199, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148204

namespace Row148205
local instance : Fact (Nat.Prime 1121689) := ⟨Elkies28.K28Z039.datum793.prime⟩
noncomputable def split : SplitData 1121689 where
  t0 := Elkies28.K28Z039.datum793.translatedRoot
  t1 := Elkies28.K28Z039.datum794.translatedRoot
  t2 := Elkies28.K28Z039.datum795.translatedRoot
  exponent := Elkies28.K28Z039.datum793.exponent
  root0 := Elkies28.K28Z039.datum793.root
  root1 := Elkies28.K28Z039.datum794.root
  root2 := Elkies28.K28Z039.datum795.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148205)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87210, by decide⟩ ⟨87211, by decide⟩ ⟨87212, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148205) = [(87210, 2), (87211, 2), (87212, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum793 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum794 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum795 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum793 (mem436 Elkies28.K28Z039.datum793 hm0) ⟨87210, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum794 (mem436 Elkies28.K28Z039.datum794 hm1) ⟨87211, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum795 (mem436 Elkies28.K28Z039.datum795 hm2) ⟨87212, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148205

namespace Row148206
local instance : Fact (Nat.Prime 1121693) := ⟨Elkies28.K28Z039.datum796.prime⟩
noncomputable def split : SplitData 1121693 where
  t0 := Elkies28.K28Z039.datum796.translatedRoot
  t1 := Elkies28.K28Z039.datum797.translatedRoot
  t2 := Elkies28.K28Z039.datum798.translatedRoot
  exponent := Elkies28.K28Z039.datum796.exponent
  root0 := Elkies28.K28Z039.datum796.root
  root1 := Elkies28.K28Z039.datum797.root
  root2 := Elkies28.K28Z039.datum798.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148206)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87213, by decide⟩ ⟨87214, by decide⟩ ⟨87215, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148206) = [(87213, 2), (87214, 2), (87215, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum796 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum797 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum798 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum796 (mem436 Elkies28.K28Z039.datum796 hm0) ⟨87213, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum797 (mem436 Elkies28.K28Z039.datum797 hm1) ⟨87214, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum798 (mem436 Elkies28.K28Z039.datum798 hm2) ⟨87215, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148206

namespace Row148207
local instance : Fact (Nat.Prime 1121867) := ⟨Elkies28.K28Z039.datum803.prime⟩
noncomputable def split : SplitData 1121867 where
  t0 := Elkies28.K28Z039.datum803.translatedRoot
  t1 := Elkies28.K28Z039.datum804.translatedRoot
  t2 := Elkies28.K28Z039.datum805.translatedRoot
  exponent := Elkies28.K28Z039.datum803.exponent
  root0 := Elkies28.K28Z039.datum803.root
  root1 := Elkies28.K28Z039.datum804.root
  root2 := Elkies28.K28Z039.datum805.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148207)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87220, by decide⟩ ⟨87221, by decide⟩ ⟨87222, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148207) = [(87220, 2), (87221, 2), (87222, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum803 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum804 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum805 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum803 (mem436 Elkies28.K28Z039.datum803 hm0) ⟨87220, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum804 (mem436 Elkies28.K28Z039.datum804 hm1) ⟨87221, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum805 (mem436 Elkies28.K28Z039.datum805 hm2) ⟨87222, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148207

namespace Row148208
local instance : Fact (Nat.Prime 1122029) := ⟨Elkies28.K28Z039.datum808.prime⟩
noncomputable def split : SplitData 1122029 where
  t0 := Elkies28.K28Z039.datum808.translatedRoot
  t1 := Elkies28.K28Z039.datum809.translatedRoot
  t2 := Elkies28.K28Z039.datum810.translatedRoot
  exponent := Elkies28.K28Z039.datum808.exponent
  root0 := Elkies28.K28Z039.datum808.root
  root1 := Elkies28.K28Z039.datum809.root
  root2 := Elkies28.K28Z039.datum810.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148208)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87225, by decide⟩ ⟨87226, by decide⟩ ⟨87227, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148208) = [(87225, 2), (87226, 2), (87227, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum808 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum809 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum810 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum808 (mem436 Elkies28.K28Z039.datum808 hm0) ⟨87225, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum809 (mem436 Elkies28.K28Z039.datum809 hm1) ⟨87226, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum810 (mem436 Elkies28.K28Z039.datum810 hm2) ⟨87227, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148208

namespace Row148209
local instance : Fact (Nat.Prime 1122071) := ⟨Elkies28.K28Z039.datum812.prime⟩
noncomputable def split : SplitData 1122071 where
  t0 := Elkies28.K28Z039.datum812.translatedRoot
  t1 := Elkies28.K28Z039.datum813.translatedRoot
  t2 := Elkies28.K28Z039.datum814.translatedRoot
  exponent := Elkies28.K28Z039.datum812.exponent
  root0 := Elkies28.K28Z039.datum812.root
  root1 := Elkies28.K28Z039.datum813.root
  root2 := Elkies28.K28Z039.datum814.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148209)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87229, by decide⟩ ⟨87230, by decide⟩ ⟨87231, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148209) = [(87229, 2), (87230, 2), (87231, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum812 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum813 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum814 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum812 (mem436 Elkies28.K28Z039.datum812 hm0) ⟨87229, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum813 (mem436 Elkies28.K28Z039.datum813 hm1) ⟨87230, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum814 (mem436 Elkies28.K28Z039.datum814 hm2) ⟨87231, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148209

namespace Row148210
local instance : Fact (Nat.Prime 1122263) := ⟨Elkies28.K28Z039.datum822.prime⟩
noncomputable def split : SplitData 1122263 where
  t0 := Elkies28.K28Z039.datum822.translatedRoot
  t1 := Elkies28.K28Z039.datum823.translatedRoot
  t2 := Elkies28.K28Z039.datum824.translatedRoot
  exponent := Elkies28.K28Z039.datum822.exponent
  root0 := Elkies28.K28Z039.datum822.root
  root1 := Elkies28.K28Z039.datum823.root
  root2 := Elkies28.K28Z039.datum824.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148210)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87239, by decide⟩ ⟨87240, by decide⟩ ⟨87241, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148210) = [(87239, 2), (87240, 2), (87241, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum822 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum823 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum824 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum822 (mem436 Elkies28.K28Z039.datum822 hm0) ⟨87239, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum823 (mem436 Elkies28.K28Z039.datum823 hm1) ⟨87240, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum824 (mem436 Elkies28.K28Z039.datum824 hm2) ⟨87241, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148210

namespace Row148211
local instance : Fact (Nat.Prime 1122389) := ⟨Elkies28.K28Z039.datum830.prime⟩
noncomputable def split : SplitData 1122389 where
  t0 := Elkies28.K28Z039.datum830.translatedRoot
  t1 := Elkies28.K28Z039.datum831.translatedRoot
  t2 := Elkies28.K28Z039.datum832.translatedRoot
  exponent := Elkies28.K28Z039.datum830.exponent
  root0 := Elkies28.K28Z039.datum830.root
  root1 := Elkies28.K28Z039.datum831.root
  root2 := Elkies28.K28Z039.datum832.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148211)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87247, by decide⟩ ⟨87248, by decide⟩ ⟨87249, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148211) = [(87247, 2), (87248, 2), (87249, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum830 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum831 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum832 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum830 (mem436 Elkies28.K28Z039.datum830 hm0) ⟨87247, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum831 (mem436 Elkies28.K28Z039.datum831 hm1) ⟨87248, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum832 (mem436 Elkies28.K28Z039.datum832 hm2) ⟨87249, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148211

namespace Row148212
local instance : Fact (Nat.Prime 1122419) := ⟨Elkies28.K28Z039.datum833.prime⟩
noncomputable def split : SplitData 1122419 where
  t0 := Elkies28.K28Z039.datum833.translatedRoot
  t1 := Elkies28.K28Z039.datum834.translatedRoot
  t2 := Elkies28.K28Z039.datum835.translatedRoot
  exponent := Elkies28.K28Z039.datum833.exponent
  root0 := Elkies28.K28Z039.datum833.root
  root1 := Elkies28.K28Z039.datum834.root
  root2 := Elkies28.K28Z039.datum835.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148212)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87250, by decide⟩ ⟨87251, by decide⟩ ⟨87252, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148212) = [(87250, 2), (87251, 2), (87252, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum833 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum834 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum835 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum833 (mem436 Elkies28.K28Z039.datum833 hm0) ⟨87250, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum834 (mem436 Elkies28.K28Z039.datum834 hm1) ⟨87251, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum835 (mem436 Elkies28.K28Z039.datum835 hm2) ⟨87252, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148212

namespace Row148213
local instance : Fact (Nat.Prime 1122437) := ⟨Elkies28.K28Z039.datum838.prime⟩
noncomputable def split : SplitData 1122437 where
  t0 := Elkies28.K28Z039.datum838.translatedRoot
  t1 := Elkies28.K28Z039.datum839.translatedRoot
  t2 := Elkies28.K28Z039.datum840.translatedRoot
  exponent := Elkies28.K28Z039.datum838.exponent
  root0 := Elkies28.K28Z039.datum838.root
  root1 := Elkies28.K28Z039.datum839.root
  root2 := Elkies28.K28Z039.datum840.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148213)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87255, by decide⟩ ⟨87256, by decide⟩ ⟨87257, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148213) = [(87255, 2), (87256, 2), (87257, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum838 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum839 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum840 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum838 (mem436 Elkies28.K28Z039.datum838 hm0) ⟨87255, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum839 (mem436 Elkies28.K28Z039.datum839 hm1) ⟨87256, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum840 (mem436 Elkies28.K28Z039.datum840 hm2) ⟨87257, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148213

namespace Row148214
local instance : Fact (Nat.Prime 1122481) := ⟨Elkies28.K28Z039.datum842.prime⟩
noncomputable def split : SplitData 1122481 where
  t0 := Elkies28.K28Z039.datum842.translatedRoot
  t1 := Elkies28.K28Z039.datum843.translatedRoot
  t2 := Elkies28.K28Z039.datum844.translatedRoot
  exponent := Elkies28.K28Z039.datum842.exponent
  root0 := Elkies28.K28Z039.datum842.root
  root1 := Elkies28.K28Z039.datum843.root
  root2 := Elkies28.K28Z039.datum844.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148214)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87259, by decide⟩ ⟨87260, by decide⟩ ⟨87261, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148214) = [(87259, 2), (87260, 2), (87261, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum842 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum843 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum844 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum842 (mem436 Elkies28.K28Z039.datum842 hm0) ⟨87259, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum843 (mem436 Elkies28.K28Z039.datum843 hm1) ⟨87260, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum844 (mem436 Elkies28.K28Z039.datum844 hm2) ⟨87261, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148214

namespace Row148215
local instance : Fact (Nat.Prime 1122529) := ⟨Elkies28.K28Z039.datum846.prime⟩
noncomputable def split : SplitData 1122529 where
  t0 := Elkies28.K28Z039.datum846.translatedRoot
  t1 := Elkies28.K28Z039.datum847.translatedRoot
  t2 := Elkies28.K28Z039.datum848.translatedRoot
  exponent := Elkies28.K28Z039.datum846.exponent
  root0 := Elkies28.K28Z039.datum846.root
  root1 := Elkies28.K28Z039.datum847.root
  root2 := Elkies28.K28Z039.datum848.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148215)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87263, by decide⟩ ⟨87264, by decide⟩ ⟨87265, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148215) = [(87263, 2), (87264, 2), (87265, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum846 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum847 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum848 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum846 (mem436 Elkies28.K28Z039.datum846 hm0) ⟨87263, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum847 (mem436 Elkies28.K28Z039.datum847 hm1) ⟨87264, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum848 (mem436 Elkies28.K28Z039.datum848 hm2) ⟨87265, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148215

namespace Row148216
local instance : Fact (Nat.Prime 1122533) := ⟨Elkies28.K28Z039.datum849.prime⟩
noncomputable def split : SplitData 1122533 where
  t0 := Elkies28.K28Z039.datum849.translatedRoot
  t1 := Elkies28.K28Z039.datum850.translatedRoot
  t2 := Elkies28.K28Z039.datum851.translatedRoot
  exponent := Elkies28.K28Z039.datum849.exponent
  root0 := Elkies28.K28Z039.datum849.root
  root1 := Elkies28.K28Z039.datum850.root
  root2 := Elkies28.K28Z039.datum851.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148216)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87266, by decide⟩ ⟨87267, by decide⟩ ⟨87268, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148216) = [(87266, 2), (87267, 2), (87268, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum849 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum850 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum851 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum849 (mem436 Elkies28.K28Z039.datum849 hm0) ⟨87266, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum850 (mem436 Elkies28.K28Z039.datum850 hm1) ⟨87267, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum851 (mem436 Elkies28.K28Z039.datum851 hm2) ⟨87268, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148216

namespace Row148217
local instance : Fact (Nat.Prime 1122647) := ⟨Elkies28.K28Z039.datum857.prime⟩
noncomputable def split : SplitData 1122647 where
  t0 := Elkies28.K28Z039.datum857.translatedRoot
  t1 := Elkies28.K28Z039.datum858.translatedRoot
  t2 := Elkies28.K28Z039.datum859.translatedRoot
  exponent := Elkies28.K28Z039.datum857.exponent
  root0 := Elkies28.K28Z039.datum857.root
  root1 := Elkies28.K28Z039.datum858.root
  root2 := Elkies28.K28Z039.datum859.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148217)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87274, by decide⟩ ⟨87275, by decide⟩ ⟨87276, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148217) = [(87274, 2), (87275, 2), (87276, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum857 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum858 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum859 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum857 (mem436 Elkies28.K28Z039.datum857 hm0) ⟨87274, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum858 (mem436 Elkies28.K28Z039.datum858 hm1) ⟨87275, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum859 (mem436 Elkies28.K28Z039.datum859 hm2) ⟨87276, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148217

namespace Row148218
local instance : Fact (Nat.Prime 1122721) := ⟨Elkies28.K28Z039.datum862.prime⟩
noncomputable def split : SplitData 1122721 where
  t0 := Elkies28.K28Z039.datum862.translatedRoot
  t1 := Elkies28.K28Z039.datum863.translatedRoot
  t2 := Elkies28.K28Z039.datum864.translatedRoot
  exponent := Elkies28.K28Z039.datum862.exponent
  root0 := Elkies28.K28Z039.datum862.root
  root1 := Elkies28.K28Z039.datum863.root
  root2 := Elkies28.K28Z039.datum864.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148218)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87279, by decide⟩ ⟨87280, by decide⟩ ⟨87281, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148218) = [(87279, 2), (87280, 2), (87281, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum862 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum863 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum864 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum862 (mem436 Elkies28.K28Z039.datum862 hm0) ⟨87279, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum863 (mem436 Elkies28.K28Z039.datum863 hm1) ⟨87280, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum864 (mem436 Elkies28.K28Z039.datum864 hm2) ⟨87281, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148218

namespace Row148219
local instance : Fact (Nat.Prime 1122857) := ⟨Elkies28.K28Z039.datum867.prime⟩
noncomputable def split : SplitData 1122857 where
  t0 := Elkies28.K28Z039.datum867.translatedRoot
  t1 := Elkies28.K28Z039.datum868.translatedRoot
  t2 := Elkies28.K28Z039.datum869.translatedRoot
  exponent := Elkies28.K28Z039.datum867.exponent
  root0 := Elkies28.K28Z039.datum867.root
  root1 := Elkies28.K28Z039.datum868.root
  root2 := Elkies28.K28Z039.datum869.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148219)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87284, by decide⟩ ⟨87285, by decide⟩ ⟨87286, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148219) = [(87284, 2), (87285, 2), (87286, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum867 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum868 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum869 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum867 (mem436 Elkies28.K28Z039.datum867 hm0) ⟨87284, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum868 (mem436 Elkies28.K28Z039.datum868 hm1) ⟨87285, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum869 (mem436 Elkies28.K28Z039.datum869 hm2) ⟨87286, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148219

namespace Row148220
local instance : Fact (Nat.Prime 1122941) := ⟨Elkies28.K28Z039.datum871.prime⟩
noncomputable def split : SplitData 1122941 where
  t0 := Elkies28.K28Z039.datum871.translatedRoot
  t1 := Elkies28.K28Z039.datum872.translatedRoot
  t2 := Elkies28.K28Z039.datum873.translatedRoot
  exponent := Elkies28.K28Z039.datum871.exponent
  root0 := Elkies28.K28Z039.datum871.root
  root1 := Elkies28.K28Z039.datum872.root
  root2 := Elkies28.K28Z039.datum873.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148220)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87288, by decide⟩ ⟨87289, by decide⟩ ⟨87290, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148220) = [(87288, 2), (87289, 2), (87290, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum871 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum872 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum873 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum871 (mem436 Elkies28.K28Z039.datum871 hm0) ⟨87288, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum872 (mem436 Elkies28.K28Z039.datum872 hm1) ⟨87289, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum873 (mem436 Elkies28.K28Z039.datum873 hm2) ⟨87290, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148220

namespace Row148221
local instance : Fact (Nat.Prime 1123267) := ⟨Elkies28.K28Z039.datum883.prime⟩
noncomputable def split : SplitData 1123267 where
  t0 := Elkies28.K28Z039.datum883.translatedRoot
  t1 := Elkies28.K28Z039.datum884.translatedRoot
  t2 := Elkies28.K28Z039.datum885.translatedRoot
  exponent := Elkies28.K28Z039.datum883.exponent
  root0 := Elkies28.K28Z039.datum883.root
  root1 := Elkies28.K28Z039.datum884.root
  root2 := Elkies28.K28Z039.datum885.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148221)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87300, by decide⟩ ⟨87301, by decide⟩ ⟨87302, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148221) = [(87300, 2), (87301, 2), (87302, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum883 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum884 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum885 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum883 (mem436 Elkies28.K28Z039.datum883 hm0) ⟨87300, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum884 (mem436 Elkies28.K28Z039.datum884 hm1) ⟨87301, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum885 (mem436 Elkies28.K28Z039.datum885 hm2) ⟨87302, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148221

namespace Row148222
local instance : Fact (Nat.Prime 1123319) := ⟨Elkies28.K28Z039.datum889.prime⟩
noncomputable def split : SplitData 1123319 where
  t0 := Elkies28.K28Z039.datum889.translatedRoot
  t1 := Elkies28.K28Z039.datum890.translatedRoot
  t2 := Elkies28.K28Z039.datum891.translatedRoot
  exponent := Elkies28.K28Z039.datum889.exponent
  root0 := Elkies28.K28Z039.datum889.root
  root1 := Elkies28.K28Z039.datum890.root
  root2 := Elkies28.K28Z039.datum891.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148222)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87306, by decide⟩ ⟨87307, by decide⟩ ⟨87308, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148222) = [(87306, 2), (87307, 2), (87308, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum889 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum890 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum891 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum889 (mem436 Elkies28.K28Z039.datum889 hm0) ⟨87306, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum890 (mem436 Elkies28.K28Z039.datum890 hm1) ⟨87307, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum891 (mem436 Elkies28.K28Z039.datum891 hm2) ⟨87308, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148222

namespace Row148223
local instance : Fact (Nat.Prime 1123327) := ⟨Elkies28.K28Z039.datum892.prime⟩
noncomputable def split : SplitData 1123327 where
  t0 := Elkies28.K28Z039.datum892.translatedRoot
  t1 := Elkies28.K28Z039.datum893.translatedRoot
  t2 := Elkies28.K28Z039.datum894.translatedRoot
  exponent := Elkies28.K28Z039.datum892.exponent
  root0 := Elkies28.K28Z039.datum892.root
  root1 := Elkies28.K28Z039.datum893.root
  root2 := Elkies28.K28Z039.datum894.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148223)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87309, by decide⟩ ⟨87310, by decide⟩ ⟨87311, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148223) = [(87309, 2), (87310, 2), (87311, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum892 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum893 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum894 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum892 (mem436 Elkies28.K28Z039.datum892 hm0) ⟨87309, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum893 (mem436 Elkies28.K28Z039.datum893 hm1) ⟨87310, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum894 (mem436 Elkies28.K28Z039.datum894 hm2) ⟨87311, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148223

namespace Row148224
local instance : Fact (Nat.Prime 1123403) := ⟨Elkies28.K28Z039.datum898.prime⟩
noncomputable def split : SplitData 1123403 where
  t0 := Elkies28.K28Z039.datum898.translatedRoot
  t1 := Elkies28.K28Z039.datum899.translatedRoot
  t2 := Elkies28.K28Z039.datum900.translatedRoot
  exponent := Elkies28.K28Z039.datum898.exponent
  root0 := Elkies28.K28Z039.datum898.root
  root1 := Elkies28.K28Z039.datum899.root
  root2 := Elkies28.K28Z039.datum900.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148224)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87315, by decide⟩ ⟨87316, by decide⟩ ⟨87317, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148224) = [(87315, 2), (87316, 2), (87317, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum898 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum899 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum900 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum898 (mem436 Elkies28.K28Z039.datum898 hm0) ⟨87315, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum899 (mem436 Elkies28.K28Z039.datum899 hm1) ⟨87316, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum900 (mem436 Elkies28.K28Z039.datum900 hm2) ⟨87317, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148224

namespace Row148225
local instance : Fact (Nat.Prime 1123487) := ⟨Elkies28.K28Z039.datum905.prime⟩
noncomputable def split : SplitData 1123487 where
  t0 := Elkies28.K28Z039.datum905.translatedRoot
  t1 := Elkies28.K28Z039.datum906.translatedRoot
  t2 := Elkies28.K28Z039.datum907.translatedRoot
  exponent := Elkies28.K28Z039.datum905.exponent
  root0 := Elkies28.K28Z039.datum905.root
  root1 := Elkies28.K28Z039.datum906.root
  root2 := Elkies28.K28Z039.datum907.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148225)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87322, by decide⟩ ⟨87323, by decide⟩ ⟨87324, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148225) = [(87322, 2), (87323, 2), (87324, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum905 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum906 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum907 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum905 (mem436 Elkies28.K28Z039.datum905 hm0) ⟨87322, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum906 (mem436 Elkies28.K28Z039.datum906 hm1) ⟨87323, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum907 (mem436 Elkies28.K28Z039.datum907 hm2) ⟨87324, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148225

namespace Row148226
local instance : Fact (Nat.Prime 1123567) := ⟨Elkies28.K28Z039.datum912.prime⟩
noncomputable def split : SplitData 1123567 where
  t0 := Elkies28.K28Z039.datum912.translatedRoot
  t1 := Elkies28.K28Z039.datum913.translatedRoot
  t2 := Elkies28.K28Z039.datum914.translatedRoot
  exponent := Elkies28.K28Z039.datum912.exponent
  root0 := Elkies28.K28Z039.datum912.root
  root1 := Elkies28.K28Z039.datum913.root
  root2 := Elkies28.K28Z039.datum914.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148226)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87329, by decide⟩ ⟨87330, by decide⟩ ⟨87331, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148226) = [(87329, 2), (87330, 2), (87331, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum912 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum913 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum914 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum912 (mem436 Elkies28.K28Z039.datum912 hm0) ⟨87329, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum913 (mem436 Elkies28.K28Z039.datum913 hm1) ⟨87330, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum914 (mem436 Elkies28.K28Z039.datum914 hm2) ⟨87331, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148226

namespace Row148227
local instance : Fact (Nat.Prime 1123597) := ⟨Elkies28.K28Z039.datum916.prime⟩
noncomputable def split : SplitData 1123597 where
  t0 := Elkies28.K28Z039.datum916.translatedRoot
  t1 := Elkies28.K28Z039.datum917.translatedRoot
  t2 := Elkies28.K28Z039.datum918.translatedRoot
  exponent := Elkies28.K28Z039.datum916.exponent
  root0 := Elkies28.K28Z039.datum916.root
  root1 := Elkies28.K28Z039.datum917.root
  root2 := Elkies28.K28Z039.datum918.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148227)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87333, by decide⟩ ⟨87334, by decide⟩ ⟨87335, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148227) = [(87333, 2), (87334, 2), (87335, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum916 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum917 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum918 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum916 (mem436 Elkies28.K28Z039.datum916 hm0) ⟨87333, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum917 (mem436 Elkies28.K28Z039.datum917 hm1) ⟨87334, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum918 (mem436 Elkies28.K28Z039.datum918 hm2) ⟨87335, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148227

namespace Row148228
local instance : Fact (Nat.Prime 1123651) := ⟨Elkies28.K28Z039.datum922.prime⟩
noncomputable def split : SplitData 1123651 where
  t0 := Elkies28.K28Z039.datum922.translatedRoot
  t1 := Elkies28.K28Z039.datum923.translatedRoot
  t2 := Elkies28.K28Z039.datum924.translatedRoot
  exponent := Elkies28.K28Z039.datum922.exponent
  root0 := Elkies28.K28Z039.datum922.root
  root1 := Elkies28.K28Z039.datum923.root
  root2 := Elkies28.K28Z039.datum924.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148228)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87339, by decide⟩ ⟨87340, by decide⟩ ⟨87341, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148228) = [(87339, 2), (87340, 2), (87341, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum922 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum923 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum924 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum922 (mem436 Elkies28.K28Z039.datum922 hm0) ⟨87339, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum923 (mem436 Elkies28.K28Z039.datum923 hm1) ⟨87340, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum924 (mem436 Elkies28.K28Z039.datum924 hm2) ⟨87341, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148228

namespace Row148229
local instance : Fact (Nat.Prime 1123699) := ⟨Elkies28.K28Z039.datum928.prime⟩
noncomputable def split : SplitData 1123699 where
  t0 := Elkies28.K28Z039.datum928.translatedRoot
  t1 := Elkies28.K28Z039.datum929.translatedRoot
  t2 := Elkies28.K28Z039.datum930.translatedRoot
  exponent := Elkies28.K28Z039.datum928.exponent
  root0 := Elkies28.K28Z039.datum928.root
  root1 := Elkies28.K28Z039.datum929.root
  root2 := Elkies28.K28Z039.datum930.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148229)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87345, by decide⟩ ⟨87346, by decide⟩ ⟨87347, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148229) = [(87345, 2), (87346, 2), (87347, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum928 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum929 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum930 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum928 (mem436 Elkies28.K28Z039.datum928 hm0) ⟨87345, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum929 (mem436 Elkies28.K28Z039.datum929 hm1) ⟨87346, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum930 (mem436 Elkies28.K28Z039.datum930 hm2) ⟨87347, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148229

namespace Row148230
local instance : Fact (Nat.Prime 1123729) := ⟨Elkies28.K28Z039.datum932.prime⟩
noncomputable def split : SplitData 1123729 where
  t0 := Elkies28.K28Z039.datum932.translatedRoot
  t1 := Elkies28.K28Z039.datum933.translatedRoot
  t2 := Elkies28.K28Z039.datum934.translatedRoot
  exponent := Elkies28.K28Z039.datum932.exponent
  root0 := Elkies28.K28Z039.datum932.root
  root1 := Elkies28.K28Z039.datum933.root
  root2 := Elkies28.K28Z039.datum934.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148230)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87349, by decide⟩ ⟨87350, by decide⟩ ⟨87351, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148230) = [(87349, 2), (87350, 2), (87351, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum932 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum933 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum934 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum932 (mem436 Elkies28.K28Z039.datum932 hm0) ⟨87349, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum933 (mem436 Elkies28.K28Z039.datum933 hm1) ⟨87350, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum934 (mem436 Elkies28.K28Z039.datum934 hm2) ⟨87351, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148230

namespace Row148231
local instance : Fact (Nat.Prime 1123943) := ⟨Elkies28.K28Z039.datum942.prime⟩
noncomputable def split : SplitData 1123943 where
  t0 := Elkies28.K28Z039.datum942.translatedRoot
  t1 := Elkies28.K28Z039.datum943.translatedRoot
  t2 := Elkies28.K28Z039.datum944.translatedRoot
  exponent := Elkies28.K28Z039.datum942.exponent
  root0 := Elkies28.K28Z039.datum942.root
  root1 := Elkies28.K28Z039.datum943.root
  root2 := Elkies28.K28Z039.datum944.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148231)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87359, by decide⟩ ⟨87360, by decide⟩ ⟨87361, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148231) = [(87359, 2), (87360, 2), (87361, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum942 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum943 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum944 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum942 (mem436 Elkies28.K28Z039.datum942 hm0) ⟨87359, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum943 (mem436 Elkies28.K28Z039.datum943 hm1) ⟨87360, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum944 (mem436 Elkies28.K28Z039.datum944 hm2) ⟨87361, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148231

namespace Row148232
local instance : Fact (Nat.Prime 1124041) := ⟨Elkies28.K28Z039.datum947.prime⟩
noncomputable def split : SplitData 1124041 where
  t0 := Elkies28.K28Z039.datum947.translatedRoot
  t1 := Elkies28.K28Z039.datum948.translatedRoot
  t2 := Elkies28.K28Z039.datum949.translatedRoot
  exponent := Elkies28.K28Z039.datum947.exponent
  root0 := Elkies28.K28Z039.datum947.root
  root1 := Elkies28.K28Z039.datum948.root
  root2 := Elkies28.K28Z039.datum949.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148232)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87364, by decide⟩ ⟨87365, by decide⟩ ⟨87366, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148232) = [(87364, 2), (87365, 2), (87366, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum947 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum948 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum949 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum947 (mem436 Elkies28.K28Z039.datum947 hm0) ⟨87364, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum948 (mem436 Elkies28.K28Z039.datum948 hm1) ⟨87365, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum949 (mem436 Elkies28.K28Z039.datum949 hm2) ⟨87366, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148232

namespace Row148233
local instance : Fact (Nat.Prime 1124113) := ⟨Elkies28.K28Z039.datum953.prime⟩
noncomputable def split : SplitData 1124113 where
  t0 := Elkies28.K28Z039.datum953.translatedRoot
  t1 := Elkies28.K28Z039.datum954.translatedRoot
  t2 := Elkies28.K28Z039.datum955.translatedRoot
  exponent := Elkies28.K28Z039.datum953.exponent
  root0 := Elkies28.K28Z039.datum953.root
  root1 := Elkies28.K28Z039.datum954.root
  root2 := Elkies28.K28Z039.datum955.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148233)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87370, by decide⟩ ⟨87371, by decide⟩ ⟨87372, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148233) = [(87370, 2), (87371, 2), (87372, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum953 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum954 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum955 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum953 (mem436 Elkies28.K28Z039.datum953 hm0) ⟨87370, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum954 (mem436 Elkies28.K28Z039.datum954 hm1) ⟨87371, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum955 (mem436 Elkies28.K28Z039.datum955 hm2) ⟨87372, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148233

namespace Row148234
local instance : Fact (Nat.Prime 1124293) := ⟨Elkies28.K28Z039.datum963.prime⟩
noncomputable def split : SplitData 1124293 where
  t0 := Elkies28.K28Z039.datum963.translatedRoot
  t1 := Elkies28.K28Z039.datum964.translatedRoot
  t2 := Elkies28.K28Z039.datum965.translatedRoot
  exponent := Elkies28.K28Z039.datum963.exponent
  root0 := Elkies28.K28Z039.datum963.root
  root1 := Elkies28.K28Z039.datum964.root
  root2 := Elkies28.K28Z039.datum965.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148234)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87380, by decide⟩ ⟨87381, by decide⟩ ⟨87382, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148234) = [(87380, 2), (87381, 2), (87382, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum963 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum964 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum965 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum963 (mem436 Elkies28.K28Z039.datum963 hm0) ⟨87380, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum964 (mem436 Elkies28.K28Z039.datum964 hm1) ⟨87381, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum965 (mem436 Elkies28.K28Z039.datum965 hm2) ⟨87382, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148234

namespace Row148235
local instance : Fact (Nat.Prime 1124429) := ⟨Elkies28.K28Z039.datum973.prime⟩
noncomputable def split : SplitData 1124429 where
  t0 := Elkies28.K28Z039.datum973.translatedRoot
  t1 := Elkies28.K28Z039.datum974.translatedRoot
  t2 := Elkies28.K28Z039.datum975.translatedRoot
  exponent := Elkies28.K28Z039.datum973.exponent
  root0 := Elkies28.K28Z039.datum973.root
  root1 := Elkies28.K28Z039.datum974.root
  root2 := Elkies28.K28Z039.datum975.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148235)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87390, by decide⟩ ⟨87391, by decide⟩ ⟨87392, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148235) = [(87390, 2), (87391, 2), (87392, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum973 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum974 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum975 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum973 (mem436 Elkies28.K28Z039.datum973 hm0) ⟨87390, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum974 (mem436 Elkies28.K28Z039.datum974 hm1) ⟨87391, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum975 (mem436 Elkies28.K28Z039.datum975 hm2) ⟨87392, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148235

namespace Row148236
local instance : Fact (Nat.Prime 1124443) := ⟨Elkies28.K28Z039.datum977.prime⟩
noncomputable def split : SplitData 1124443 where
  t0 := Elkies28.K28Z039.datum977.translatedRoot
  t1 := Elkies28.K28Z039.datum978.translatedRoot
  t2 := Elkies28.K28Z039.datum979.translatedRoot
  exponent := Elkies28.K28Z039.datum977.exponent
  root0 := Elkies28.K28Z039.datum977.root
  root1 := Elkies28.K28Z039.datum978.root
  root2 := Elkies28.K28Z039.datum979.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148236)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87394, by decide⟩ ⟨87395, by decide⟩ ⟨87396, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148236) = [(87394, 2), (87395, 2), (87396, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum977 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum978 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum979 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum977 (mem436 Elkies28.K28Z039.datum977 hm0) ⟨87394, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum978 (mem436 Elkies28.K28Z039.datum978 hm1) ⟨87395, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum979 (mem436 Elkies28.K28Z039.datum979 hm2) ⟨87396, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148236

namespace Row148237
local instance : Fact (Nat.Prime 1124449) := ⟨Elkies28.K28Z039.datum980.prime⟩
noncomputable def split : SplitData 1124449 where
  t0 := Elkies28.K28Z039.datum980.translatedRoot
  t1 := Elkies28.K28Z039.datum981.translatedRoot
  t2 := Elkies28.K28Z039.datum982.translatedRoot
  exponent := Elkies28.K28Z039.datum980.exponent
  root0 := Elkies28.K28Z039.datum980.root
  root1 := Elkies28.K28Z039.datum981.root
  root2 := Elkies28.K28Z039.datum982.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148237)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87397, by decide⟩ ⟨87398, by decide⟩ ⟨87399, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148237) = [(87397, 2), (87398, 2), (87399, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum980 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum981 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum982 ∈ Elkies28.K28C436.rawData := by simp [Elkies28.K28C436.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum980 (mem436 Elkies28.K28Z039.datum980 hm0) ⟨87397, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum981 (mem436 Elkies28.K28Z039.datum981 hm1) ⟨87398, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum982 (mem436 Elkies28.K28Z039.datum982 hm2) ⟨87399, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148237

namespace Row148238
local instance : Fact (Nat.Prime 1124509) := ⟨Elkies28.K28Z039.datum983.prime⟩
noncomputable def split : SplitData 1124509 where
  t0 := Elkies28.K28Z039.datum983.translatedRoot
  t1 := Elkies28.K28Z039.datum984.translatedRoot
  t2 := Elkies28.K28Z039.datum985.translatedRoot
  exponent := Elkies28.K28Z039.datum983.exponent
  root0 := Elkies28.K28Z039.datum983.root
  root1 := Elkies28.K28Z039.datum984.root
  root2 := Elkies28.K28Z039.datum985.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148238)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87400, by decide⟩ ⟨87401, by decide⟩ ⟨87402, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148238) = [(87400, 2), (87401, 2), (87402, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum983 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum984 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum985 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum983 (mem437 Elkies28.K28Z039.datum983 hm0) ⟨87400, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum984 (mem437 Elkies28.K28Z039.datum984 hm1) ⟨87401, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum985 (mem437 Elkies28.K28Z039.datum985 hm2) ⟨87402, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148238

namespace Row148239
local instance : Fact (Nat.Prime 1124551) := ⟨Elkies28.K28Z039.datum986.prime⟩
noncomputable def split : SplitData 1124551 where
  t0 := Elkies28.K28Z039.datum986.translatedRoot
  t1 := Elkies28.K28Z039.datum987.translatedRoot
  t2 := Elkies28.K28Z039.datum988.translatedRoot
  exponent := Elkies28.K28Z039.datum986.exponent
  root0 := Elkies28.K28Z039.datum986.root
  root1 := Elkies28.K28Z039.datum987.root
  root2 := Elkies28.K28Z039.datum988.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148239)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87403, by decide⟩ ⟨87404, by decide⟩ ⟨87405, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148239) = [(87403, 2), (87404, 2), (87405, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum986 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum987 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum988 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum986 (mem437 Elkies28.K28Z039.datum986 hm0) ⟨87403, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum987 (mem437 Elkies28.K28Z039.datum987 hm1) ⟨87404, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum988 (mem437 Elkies28.K28Z039.datum988 hm2) ⟨87405, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148239

namespace Row148240
local instance : Fact (Nat.Prime 1124597) := ⟨Elkies28.K28Z039.datum991.prime⟩
noncomputable def split : SplitData 1124597 where
  t0 := Elkies28.K28Z039.datum991.translatedRoot
  t1 := Elkies28.K28Z039.datum992.translatedRoot
  t2 := Elkies28.K28Z039.datum993.translatedRoot
  exponent := Elkies28.K28Z039.datum991.exponent
  root0 := Elkies28.K28Z039.datum991.root
  root1 := Elkies28.K28Z039.datum992.root
  root2 := Elkies28.K28Z039.datum993.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148240)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87408, by decide⟩ ⟨87409, by decide⟩ ⟨87410, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148240) = [(87408, 2), (87409, 2), (87410, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum991 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum992 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum993 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum991 (mem437 Elkies28.K28Z039.datum991 hm0) ⟨87408, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum992 (mem437 Elkies28.K28Z039.datum992 hm1) ⟨87409, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum993 (mem437 Elkies28.K28Z039.datum993 hm2) ⟨87410, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148240

namespace Row148241
local instance : Fact (Nat.Prime 1124603) := ⟨Elkies28.K28Z039.datum994.prime⟩
noncomputable def split : SplitData 1124603 where
  t0 := Elkies28.K28Z039.datum994.translatedRoot
  t1 := Elkies28.K28Z039.datum995.translatedRoot
  t2 := Elkies28.K28Z039.datum996.translatedRoot
  exponent := Elkies28.K28Z039.datum994.exponent
  root0 := Elkies28.K28Z039.datum994.root
  root1 := Elkies28.K28Z039.datum995.root
  root2 := Elkies28.K28Z039.datum996.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148241)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87411, by decide⟩ ⟨87412, by decide⟩ ⟨87413, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148241) = [(87411, 2), (87412, 2), (87413, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum994 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum995 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum996 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum994 (mem437 Elkies28.K28Z039.datum994 hm0) ⟨87411, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum995 (mem437 Elkies28.K28Z039.datum995 hm1) ⟨87412, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum996 (mem437 Elkies28.K28Z039.datum996 hm2) ⟨87413, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148241

namespace Row148242
local instance : Fact (Nat.Prime 1124639) := ⟨Elkies28.K28Z039.datum997.prime⟩
noncomputable def split : SplitData 1124639 where
  t0 := Elkies28.K28Z039.datum997.translatedRoot
  t1 := Elkies28.K28Z039.datum998.translatedRoot
  t2 := Elkies28.K28Z039.datum999.translatedRoot
  exponent := Elkies28.K28Z039.datum997.exponent
  root0 := Elkies28.K28Z039.datum997.root
  root1 := Elkies28.K28Z039.datum998.root
  root2 := Elkies28.K28Z039.datum999.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148242)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87414, by decide⟩ ⟨87415, by decide⟩ ⟨87416, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148242) = [(87414, 2), (87415, 2), (87416, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum997 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum998 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum999 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z039.datum997 (mem437 Elkies28.K28Z039.datum997 hm0) ⟨87414, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum998 (mem437 Elkies28.K28Z039.datum998 hm1) ⟨87415, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z039.datum999 (mem437 Elkies28.K28Z039.datum999 hm2) ⟨87416, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148242

namespace Row148243
local instance : Fact (Nat.Prime 1124659) := ⟨Elkies28.K28Z040.datum001.prime⟩
noncomputable def split : SplitData 1124659 where
  t0 := Elkies28.K28Z040.datum001.translatedRoot
  t1 := Elkies28.K28Z040.datum002.translatedRoot
  t2 := Elkies28.K28Z040.datum003.translatedRoot
  exponent := Elkies28.K28Z040.datum001.exponent
  root0 := Elkies28.K28Z040.datum001.root
  root1 := Elkies28.K28Z040.datum002.root
  root2 := Elkies28.K28Z040.datum003.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148243)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87418, by decide⟩ ⟨87419, by decide⟩ ⟨87420, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148243) = [(87418, 2), (87419, 2), (87420, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum001 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum002 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum003 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum001 (mem437 Elkies28.K28Z040.datum001 hm0) ⟨87418, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum002 (mem437 Elkies28.K28Z040.datum002 hm1) ⟨87419, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum003 (mem437 Elkies28.K28Z040.datum003 hm2) ⟨87420, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148243

namespace Row148244
local instance : Fact (Nat.Prime 1124719) := ⟨Elkies28.K28Z040.datum007.prime⟩
noncomputable def split : SplitData 1124719 where
  t0 := Elkies28.K28Z040.datum007.translatedRoot
  t1 := Elkies28.K28Z040.datum008.translatedRoot
  t2 := Elkies28.K28Z040.datum009.translatedRoot
  exponent := Elkies28.K28Z040.datum007.exponent
  root0 := Elkies28.K28Z040.datum007.root
  root1 := Elkies28.K28Z040.datum008.root
  root2 := Elkies28.K28Z040.datum009.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148244)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87424, by decide⟩ ⟨87425, by decide⟩ ⟨87426, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148244) = [(87424, 2), (87425, 2), (87426, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum007 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum008 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum009 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum007 (mem437 Elkies28.K28Z040.datum007 hm0) ⟨87424, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum008 (mem437 Elkies28.K28Z040.datum008 hm1) ⟨87425, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum009 (mem437 Elkies28.K28Z040.datum009 hm2) ⟨87426, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148244

namespace Row148245
local instance : Fact (Nat.Prime 1124987) := ⟨Elkies28.K28Z040.datum025.prime⟩
noncomputable def split : SplitData 1124987 where
  t0 := Elkies28.K28Z040.datum025.translatedRoot
  t1 := Elkies28.K28Z040.datum026.translatedRoot
  t2 := Elkies28.K28Z040.datum027.translatedRoot
  exponent := Elkies28.K28Z040.datum025.exponent
  root0 := Elkies28.K28Z040.datum025.root
  root1 := Elkies28.K28Z040.datum026.root
  root2 := Elkies28.K28Z040.datum027.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148245)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87442, by decide⟩ ⟨87443, by decide⟩ ⟨87444, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148245) = [(87442, 2), (87443, 2), (87444, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum025 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum026 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum027 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum025 (mem437 Elkies28.K28Z040.datum025 hm0) ⟨87442, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum026 (mem437 Elkies28.K28Z040.datum026 hm1) ⟨87443, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum027 (mem437 Elkies28.K28Z040.datum027 hm2) ⟨87444, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148245

namespace Row148246
local instance : Fact (Nat.Prime 1125053) := ⟨Elkies28.K28Z040.datum030.prime⟩
noncomputable def split : SplitData 1125053 where
  t0 := Elkies28.K28Z040.datum030.translatedRoot
  t1 := Elkies28.K28Z040.datum031.translatedRoot
  t2 := Elkies28.K28Z040.datum032.translatedRoot
  exponent := Elkies28.K28Z040.datum030.exponent
  root0 := Elkies28.K28Z040.datum030.root
  root1 := Elkies28.K28Z040.datum031.root
  root2 := Elkies28.K28Z040.datum032.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148246)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87447, by decide⟩ ⟨87448, by decide⟩ ⟨87449, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148246) = [(87447, 2), (87448, 2), (87449, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum030 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum031 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum032 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum030 (mem437 Elkies28.K28Z040.datum030 hm0) ⟨87447, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum031 (mem437 Elkies28.K28Z040.datum031 hm1) ⟨87448, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum032 (mem437 Elkies28.K28Z040.datum032 hm2) ⟨87449, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148246

namespace Row148247
local instance : Fact (Nat.Prime 1125221) := ⟨Elkies28.K28Z040.datum039.prime⟩
noncomputable def split : SplitData 1125221 where
  t0 := Elkies28.K28Z040.datum039.translatedRoot
  t1 := Elkies28.K28Z040.datum040.translatedRoot
  t2 := Elkies28.K28Z040.datum041.translatedRoot
  exponent := Elkies28.K28Z040.datum039.exponent
  root0 := Elkies28.K28Z040.datum039.root
  root1 := Elkies28.K28Z040.datum040.root
  root2 := Elkies28.K28Z040.datum041.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148247)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨87456, by decide⟩ ⟨87457, by decide⟩ ⟨87458, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148247) = [(87456, 2), (87457, 2), (87458, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum039 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum040 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z040.datum041 ∈ Elkies28.K28C437.rawData := by simp [Elkies28.K28C437.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z040.datum039 (mem437 Elkies28.K28Z040.datum039 hm0) ⟨87456, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum040 (mem437 Elkies28.K28Z040.datum040 hm1) ⟨87457, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z040.datum041 (mem437 Elkies28.K28Z040.datum041 hm2) ⟨87458, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148247

def part000 : List (Fin 149155) := [rowFin 148148, rowFin 148149, rowFin 148150, rowFin 148151, rowFin 148152, rowFin 148153, rowFin 148154, rowFin 148155, rowFin 148156, rowFin 148157]

def part001 : List (Fin 149155) := [rowFin 148158, rowFin 148159, rowFin 148160, rowFin 148161, rowFin 148162, rowFin 148163, rowFin 148164, rowFin 148165, rowFin 148166, rowFin 148167]

def part002 : List (Fin 149155) := [rowFin 148168, rowFin 148169, rowFin 148170, rowFin 148171, rowFin 148172, rowFin 148173, rowFin 148174, rowFin 148175, rowFin 148176, rowFin 148177]

def part003 : List (Fin 149155) := [rowFin 148178, rowFin 148179, rowFin 148180, rowFin 148181, rowFin 148182, rowFin 148183, rowFin 148184, rowFin 148185, rowFin 148186, rowFin 148187]

def part004 : List (Fin 149155) := [rowFin 148188, rowFin 148189, rowFin 148190, rowFin 148191, rowFin 148192, rowFin 148193, rowFin 148194, rowFin 148195, rowFin 148196, rowFin 148197]

def part005 : List (Fin 149155) := [rowFin 148198, rowFin 148199, rowFin 148200, rowFin 148201, rowFin 148202, rowFin 148203, rowFin 148204, rowFin 148205, rowFin 148206, rowFin 148207]

def part006 : List (Fin 149155) := [rowFin 148208, rowFin 148209, rowFin 148210, rowFin 148211, rowFin 148212, rowFin 148213, rowFin 148214, rowFin 148215, rowFin 148216, rowFin 148217]

def part007 : List (Fin 149155) := [rowFin 148218, rowFin 148219, rowFin 148220, rowFin 148221, rowFin 148222, rowFin 148223, rowFin 148224, rowFin 148225, rowFin 148226, rowFin 148227]

def part008 : List (Fin 149155) := [rowFin 148228, rowFin 148229, rowFin 148230, rowFin 148231, rowFin 148232, rowFin 148233, rowFin 148234, rowFin 148235, rowFin 148236, rowFin 148237]

def part009 : List (Fin 149155) := [rowFin 148238, rowFin 148239, rowFin 148240, rowFin 148241, rowFin 148242, rowFin 148243, rowFin 148244, rowFin 148245, rowFin 148246, rowFin 148247]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148148.done (And.intro Row148149.done (And.intro Row148150.done (And.intro Row148151.done (And.intro Row148152.done (And.intro Row148153.done (And.intro Row148154.done (And.intro Row148155.done (And.intro Row148156.done (Row148157.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148158.done (And.intro Row148159.done (And.intro Row148160.done (And.intro Row148161.done (And.intro Row148162.done (And.intro Row148163.done (And.intro Row148164.done (And.intro Row148165.done (And.intro Row148166.done (Row148167.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148168.done (And.intro Row148169.done (And.intro Row148170.done (And.intro Row148171.done (And.intro Row148172.done (And.intro Row148173.done (And.intro Row148174.done (And.intro Row148175.done (And.intro Row148176.done (Row148177.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148178.done (And.intro Row148179.done (And.intro Row148180.done (And.intro Row148181.done (And.intro Row148182.done (And.intro Row148183.done (And.intro Row148184.done (And.intro Row148185.done (And.intro Row148186.done (Row148187.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148188.done (And.intro Row148189.done (And.intro Row148190.done (And.intro Row148191.done (And.intro Row148192.done (And.intro Row148193.done (And.intro Row148194.done (And.intro Row148195.done (And.intro Row148196.done (Row148197.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148198.done (And.intro Row148199.done (And.intro Row148200.done (And.intro Row148201.done (And.intro Row148202.done (And.intro Row148203.done (And.intro Row148204.done (And.intro Row148205.done (And.intro Row148206.done (Row148207.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148208.done (And.intro Row148209.done (And.intro Row148210.done (And.intro Row148211.done (And.intro Row148212.done (And.intro Row148213.done (And.intro Row148214.done (And.intro Row148215.done (And.intro Row148216.done (Row148217.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148218.done (And.intro Row148219.done (And.intro Row148220.done (And.intro Row148221.done (And.intro Row148222.done (And.intro Row148223.done (And.intro Row148224.done (And.intro Row148225.done (And.intro Row148226.done (Row148227.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148228.done (And.intro Row148229.done (And.intro Row148230.done (And.intro Row148231.done (And.intro Row148232.done (And.intro Row148233.done (And.intro Row148234.done (And.intro Row148235.done (And.intro Row148236.done (Row148237.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148238.done (And.intro Row148239.done (And.intro Row148240.done (And.intro Row148241.done (And.intro Row148242.done (And.intro Row148243.done (And.intro Row148244.done (And.intro Row148245.done (And.intro Row148246.done (Row148247.done)))))))))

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
end Elkies28.ScalarShards.G146
