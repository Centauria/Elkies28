import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Q017
import roots.K28Q018
import roots.K28Q019

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G042
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem122 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C122.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N001.rawData,
    Elkies28.K28T00N015.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))

private lemma mem123 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C123.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N001.rawData,
    Elkies28.K28T00N015.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))

private lemma mem124 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C124.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N001.rawData,
    Elkies28.K28T00N015.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))

private lemma mem125 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C125.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N001.rawData,
    Elkies28.K28T00N015.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))

namespace Row137748
local instance : Fact (Nat.Prime 281627) := ⟨Elkies28.K28Q017.datum335.prime⟩
noncomputable def split : SplitData 281627 where
  t0 := Elkies28.K28Q017.datum335.translatedRoot
  t1 := Elkies28.K28Q017.datum336.translatedRoot
  t2 := Elkies28.K28Q017.datum337.translatedRoot
  exponent := Elkies28.K28Q017.datum335.exponent
  root0 := Elkies28.K28Q017.datum335.root
  root1 := Elkies28.K28Q017.datum336.root
  root2 := Elkies28.K28Q017.datum337.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137748)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24552, by decide⟩ ⟨24553, by decide⟩ ⟨24554, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137748) = [(24552, 2), (24553, 2), (24554, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum335 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum336 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum337 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q017.datum335 (mem122 Elkies28.K28Q017.datum335 hm0) ⟨24552, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum336 (mem122 Elkies28.K28Q017.datum336 hm1) ⟨24553, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum337 (mem122 Elkies28.K28Q017.datum337 hm2) ⟨24554, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137748

namespace Row137749
local instance : Fact (Nat.Prime 281641) := ⟨Elkies28.K28Q017.datum338.prime⟩
noncomputable def split : SplitData 281641 where
  t0 := Elkies28.K28Q017.datum338.translatedRoot
  t1 := Elkies28.K28Q017.datum339.translatedRoot
  t2 := Elkies28.K28Q017.datum340.translatedRoot
  exponent := Elkies28.K28Q017.datum338.exponent
  root0 := Elkies28.K28Q017.datum338.root
  root1 := Elkies28.K28Q017.datum339.root
  root2 := Elkies28.K28Q017.datum340.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137749)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24555, by decide⟩ ⟨24556, by decide⟩ ⟨24557, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137749) = [(24555, 2), (24556, 2), (24557, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum338 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum339 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum340 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q017.datum338 (mem122 Elkies28.K28Q017.datum338 hm0) ⟨24555, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum339 (mem122 Elkies28.K28Q017.datum339 hm1) ⟨24556, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum340 (mem122 Elkies28.K28Q017.datum340 hm2) ⟨24557, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137749

namespace Row137750
local instance : Fact (Nat.Prime 281663) := ⟨Elkies28.K28Q017.datum342.prime⟩
noncomputable def split : SplitData 281663 where
  t0 := Elkies28.K28Q017.datum342.translatedRoot
  t1 := Elkies28.K28Q017.datum343.translatedRoot
  t2 := Elkies28.K28Q017.datum344.translatedRoot
  exponent := Elkies28.K28Q017.datum342.exponent
  root0 := Elkies28.K28Q017.datum342.root
  root1 := Elkies28.K28Q017.datum343.root
  root2 := Elkies28.K28Q017.datum344.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137750)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24559, by decide⟩ ⟨24560, by decide⟩ ⟨24561, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137750) = [(24559, 2), (24560, 2), (24561, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum342 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum343 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum344 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q017.datum342 (mem122 Elkies28.K28Q017.datum342 hm0) ⟨24559, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum343 (mem122 Elkies28.K28Q017.datum343 hm1) ⟨24560, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum344 (mem122 Elkies28.K28Q017.datum344 hm2) ⟨24561, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137750

namespace Row137751
local instance : Fact (Nat.Prime 281717) := ⟨Elkies28.K28Q017.datum347.prime⟩
noncomputable def split : SplitData 281717 where
  t0 := Elkies28.K28Q017.datum347.translatedRoot
  t1 := Elkies28.K28Q017.datum348.translatedRoot
  t2 := Elkies28.K28Q017.datum349.translatedRoot
  exponent := Elkies28.K28Q017.datum347.exponent
  root0 := Elkies28.K28Q017.datum347.root
  root1 := Elkies28.K28Q017.datum348.root
  root2 := Elkies28.K28Q017.datum349.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137751)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24564, by decide⟩ ⟨24565, by decide⟩ ⟨24566, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137751) = [(24564, 2), (24565, 2), (24566, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum347 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum348 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum349 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q017.datum347 (mem122 Elkies28.K28Q017.datum347 hm0) ⟨24564, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum348 (mem122 Elkies28.K28Q017.datum348 hm1) ⟨24565, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum349 (mem122 Elkies28.K28Q017.datum349 hm2) ⟨24566, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137751

namespace Row137752
local instance : Fact (Nat.Prime 281761) := ⟨Elkies28.K28Q017.datum352.prime⟩
noncomputable def split : SplitData 281761 where
  t0 := Elkies28.K28Q017.datum352.translatedRoot
  t1 := Elkies28.K28Q017.datum353.translatedRoot
  t2 := Elkies28.K28Q017.datum354.translatedRoot
  exponent := Elkies28.K28Q017.datum352.exponent
  root0 := Elkies28.K28Q017.datum352.root
  root1 := Elkies28.K28Q017.datum353.root
  root2 := Elkies28.K28Q017.datum354.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137752)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24569, by decide⟩ ⟨24570, by decide⟩ ⟨24571, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137752) = [(24569, 2), (24570, 2), (24571, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum352 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum353 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum354 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q017.datum352 (mem122 Elkies28.K28Q017.datum352 hm0) ⟨24569, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum353 (mem122 Elkies28.K28Q017.datum353 hm1) ⟨24570, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum354 (mem122 Elkies28.K28Q017.datum354 hm2) ⟨24571, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137752

namespace Row137753
local instance : Fact (Nat.Prime 281803) := ⟨Elkies28.K28Q017.datum359.prime⟩
noncomputable def split : SplitData 281803 where
  t0 := Elkies28.K28Q017.datum359.translatedRoot
  t1 := Elkies28.K28Q017.datum360.translatedRoot
  t2 := Elkies28.K28Q017.datum361.translatedRoot
  exponent := Elkies28.K28Q017.datum359.exponent
  root0 := Elkies28.K28Q017.datum359.root
  root1 := Elkies28.K28Q017.datum360.root
  root2 := Elkies28.K28Q017.datum361.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137753)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24576, by decide⟩ ⟨24577, by decide⟩ ⟨24578, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137753) = [(24576, 2), (24577, 2), (24578, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum359 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum360 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum361 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q017.datum359 (mem122 Elkies28.K28Q017.datum359 hm0) ⟨24576, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum360 (mem122 Elkies28.K28Q017.datum360 hm1) ⟨24577, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum361 (mem122 Elkies28.K28Q017.datum361 hm2) ⟨24578, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137753

namespace Row137754
local instance : Fact (Nat.Prime 281807) := ⟨Elkies28.K28Q017.datum362.prime⟩
noncomputable def split : SplitData 281807 where
  t0 := Elkies28.K28Q017.datum362.translatedRoot
  t1 := Elkies28.K28Q017.datum363.translatedRoot
  t2 := Elkies28.K28Q017.datum364.translatedRoot
  exponent := Elkies28.K28Q017.datum362.exponent
  root0 := Elkies28.K28Q017.datum362.root
  root1 := Elkies28.K28Q017.datum363.root
  root2 := Elkies28.K28Q017.datum364.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137754)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24579, by decide⟩ ⟨24580, by decide⟩ ⟨24581, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137754) = [(24579, 2), (24580, 2), (24581, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum362 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum363 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum364 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q017.datum362 (mem122 Elkies28.K28Q017.datum362 hm0) ⟨24579, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum363 (mem122 Elkies28.K28Q017.datum363 hm1) ⟨24580, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum364 (mem122 Elkies28.K28Q017.datum364 hm2) ⟨24581, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137754

namespace Row137755
local instance : Fact (Nat.Prime 281849) := ⟨Elkies28.K28Q017.datum366.prime⟩
noncomputable def split : SplitData 281849 where
  t0 := Elkies28.K28Q017.datum366.translatedRoot
  t1 := Elkies28.K28Q017.datum367.translatedRoot
  t2 := Elkies28.K28Q017.datum368.translatedRoot
  exponent := Elkies28.K28Q017.datum366.exponent
  root0 := Elkies28.K28Q017.datum366.root
  root1 := Elkies28.K28Q017.datum367.root
  root2 := Elkies28.K28Q017.datum368.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137755)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24583, by decide⟩ ⟨24584, by decide⟩ ⟨24585, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137755) = [(24583, 2), (24584, 2), (24585, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum366 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum367 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum368 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q017.datum366 (mem122 Elkies28.K28Q017.datum366 hm0) ⟨24583, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum367 (mem122 Elkies28.K28Q017.datum367 hm1) ⟨24584, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum368 (mem122 Elkies28.K28Q017.datum368 hm2) ⟨24585, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137755

namespace Row137756
local instance : Fact (Nat.Prime 281867) := ⟨Elkies28.K28Q017.datum370.prime⟩
noncomputable def split : SplitData 281867 where
  t0 := Elkies28.K28Q017.datum370.translatedRoot
  t1 := Elkies28.K28Q017.datum371.translatedRoot
  t2 := Elkies28.K28Q017.datum372.translatedRoot
  exponent := Elkies28.K28Q017.datum370.exponent
  root0 := Elkies28.K28Q017.datum370.root
  root1 := Elkies28.K28Q017.datum371.root
  root2 := Elkies28.K28Q017.datum372.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137756)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24587, by decide⟩ ⟨24588, by decide⟩ ⟨24589, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137756) = [(24587, 2), (24588, 2), (24589, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum370 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum371 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum372 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q017.datum370 (mem122 Elkies28.K28Q017.datum370 hm0) ⟨24587, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum371 (mem122 Elkies28.K28Q017.datum371 hm1) ⟨24588, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum372 (mem122 Elkies28.K28Q017.datum372 hm2) ⟨24589, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137756

namespace Row137757
local instance : Fact (Nat.Prime 281993) := ⟨Elkies28.K28Q017.datum379.prime⟩
noncomputable def split : SplitData 281993 where
  t0 := Elkies28.K28Q017.datum379.translatedRoot
  t1 := Elkies28.K28Q017.datum380.translatedRoot
  t2 := Elkies28.K28Q017.datum381.translatedRoot
  exponent := Elkies28.K28Q017.datum379.exponent
  root0 := Elkies28.K28Q017.datum379.root
  root1 := Elkies28.K28Q017.datum380.root
  root2 := Elkies28.K28Q017.datum381.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137757)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24596, by decide⟩ ⟨24597, by decide⟩ ⟨24598, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137757) = [(24596, 2), (24597, 2), (24598, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum379 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum380 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum381 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q017.datum379 (mem122 Elkies28.K28Q017.datum379 hm0) ⟨24596, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum380 (mem122 Elkies28.K28Q017.datum380 hm1) ⟨24597, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum381 (mem122 Elkies28.K28Q017.datum381 hm2) ⟨24598, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137757

namespace Row137758
local instance : Fact (Nat.Prime 282001) := ⟨Elkies28.K28Q017.datum382.prime⟩
noncomputable def split : SplitData 282001 where
  t0 := Elkies28.K28Q017.datum382.translatedRoot
  t1 := Elkies28.K28Q017.datum383.translatedRoot
  t2 := Elkies28.K28Q017.datum384.translatedRoot
  exponent := Elkies28.K28Q017.datum382.exponent
  root0 := Elkies28.K28Q017.datum382.root
  root1 := Elkies28.K28Q017.datum383.root
  root2 := Elkies28.K28Q017.datum384.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137758)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24599, by decide⟩ ⟨24600, by decide⟩ ⟨24601, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137758) = [(24599, 2), (24600, 2), (24601, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum382 ∈ Elkies28.K28C122.rawData := by simp [Elkies28.K28C122.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum383 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum384 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q017.datum382 (mem122 Elkies28.K28Q017.datum382 hm0) ⟨24599, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum383 (mem123 Elkies28.K28Q017.datum383 hm1) ⟨24600, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum384 (mem123 Elkies28.K28Q017.datum384 hm2) ⟨24601, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137758

namespace Row137759
local instance : Fact (Nat.Prime 282071) := ⟨Elkies28.K28Q017.datum388.prime⟩
noncomputable def split : SplitData 282071 where
  t0 := Elkies28.K28Q017.datum388.translatedRoot
  t1 := Elkies28.K28Q017.datum389.translatedRoot
  t2 := Elkies28.K28Q017.datum390.translatedRoot
  exponent := Elkies28.K28Q017.datum388.exponent
  root0 := Elkies28.K28Q017.datum388.root
  root1 := Elkies28.K28Q017.datum389.root
  root2 := Elkies28.K28Q017.datum390.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137759)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24605, by decide⟩ ⟨24606, by decide⟩ ⟨24607, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137759) = [(24605, 2), (24606, 2), (24607, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum388 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum389 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum390 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q017.datum388 (mem123 Elkies28.K28Q017.datum388 hm0) ⟨24605, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum389 (mem123 Elkies28.K28Q017.datum389 hm1) ⟨24606, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q017.datum390 (mem123 Elkies28.K28Q017.datum390 hm2) ⟨24607, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137759

namespace Row137760
local instance : Fact (Nat.Prime 282313) := ⟨Elkies28.K28Q018.datum003.prime⟩
noncomputable def split : SplitData 282313 where
  t0 := Elkies28.K28Q018.datum003.translatedRoot
  t1 := Elkies28.K28Q018.datum004.translatedRoot
  t2 := Elkies28.K28Q018.datum005.translatedRoot
  exponent := Elkies28.K28Q018.datum003.exponent
  root0 := Elkies28.K28Q018.datum003.root
  root1 := Elkies28.K28Q018.datum004.root
  root2 := Elkies28.K28Q018.datum005.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137760)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24620, by decide⟩ ⟨24621, by decide⟩ ⟨24622, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137760) = [(24620, 2), (24621, 2), (24622, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum003 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum004 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum005 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q018.datum003 (mem123 Elkies28.K28Q018.datum003 hm0) ⟨24620, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum004 (mem123 Elkies28.K28Q018.datum004 hm1) ⟨24621, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum005 (mem123 Elkies28.K28Q018.datum005 hm2) ⟨24622, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137760

namespace Row137761
local instance : Fact (Nat.Prime 282349) := ⟨Elkies28.K28Q018.datum006.prime⟩
noncomputable def split : SplitData 282349 where
  t0 := Elkies28.K28Q018.datum006.translatedRoot
  t1 := Elkies28.K28Q018.datum007.translatedRoot
  t2 := Elkies28.K28Q018.datum008.translatedRoot
  exponent := Elkies28.K28Q018.datum006.exponent
  root0 := Elkies28.K28Q018.datum006.root
  root1 := Elkies28.K28Q018.datum007.root
  root2 := Elkies28.K28Q018.datum008.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137761)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24623, by decide⟩ ⟨24624, by decide⟩ ⟨24625, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137761) = [(24623, 2), (24624, 2), (24625, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum006 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum007 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum008 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q018.datum006 (mem123 Elkies28.K28Q018.datum006 hm0) ⟨24623, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum007 (mem123 Elkies28.K28Q018.datum007 hm1) ⟨24624, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum008 (mem123 Elkies28.K28Q018.datum008 hm2) ⟨24625, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137761

namespace Row137762
local instance : Fact (Nat.Prime 282391) := ⟨Elkies28.K28Q018.datum011.prime⟩
noncomputable def split : SplitData 282391 where
  t0 := Elkies28.K28Q018.datum011.translatedRoot
  t1 := Elkies28.K28Q018.datum012.translatedRoot
  t2 := Elkies28.K28Q018.datum013.translatedRoot
  exponent := Elkies28.K28Q018.datum011.exponent
  root0 := Elkies28.K28Q018.datum011.root
  root1 := Elkies28.K28Q018.datum012.root
  root2 := Elkies28.K28Q018.datum013.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137762)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24628, by decide⟩ ⟨24629, by decide⟩ ⟨24630, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137762) = [(24628, 2), (24629, 2), (24630, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum011 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum012 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum013 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q018.datum011 (mem123 Elkies28.K28Q018.datum011 hm0) ⟨24628, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum012 (mem123 Elkies28.K28Q018.datum012 hm1) ⟨24629, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum013 (mem123 Elkies28.K28Q018.datum013 hm2) ⟨24630, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137762

namespace Row137763
local instance : Fact (Nat.Prime 282493) := ⟨Elkies28.K28Q018.datum018.prime⟩
noncomputable def split : SplitData 282493 where
  t0 := Elkies28.K28Q018.datum018.translatedRoot
  t1 := Elkies28.K28Q018.datum019.translatedRoot
  t2 := Elkies28.K28Q018.datum020.translatedRoot
  exponent := Elkies28.K28Q018.datum018.exponent
  root0 := Elkies28.K28Q018.datum018.root
  root1 := Elkies28.K28Q018.datum019.root
  root2 := Elkies28.K28Q018.datum020.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137763)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24635, by decide⟩ ⟨24636, by decide⟩ ⟨24637, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137763) = [(24635, 2), (24636, 2), (24637, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum018 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum019 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum020 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q018.datum018 (mem123 Elkies28.K28Q018.datum018 hm0) ⟨24635, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum019 (mem123 Elkies28.K28Q018.datum019 hm1) ⟨24636, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum020 (mem123 Elkies28.K28Q018.datum020 hm2) ⟨24637, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137763

namespace Row137764
local instance : Fact (Nat.Prime 282683) := ⟨Elkies28.K28Q018.datum030.prime⟩
noncomputable def split : SplitData 282683 where
  t0 := Elkies28.K28Q018.datum030.translatedRoot
  t1 := Elkies28.K28Q018.datum031.translatedRoot
  t2 := Elkies28.K28Q018.datum032.translatedRoot
  exponent := Elkies28.K28Q018.datum030.exponent
  root0 := Elkies28.K28Q018.datum030.root
  root1 := Elkies28.K28Q018.datum031.root
  root2 := Elkies28.K28Q018.datum032.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137764)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24647, by decide⟩ ⟨24648, by decide⟩ ⟨24649, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137764) = [(24647, 2), (24648, 2), (24649, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum030 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum031 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum032 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q018.datum030 (mem123 Elkies28.K28Q018.datum030 hm0) ⟨24647, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum031 (mem123 Elkies28.K28Q018.datum031 hm1) ⟨24648, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum032 (mem123 Elkies28.K28Q018.datum032 hm2) ⟨24649, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137764

namespace Row137765
local instance : Fact (Nat.Prime 282703) := ⟨Elkies28.K28Q018.datum035.prime⟩
noncomputable def split : SplitData 282703 where
  t0 := Elkies28.K28Q018.datum035.translatedRoot
  t1 := Elkies28.K28Q018.datum036.translatedRoot
  t2 := Elkies28.K28Q018.datum037.translatedRoot
  exponent := Elkies28.K28Q018.datum035.exponent
  root0 := Elkies28.K28Q018.datum035.root
  root1 := Elkies28.K28Q018.datum036.root
  root2 := Elkies28.K28Q018.datum037.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137765)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24652, by decide⟩ ⟨24653, by decide⟩ ⟨24654, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137765) = [(24652, 2), (24653, 2), (24654, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum035 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum036 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum037 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q018.datum035 (mem123 Elkies28.K28Q018.datum035 hm0) ⟨24652, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum036 (mem123 Elkies28.K28Q018.datum036 hm1) ⟨24653, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum037 (mem123 Elkies28.K28Q018.datum037 hm2) ⟨24654, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137765

namespace Row137766
local instance : Fact (Nat.Prime 282907) := ⟨Elkies28.K28Q018.datum048.prime⟩
noncomputable def split : SplitData 282907 where
  t0 := Elkies28.K28Q018.datum048.translatedRoot
  t1 := Elkies28.K28Q018.datum049.translatedRoot
  t2 := Elkies28.K28Q018.datum050.translatedRoot
  exponent := Elkies28.K28Q018.datum048.exponent
  root0 := Elkies28.K28Q018.datum048.root
  root1 := Elkies28.K28Q018.datum049.root
  root2 := Elkies28.K28Q018.datum050.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137766)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24665, by decide⟩ ⟨24666, by decide⟩ ⟨24667, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137766) = [(24665, 2), (24666, 2), (24667, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum048 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum049 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum050 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q018.datum048 (mem123 Elkies28.K28Q018.datum048 hm0) ⟨24665, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum049 (mem123 Elkies28.K28Q018.datum049 hm1) ⟨24666, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum050 (mem123 Elkies28.K28Q018.datum050 hm2) ⟨24667, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137766

namespace Row137767
local instance : Fact (Nat.Prime 282917) := ⟨Elkies28.K28Q018.datum053.prime⟩
noncomputable def split : SplitData 282917 where
  t0 := Elkies28.K28Q018.datum053.translatedRoot
  t1 := Elkies28.K28Q018.datum054.translatedRoot
  t2 := Elkies28.K28Q018.datum055.translatedRoot
  exponent := Elkies28.K28Q018.datum053.exponent
  root0 := Elkies28.K28Q018.datum053.root
  root1 := Elkies28.K28Q018.datum054.root
  root2 := Elkies28.K28Q018.datum055.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137767)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24670, by decide⟩ ⟨24671, by decide⟩ ⟨24672, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137767) = [(24670, 2), (24671, 2), (24672, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum053 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum054 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum055 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q018.datum053 (mem123 Elkies28.K28Q018.datum053 hm0) ⟨24670, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum054 (mem123 Elkies28.K28Q018.datum054 hm1) ⟨24671, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum055 (mem123 Elkies28.K28Q018.datum055 hm2) ⟨24672, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137767

namespace Row137768
local instance : Fact (Nat.Prime 282991) := ⟨Elkies28.K28Q018.datum059.prime⟩
noncomputable def split : SplitData 282991 where
  t0 := Elkies28.K28Q018.datum059.translatedRoot
  t1 := Elkies28.K28Q018.datum060.translatedRoot
  t2 := Elkies28.K28Q018.datum061.translatedRoot
  exponent := Elkies28.K28Q018.datum059.exponent
  root0 := Elkies28.K28Q018.datum059.root
  root1 := Elkies28.K28Q018.datum060.root
  root2 := Elkies28.K28Q018.datum061.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137768)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24676, by decide⟩ ⟨24677, by decide⟩ ⟨24678, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137768) = [(24676, 2), (24677, 2), (24678, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum059 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum060 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum061 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q018.datum059 (mem123 Elkies28.K28Q018.datum059 hm0) ⟨24676, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum060 (mem123 Elkies28.K28Q018.datum060 hm1) ⟨24677, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum061 (mem123 Elkies28.K28Q018.datum061 hm2) ⟨24678, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137768

namespace Row137769
local instance : Fact (Nat.Prime 283001) := ⟨Elkies28.K28Q018.datum062.prime⟩
noncomputable def split : SplitData 283001 where
  t0 := Elkies28.K28Q018.datum062.translatedRoot
  t1 := Elkies28.K28Q018.datum063.translatedRoot
  t2 := Elkies28.K28Q018.datum064.translatedRoot
  exponent := Elkies28.K28Q018.datum062.exponent
  root0 := Elkies28.K28Q018.datum062.root
  root1 := Elkies28.K28Q018.datum063.root
  root2 := Elkies28.K28Q018.datum064.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137769)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24679, by decide⟩ ⟨24680, by decide⟩ ⟨24681, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137769) = [(24679, 2), (24680, 2), (24681, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum062 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum063 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum064 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q018.datum062 (mem123 Elkies28.K28Q018.datum062 hm0) ⟨24679, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum063 (mem123 Elkies28.K28Q018.datum063 hm1) ⟨24680, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum064 (mem123 Elkies28.K28Q018.datum064 hm2) ⟨24681, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137769

namespace Row137770
local instance : Fact (Nat.Prime 283097) := ⟨Elkies28.K28Q018.datum067.prime⟩
noncomputable def split : SplitData 283097 where
  t0 := Elkies28.K28Q018.datum067.translatedRoot
  t1 := Elkies28.K28Q018.datum068.translatedRoot
  t2 := Elkies28.K28Q018.datum069.translatedRoot
  exponent := Elkies28.K28Q018.datum067.exponent
  root0 := Elkies28.K28Q018.datum067.root
  root1 := Elkies28.K28Q018.datum068.root
  root2 := Elkies28.K28Q018.datum069.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137770)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24684, by decide⟩ ⟨24685, by decide⟩ ⟨24686, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137770) = [(24684, 2), (24685, 2), (24686, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum067 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum068 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum069 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q018.datum067 (mem123 Elkies28.K28Q018.datum067 hm0) ⟨24684, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum068 (mem123 Elkies28.K28Q018.datum068 hm1) ⟨24685, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum069 (mem123 Elkies28.K28Q018.datum069 hm2) ⟨24686, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137770

namespace Row137771
local instance : Fact (Nat.Prime 283117) := ⟨Elkies28.K28Q018.datum072.prime⟩
noncomputable def split : SplitData 283117 where
  t0 := Elkies28.K28Q018.datum072.translatedRoot
  t1 := Elkies28.K28Q018.datum073.translatedRoot
  t2 := Elkies28.K28Q018.datum074.translatedRoot
  exponent := Elkies28.K28Q018.datum072.exponent
  root0 := Elkies28.K28Q018.datum072.root
  root1 := Elkies28.K28Q018.datum073.root
  root2 := Elkies28.K28Q018.datum074.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137771)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24689, by decide⟩ ⟨24690, by decide⟩ ⟨24691, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137771) = [(24689, 2), (24690, 2), (24691, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum072 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum073 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum074 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q018.datum072 (mem123 Elkies28.K28Q018.datum072 hm0) ⟨24689, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum073 (mem123 Elkies28.K28Q018.datum073 hm1) ⟨24690, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum074 (mem123 Elkies28.K28Q018.datum074 hm2) ⟨24691, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137771

namespace Row137772
local instance : Fact (Nat.Prime 283121) := ⟨Elkies28.K28Q018.datum075.prime⟩
noncomputable def split : SplitData 283121 where
  t0 := Elkies28.K28Q018.datum075.translatedRoot
  t1 := Elkies28.K28Q018.datum076.translatedRoot
  t2 := Elkies28.K28Q018.datum077.translatedRoot
  exponent := Elkies28.K28Q018.datum075.exponent
  root0 := Elkies28.K28Q018.datum075.root
  root1 := Elkies28.K28Q018.datum076.root
  root2 := Elkies28.K28Q018.datum077.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137772)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24692, by decide⟩ ⟨24693, by decide⟩ ⟨24694, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137772) = [(24692, 2), (24693, 2), (24694, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum075 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum076 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum077 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q018.datum075 (mem123 Elkies28.K28Q018.datum075 hm0) ⟨24692, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum076 (mem123 Elkies28.K28Q018.datum076 hm1) ⟨24693, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum077 (mem123 Elkies28.K28Q018.datum077 hm2) ⟨24694, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137772

namespace Row137773
local instance : Fact (Nat.Prime 283159) := ⟨Elkies28.K28Q018.datum079.prime⟩
noncomputable def split : SplitData 283159 where
  t0 := Elkies28.K28Q018.datum079.translatedRoot
  t1 := Elkies28.K28Q018.datum080.translatedRoot
  t2 := Elkies28.K28Q018.datum081.translatedRoot
  exponent := Elkies28.K28Q018.datum079.exponent
  root0 := Elkies28.K28Q018.datum079.root
  root1 := Elkies28.K28Q018.datum080.root
  root2 := Elkies28.K28Q018.datum081.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137773)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24696, by decide⟩ ⟨24697, by decide⟩ ⟨24698, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137773) = [(24696, 2), (24697, 2), (24698, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum079 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum080 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum081 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q018.datum079 (mem123 Elkies28.K28Q018.datum079 hm0) ⟨24696, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum080 (mem123 Elkies28.K28Q018.datum080 hm1) ⟨24697, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum081 (mem123 Elkies28.K28Q018.datum081 hm2) ⟨24698, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137773

namespace Row137774
local instance : Fact (Nat.Prime 283211) := ⟨Elkies28.K28Q018.datum084.prime⟩
noncomputable def split : SplitData 283211 where
  t0 := Elkies28.K28Q018.datum084.translatedRoot
  t1 := Elkies28.K28Q018.datum085.translatedRoot
  t2 := Elkies28.K28Q018.datum086.translatedRoot
  exponent := Elkies28.K28Q018.datum084.exponent
  root0 := Elkies28.K28Q018.datum084.root
  root1 := Elkies28.K28Q018.datum085.root
  root2 := Elkies28.K28Q018.datum086.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137774)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24701, by decide⟩ ⟨24702, by decide⟩ ⟨24703, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137774) = [(24701, 2), (24702, 2), (24703, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum084 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum085 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum086 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q018.datum084 (mem123 Elkies28.K28Q018.datum084 hm0) ⟨24701, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum085 (mem123 Elkies28.K28Q018.datum085 hm1) ⟨24702, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum086 (mem123 Elkies28.K28Q018.datum086 hm2) ⟨24703, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137774

namespace Row137775
local instance : Fact (Nat.Prime 283573) := ⟨Elkies28.K28Q018.datum099.prime⟩
noncomputable def split : SplitData 283573 where
  t0 := Elkies28.K28Q018.datum099.translatedRoot
  t1 := Elkies28.K28Q018.datum100.translatedRoot
  t2 := Elkies28.K28Q018.datum101.translatedRoot
  exponent := Elkies28.K28Q018.datum099.exponent
  root0 := Elkies28.K28Q018.datum099.root
  root1 := Elkies28.K28Q018.datum100.root
  root2 := Elkies28.K28Q018.datum101.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137775)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24716, by decide⟩ ⟨24717, by decide⟩ ⟨24718, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137775) = [(24716, 2), (24717, 2), (24718, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum099 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum100 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum101 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q018.datum099 (mem123 Elkies28.K28Q018.datum099 hm0) ⟨24716, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum100 (mem123 Elkies28.K28Q018.datum100 hm1) ⟨24717, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum101 (mem123 Elkies28.K28Q018.datum101 hm2) ⟨24718, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137775

namespace Row137776
local instance : Fact (Nat.Prime 283583) := ⟨Elkies28.K28Q018.datum102.prime⟩
noncomputable def split : SplitData 283583 where
  t0 := Elkies28.K28Q018.datum102.translatedRoot
  t1 := Elkies28.K28Q018.datum103.translatedRoot
  t2 := Elkies28.K28Q018.datum104.translatedRoot
  exponent := Elkies28.K28Q018.datum102.exponent
  root0 := Elkies28.K28Q018.datum102.root
  root1 := Elkies28.K28Q018.datum103.root
  root2 := Elkies28.K28Q018.datum104.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137776)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24719, by decide⟩ ⟨24720, by decide⟩ ⟨24721, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137776) = [(24719, 2), (24720, 2), (24721, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum102 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum103 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum104 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q018.datum102 (mem123 Elkies28.K28Q018.datum102 hm0) ⟨24719, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum103 (mem123 Elkies28.K28Q018.datum103 hm1) ⟨24720, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum104 (mem123 Elkies28.K28Q018.datum104 hm2) ⟨24721, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137776

namespace Row137777
local instance : Fact (Nat.Prime 283637) := ⟨Elkies28.K28Q018.datum107.prime⟩
noncomputable def split : SplitData 283637 where
  t0 := Elkies28.K28Q018.datum107.translatedRoot
  t1 := Elkies28.K28Q018.datum108.translatedRoot
  t2 := Elkies28.K28Q018.datum109.translatedRoot
  exponent := Elkies28.K28Q018.datum107.exponent
  root0 := Elkies28.K28Q018.datum107.root
  root1 := Elkies28.K28Q018.datum108.root
  root2 := Elkies28.K28Q018.datum109.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137777)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24724, by decide⟩ ⟨24725, by decide⟩ ⟨24726, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137777) = [(24724, 2), (24725, 2), (24726, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum107 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum108 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum109 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q018.datum107 (mem123 Elkies28.K28Q018.datum107 hm0) ⟨24724, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum108 (mem123 Elkies28.K28Q018.datum108 hm1) ⟨24725, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum109 (mem123 Elkies28.K28Q018.datum109 hm2) ⟨24726, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137777

namespace Row137778
local instance : Fact (Nat.Prime 283741) := ⟨Elkies28.K28Q018.datum113.prime⟩
noncomputable def split : SplitData 283741 where
  t0 := Elkies28.K28Q018.datum113.translatedRoot
  t1 := Elkies28.K28Q018.datum114.translatedRoot
  t2 := Elkies28.K28Q018.datum115.translatedRoot
  exponent := Elkies28.K28Q018.datum113.exponent
  root0 := Elkies28.K28Q018.datum113.root
  root1 := Elkies28.K28Q018.datum114.root
  root2 := Elkies28.K28Q018.datum115.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137778)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24730, by decide⟩ ⟨24731, by decide⟩ ⟨24732, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137778) = [(24730, 2), (24731, 2), (24732, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum113 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum114 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum115 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q018.datum113 (mem123 Elkies28.K28Q018.datum113 hm0) ⟨24730, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum114 (mem123 Elkies28.K28Q018.datum114 hm1) ⟨24731, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum115 (mem123 Elkies28.K28Q018.datum115 hm2) ⟨24732, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137778

namespace Row137779
local instance : Fact (Nat.Prime 283763) := ⟨Elkies28.K28Q018.datum116.prime⟩
noncomputable def split : SplitData 283763 where
  t0 := Elkies28.K28Q018.datum116.translatedRoot
  t1 := Elkies28.K28Q018.datum117.translatedRoot
  t2 := Elkies28.K28Q018.datum118.translatedRoot
  exponent := Elkies28.K28Q018.datum116.exponent
  root0 := Elkies28.K28Q018.datum116.root
  root1 := Elkies28.K28Q018.datum117.root
  root2 := Elkies28.K28Q018.datum118.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137779)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24733, by decide⟩ ⟨24734, by decide⟩ ⟨24735, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137779) = [(24733, 2), (24734, 2), (24735, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum116 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum117 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum118 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q018.datum116 (mem123 Elkies28.K28Q018.datum116 hm0) ⟨24733, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum117 (mem123 Elkies28.K28Q018.datum117 hm1) ⟨24734, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum118 (mem123 Elkies28.K28Q018.datum118 hm2) ⟨24735, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137779

namespace Row137780
local instance : Fact (Nat.Prime 283799) := ⟨Elkies28.K28Q018.datum119.prime⟩
noncomputable def split : SplitData 283799 where
  t0 := Elkies28.K28Q018.datum119.translatedRoot
  t1 := Elkies28.K28Q018.datum120.translatedRoot
  t2 := Elkies28.K28Q018.datum121.translatedRoot
  exponent := Elkies28.K28Q018.datum119.exponent
  root0 := Elkies28.K28Q018.datum119.root
  root1 := Elkies28.K28Q018.datum120.root
  root2 := Elkies28.K28Q018.datum121.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137780)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24736, by decide⟩ ⟨24737, by decide⟩ ⟨24738, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137780) = [(24736, 2), (24737, 2), (24738, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum119 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum120 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum121 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q018.datum119 (mem123 Elkies28.K28Q018.datum119 hm0) ⟨24736, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum120 (mem123 Elkies28.K28Q018.datum120 hm1) ⟨24737, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum121 (mem123 Elkies28.K28Q018.datum121 hm2) ⟨24738, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137780

namespace Row137781
local instance : Fact (Nat.Prime 283837) := ⟨Elkies28.K28Q018.datum124.prime⟩
noncomputable def split : SplitData 283837 where
  t0 := Elkies28.K28Q018.datum124.translatedRoot
  t1 := Elkies28.K28Q018.datum125.translatedRoot
  t2 := Elkies28.K28Q018.datum126.translatedRoot
  exponent := Elkies28.K28Q018.datum124.exponent
  root0 := Elkies28.K28Q018.datum124.root
  root1 := Elkies28.K28Q018.datum125.root
  root2 := Elkies28.K28Q018.datum126.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137781)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24741, by decide⟩ ⟨24742, by decide⟩ ⟨24743, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137781) = [(24741, 2), (24742, 2), (24743, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum124 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum125 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum126 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q018.datum124 (mem123 Elkies28.K28Q018.datum124 hm0) ⟨24741, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum125 (mem123 Elkies28.K28Q018.datum125 hm1) ⟨24742, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum126 (mem123 Elkies28.K28Q018.datum126 hm2) ⟨24743, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137781

namespace Row137782
local instance : Fact (Nat.Prime 283949) := ⟨Elkies28.K28Q018.datum129.prime⟩
noncomputable def split : SplitData 283949 where
  t0 := Elkies28.K28Q018.datum129.translatedRoot
  t1 := Elkies28.K28Q018.datum130.translatedRoot
  t2 := Elkies28.K28Q018.datum131.translatedRoot
  exponent := Elkies28.K28Q018.datum129.exponent
  root0 := Elkies28.K28Q018.datum129.root
  root1 := Elkies28.K28Q018.datum130.root
  root2 := Elkies28.K28Q018.datum131.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137782)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24746, by decide⟩ ⟨24747, by decide⟩ ⟨24748, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137782) = [(24746, 2), (24747, 2), (24748, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum129 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum130 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum131 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q018.datum129 (mem123 Elkies28.K28Q018.datum129 hm0) ⟨24746, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum130 (mem123 Elkies28.K28Q018.datum130 hm1) ⟨24747, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum131 (mem123 Elkies28.K28Q018.datum131 hm2) ⟨24748, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137782

namespace Row137783
local instance : Fact (Nat.Prime 283961) := ⟨Elkies28.K28Q018.datum133.prime⟩
noncomputable def split : SplitData 283961 where
  t0 := Elkies28.K28Q018.datum133.translatedRoot
  t1 := Elkies28.K28Q018.datum134.translatedRoot
  t2 := Elkies28.K28Q018.datum135.translatedRoot
  exponent := Elkies28.K28Q018.datum133.exponent
  root0 := Elkies28.K28Q018.datum133.root
  root1 := Elkies28.K28Q018.datum134.root
  root2 := Elkies28.K28Q018.datum135.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137783)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24750, by decide⟩ ⟨24751, by decide⟩ ⟨24752, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137783) = [(24750, 2), (24751, 2), (24752, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum133 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum134 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum135 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q018.datum133 (mem123 Elkies28.K28Q018.datum133 hm0) ⟨24750, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum134 (mem123 Elkies28.K28Q018.datum134 hm1) ⟨24751, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum135 (mem123 Elkies28.K28Q018.datum135 hm2) ⟨24752, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137783

namespace Row137784
local instance : Fact (Nat.Prime 283979) := ⟨Elkies28.K28Q018.datum136.prime⟩
noncomputable def split : SplitData 283979 where
  t0 := Elkies28.K28Q018.datum136.translatedRoot
  t1 := Elkies28.K28Q018.datum137.translatedRoot
  t2 := Elkies28.K28Q018.datum138.translatedRoot
  exponent := Elkies28.K28Q018.datum136.exponent
  root0 := Elkies28.K28Q018.datum136.root
  root1 := Elkies28.K28Q018.datum137.root
  root2 := Elkies28.K28Q018.datum138.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137784)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24753, by decide⟩ ⟨24754, by decide⟩ ⟨24755, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137784) = [(24753, 2), (24754, 2), (24755, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum136 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum137 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum138 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q018.datum136 (mem123 Elkies28.K28Q018.datum136 hm0) ⟨24753, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum137 (mem123 Elkies28.K28Q018.datum137 hm1) ⟨24754, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum138 (mem123 Elkies28.K28Q018.datum138 hm2) ⟨24755, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137784

namespace Row137785
local instance : Fact (Nat.Prime 284003) := ⟨Elkies28.K28Q018.datum139.prime⟩
noncomputable def split : SplitData 284003 where
  t0 := Elkies28.K28Q018.datum139.translatedRoot
  t1 := Elkies28.K28Q018.datum140.translatedRoot
  t2 := Elkies28.K28Q018.datum141.translatedRoot
  exponent := Elkies28.K28Q018.datum139.exponent
  root0 := Elkies28.K28Q018.datum139.root
  root1 := Elkies28.K28Q018.datum140.root
  root2 := Elkies28.K28Q018.datum141.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137785)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24756, by decide⟩ ⟨24757, by decide⟩ ⟨24758, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137785) = [(24756, 2), (24757, 2), (24758, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum139 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum140 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum141 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q018.datum139 (mem123 Elkies28.K28Q018.datum139 hm0) ⟨24756, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum140 (mem123 Elkies28.K28Q018.datum140 hm1) ⟨24757, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum141 (mem123 Elkies28.K28Q018.datum141 hm2) ⟨24758, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137785

namespace Row137786
local instance : Fact (Nat.Prime 284057) := ⟨Elkies28.K28Q018.datum143.prime⟩
noncomputable def split : SplitData 284057 where
  t0 := Elkies28.K28Q018.datum143.translatedRoot
  t1 := Elkies28.K28Q018.datum144.translatedRoot
  t2 := Elkies28.K28Q018.datum145.translatedRoot
  exponent := Elkies28.K28Q018.datum143.exponent
  root0 := Elkies28.K28Q018.datum143.root
  root1 := Elkies28.K28Q018.datum144.root
  root2 := Elkies28.K28Q018.datum145.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137786)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24760, by decide⟩ ⟨24761, by decide⟩ ⟨24762, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137786) = [(24760, 2), (24761, 2), (24762, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum143 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum144 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum145 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q018.datum143 (mem123 Elkies28.K28Q018.datum143 hm0) ⟨24760, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum144 (mem123 Elkies28.K28Q018.datum144 hm1) ⟨24761, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum145 (mem123 Elkies28.K28Q018.datum145 hm2) ⟨24762, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137786

namespace Row137787
local instance : Fact (Nat.Prime 284129) := ⟨Elkies28.K28Q018.datum149.prime⟩
noncomputable def split : SplitData 284129 where
  t0 := Elkies28.K28Q018.datum149.translatedRoot
  t1 := Elkies28.K28Q018.datum150.translatedRoot
  t2 := Elkies28.K28Q018.datum151.translatedRoot
  exponent := Elkies28.K28Q018.datum149.exponent
  root0 := Elkies28.K28Q018.datum149.root
  root1 := Elkies28.K28Q018.datum150.root
  root2 := Elkies28.K28Q018.datum151.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137787)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24766, by decide⟩ ⟨24767, by decide⟩ ⟨24768, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137787) = [(24766, 2), (24767, 2), (24768, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum149 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum150 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum151 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q018.datum149 (mem123 Elkies28.K28Q018.datum149 hm0) ⟨24766, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum150 (mem123 Elkies28.K28Q018.datum150 hm1) ⟨24767, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum151 (mem123 Elkies28.K28Q018.datum151 hm2) ⟨24768, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137787

namespace Row137788
local instance : Fact (Nat.Prime 284159) := ⟨Elkies28.K28Q018.datum152.prime⟩
noncomputable def split : SplitData 284159 where
  t0 := Elkies28.K28Q018.datum152.translatedRoot
  t1 := Elkies28.K28Q018.datum153.translatedRoot
  t2 := Elkies28.K28Q018.datum154.translatedRoot
  exponent := Elkies28.K28Q018.datum152.exponent
  root0 := Elkies28.K28Q018.datum152.root
  root1 := Elkies28.K28Q018.datum153.root
  root2 := Elkies28.K28Q018.datum154.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137788)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24769, by decide⟩ ⟨24770, by decide⟩ ⟨24771, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137788) = [(24769, 2), (24770, 2), (24771, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum152 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum153 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum154 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q018.datum152 (mem123 Elkies28.K28Q018.datum152 hm0) ⟨24769, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum153 (mem123 Elkies28.K28Q018.datum153 hm1) ⟨24770, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum154 (mem123 Elkies28.K28Q018.datum154 hm2) ⟨24771, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137788

namespace Row137789
local instance : Fact (Nat.Prime 284261) := ⟨Elkies28.K28Q018.datum162.prime⟩
noncomputable def split : SplitData 284261 where
  t0 := Elkies28.K28Q018.datum162.translatedRoot
  t1 := Elkies28.K28Q018.datum163.translatedRoot
  t2 := Elkies28.K28Q018.datum164.translatedRoot
  exponent := Elkies28.K28Q018.datum162.exponent
  root0 := Elkies28.K28Q018.datum162.root
  root1 := Elkies28.K28Q018.datum163.root
  root2 := Elkies28.K28Q018.datum164.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137789)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24779, by decide⟩ ⟨24780, by decide⟩ ⟨24781, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137789) = [(24779, 2), (24780, 2), (24781, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum162 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum163 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum164 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q018.datum162 (mem123 Elkies28.K28Q018.datum162 hm0) ⟨24779, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum163 (mem123 Elkies28.K28Q018.datum163 hm1) ⟨24780, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum164 (mem123 Elkies28.K28Q018.datum164 hm2) ⟨24781, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137789

namespace Row137790
local instance : Fact (Nat.Prime 284269) := ⟨Elkies28.K28Q018.datum165.prime⟩
noncomputable def split : SplitData 284269 where
  t0 := Elkies28.K28Q018.datum165.translatedRoot
  t1 := Elkies28.K28Q018.datum166.translatedRoot
  t2 := Elkies28.K28Q018.datum167.translatedRoot
  exponent := Elkies28.K28Q018.datum165.exponent
  root0 := Elkies28.K28Q018.datum165.root
  root1 := Elkies28.K28Q018.datum166.root
  root2 := Elkies28.K28Q018.datum167.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137790)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24782, by decide⟩ ⟨24783, by decide⟩ ⟨24784, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137790) = [(24782, 2), (24783, 2), (24784, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum165 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum166 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum167 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q018.datum165 (mem123 Elkies28.K28Q018.datum165 hm0) ⟨24782, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum166 (mem123 Elkies28.K28Q018.datum166 hm1) ⟨24783, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum167 (mem123 Elkies28.K28Q018.datum167 hm2) ⟨24784, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137790

namespace Row137791
local instance : Fact (Nat.Prime 284311) := ⟨Elkies28.K28Q018.datum168.prime⟩
noncomputable def split : SplitData 284311 where
  t0 := Elkies28.K28Q018.datum168.translatedRoot
  t1 := Elkies28.K28Q018.datum169.translatedRoot
  t2 := Elkies28.K28Q018.datum170.translatedRoot
  exponent := Elkies28.K28Q018.datum168.exponent
  root0 := Elkies28.K28Q018.datum168.root
  root1 := Elkies28.K28Q018.datum169.root
  root2 := Elkies28.K28Q018.datum170.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137791)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24785, by decide⟩ ⟨24786, by decide⟩ ⟨24787, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137791) = [(24785, 2), (24786, 2), (24787, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum168 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum169 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum170 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q018.datum168 (mem123 Elkies28.K28Q018.datum168 hm0) ⟨24785, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum169 (mem123 Elkies28.K28Q018.datum169 hm1) ⟨24786, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum170 (mem123 Elkies28.K28Q018.datum170 hm2) ⟨24787, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137791

namespace Row137792
local instance : Fact (Nat.Prime 284489) := ⟨Elkies28.K28Q018.datum179.prime⟩
noncomputable def split : SplitData 284489 where
  t0 := Elkies28.K28Q018.datum179.translatedRoot
  t1 := Elkies28.K28Q018.datum180.translatedRoot
  t2 := Elkies28.K28Q018.datum181.translatedRoot
  exponent := Elkies28.K28Q018.datum179.exponent
  root0 := Elkies28.K28Q018.datum179.root
  root1 := Elkies28.K28Q018.datum180.root
  root2 := Elkies28.K28Q018.datum181.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137792)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24796, by decide⟩ ⟨24797, by decide⟩ ⟨24798, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137792) = [(24796, 2), (24797, 2), (24798, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum179 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum180 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum181 ∈ Elkies28.K28C123.rawData := by simp [Elkies28.K28C123.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q018.datum179 (mem123 Elkies28.K28Q018.datum179 hm0) ⟨24796, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum180 (mem123 Elkies28.K28Q018.datum180 hm1) ⟨24797, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum181 (mem123 Elkies28.K28Q018.datum181 hm2) ⟨24798, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137792

namespace Row137793
local instance : Fact (Nat.Prime 284527) := ⟨Elkies28.K28Q018.datum184.prime⟩
noncomputable def split : SplitData 284527 where
  t0 := Elkies28.K28Q018.datum184.translatedRoot
  t1 := Elkies28.K28Q018.datum185.translatedRoot
  t2 := Elkies28.K28Q018.datum186.translatedRoot
  exponent := Elkies28.K28Q018.datum184.exponent
  root0 := Elkies28.K28Q018.datum184.root
  root1 := Elkies28.K28Q018.datum185.root
  root2 := Elkies28.K28Q018.datum186.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137793)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24801, by decide⟩ ⟨24802, by decide⟩ ⟨24803, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137793) = [(24801, 2), (24802, 2), (24803, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum184 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum185 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum186 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q018.datum184 (mem124 Elkies28.K28Q018.datum184 hm0) ⟨24801, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum185 (mem124 Elkies28.K28Q018.datum185 hm1) ⟨24802, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum186 (mem124 Elkies28.K28Q018.datum186 hm2) ⟨24803, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137793

namespace Row137794
local instance : Fact (Nat.Prime 284561) := ⟨Elkies28.K28Q018.datum189.prime⟩
noncomputable def split : SplitData 284561 where
  t0 := Elkies28.K28Q018.datum189.translatedRoot
  t1 := Elkies28.K28Q018.datum190.translatedRoot
  t2 := Elkies28.K28Q018.datum191.translatedRoot
  exponent := Elkies28.K28Q018.datum189.exponent
  root0 := Elkies28.K28Q018.datum189.root
  root1 := Elkies28.K28Q018.datum190.root
  root2 := Elkies28.K28Q018.datum191.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137794)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24806, by decide⟩ ⟨24807, by decide⟩ ⟨24808, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137794) = [(24806, 2), (24807, 2), (24808, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum189 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum190 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum191 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q018.datum189 (mem124 Elkies28.K28Q018.datum189 hm0) ⟨24806, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum190 (mem124 Elkies28.K28Q018.datum190 hm1) ⟨24807, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum191 (mem124 Elkies28.K28Q018.datum191 hm2) ⟨24808, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137794

namespace Row137795
local instance : Fact (Nat.Prime 284587) := ⟨Elkies28.K28Q018.datum193.prime⟩
noncomputable def split : SplitData 284587 where
  t0 := Elkies28.K28Q018.datum193.translatedRoot
  t1 := Elkies28.K28Q018.datum194.translatedRoot
  t2 := Elkies28.K28Q018.datum195.translatedRoot
  exponent := Elkies28.K28Q018.datum193.exponent
  root0 := Elkies28.K28Q018.datum193.root
  root1 := Elkies28.K28Q018.datum194.root
  root2 := Elkies28.K28Q018.datum195.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137795)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24810, by decide⟩ ⟨24811, by decide⟩ ⟨24812, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137795) = [(24810, 2), (24811, 2), (24812, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum193 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum194 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum195 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q018.datum193 (mem124 Elkies28.K28Q018.datum193 hm0) ⟨24810, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum194 (mem124 Elkies28.K28Q018.datum194 hm1) ⟨24811, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum195 (mem124 Elkies28.K28Q018.datum195 hm2) ⟨24812, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137795

namespace Row137796
local instance : Fact (Nat.Prime 284701) := ⟨Elkies28.K28Q018.datum200.prime⟩
noncomputable def split : SplitData 284701 where
  t0 := Elkies28.K28Q018.datum200.translatedRoot
  t1 := Elkies28.K28Q018.datum201.translatedRoot
  t2 := Elkies28.K28Q018.datum202.translatedRoot
  exponent := Elkies28.K28Q018.datum200.exponent
  root0 := Elkies28.K28Q018.datum200.root
  root1 := Elkies28.K28Q018.datum201.root
  root2 := Elkies28.K28Q018.datum202.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137796)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24817, by decide⟩ ⟨24818, by decide⟩ ⟨24819, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137796) = [(24817, 2), (24818, 2), (24819, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum200 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum201 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum202 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q018.datum200 (mem124 Elkies28.K28Q018.datum200 hm0) ⟨24817, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum201 (mem124 Elkies28.K28Q018.datum201 hm1) ⟨24818, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum202 (mem124 Elkies28.K28Q018.datum202 hm2) ⟨24819, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137796

namespace Row137797
local instance : Fact (Nat.Prime 284707) := ⟨Elkies28.K28Q018.datum203.prime⟩
noncomputable def split : SplitData 284707 where
  t0 := Elkies28.K28Q018.datum203.translatedRoot
  t1 := Elkies28.K28Q018.datum204.translatedRoot
  t2 := Elkies28.K28Q018.datum205.translatedRoot
  exponent := Elkies28.K28Q018.datum203.exponent
  root0 := Elkies28.K28Q018.datum203.root
  root1 := Elkies28.K28Q018.datum204.root
  root2 := Elkies28.K28Q018.datum205.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137797)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24820, by decide⟩ ⟨24821, by decide⟩ ⟨24822, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137797) = [(24820, 2), (24821, 2), (24822, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum203 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum204 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum205 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q018.datum203 (mem124 Elkies28.K28Q018.datum203 hm0) ⟨24820, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum204 (mem124 Elkies28.K28Q018.datum204 hm1) ⟨24821, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum205 (mem124 Elkies28.K28Q018.datum205 hm2) ⟨24822, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137797

namespace Row137798
local instance : Fact (Nat.Prime 284777) := ⟨Elkies28.K28Q018.datum213.prime⟩
noncomputable def split : SplitData 284777 where
  t0 := Elkies28.K28Q018.datum213.translatedRoot
  t1 := Elkies28.K28Q018.datum214.translatedRoot
  t2 := Elkies28.K28Q018.datum215.translatedRoot
  exponent := Elkies28.K28Q018.datum213.exponent
  root0 := Elkies28.K28Q018.datum213.root
  root1 := Elkies28.K28Q018.datum214.root
  root2 := Elkies28.K28Q018.datum215.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137798)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24830, by decide⟩ ⟨24831, by decide⟩ ⟨24832, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137798) = [(24830, 2), (24831, 2), (24832, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum213 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum214 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum215 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q018.datum213 (mem124 Elkies28.K28Q018.datum213 hm0) ⟨24830, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum214 (mem124 Elkies28.K28Q018.datum214 hm1) ⟨24831, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum215 (mem124 Elkies28.K28Q018.datum215 hm2) ⟨24832, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137798

namespace Row137799
local instance : Fact (Nat.Prime 284783) := ⟨Elkies28.K28Q018.datum216.prime⟩
noncomputable def split : SplitData 284783 where
  t0 := Elkies28.K28Q018.datum216.translatedRoot
  t1 := Elkies28.K28Q018.datum217.translatedRoot
  t2 := Elkies28.K28Q018.datum218.translatedRoot
  exponent := Elkies28.K28Q018.datum216.exponent
  root0 := Elkies28.K28Q018.datum216.root
  root1 := Elkies28.K28Q018.datum217.root
  root2 := Elkies28.K28Q018.datum218.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137799)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24833, by decide⟩ ⟨24834, by decide⟩ ⟨24835, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137799) = [(24833, 2), (24834, 2), (24835, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum216 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum217 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum218 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q018.datum216 (mem124 Elkies28.K28Q018.datum216 hm0) ⟨24833, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum217 (mem124 Elkies28.K28Q018.datum217 hm1) ⟨24834, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum218 (mem124 Elkies28.K28Q018.datum218 hm2) ⟨24835, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137799

namespace Row137800
local instance : Fact (Nat.Prime 284833) := ⟨Elkies28.K28Q018.datum222.prime⟩
noncomputable def split : SplitData 284833 where
  t0 := Elkies28.K28Q018.datum222.translatedRoot
  t1 := Elkies28.K28Q018.datum223.translatedRoot
  t2 := Elkies28.K28Q018.datum224.translatedRoot
  exponent := Elkies28.K28Q018.datum222.exponent
  root0 := Elkies28.K28Q018.datum222.root
  root1 := Elkies28.K28Q018.datum223.root
  root2 := Elkies28.K28Q018.datum224.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137800)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24839, by decide⟩ ⟨24840, by decide⟩ ⟨24841, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137800) = [(24839, 2), (24840, 2), (24841, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum222 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum223 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum224 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q018.datum222 (mem124 Elkies28.K28Q018.datum222 hm0) ⟨24839, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum223 (mem124 Elkies28.K28Q018.datum223 hm1) ⟨24840, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum224 (mem124 Elkies28.K28Q018.datum224 hm2) ⟨24841, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137800

namespace Row137801
local instance : Fact (Nat.Prime 285151) := ⟨Elkies28.K28Q018.datum241.prime⟩
noncomputable def split : SplitData 285151 where
  t0 := Elkies28.K28Q018.datum241.translatedRoot
  t1 := Elkies28.K28Q018.datum242.translatedRoot
  t2 := Elkies28.K28Q018.datum243.translatedRoot
  exponent := Elkies28.K28Q018.datum241.exponent
  root0 := Elkies28.K28Q018.datum241.root
  root1 := Elkies28.K28Q018.datum242.root
  root2 := Elkies28.K28Q018.datum243.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137801)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24858, by decide⟩ ⟨24859, by decide⟩ ⟨24860, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137801) = [(24858, 2), (24859, 2), (24860, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum241 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum242 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum243 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q018.datum241 (mem124 Elkies28.K28Q018.datum241 hm0) ⟨24858, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum242 (mem124 Elkies28.K28Q018.datum242 hm1) ⟨24859, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum243 (mem124 Elkies28.K28Q018.datum243 hm2) ⟨24860, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137801

namespace Row137802
local instance : Fact (Nat.Prime 285191) := ⟨Elkies28.K28Q018.datum245.prime⟩
noncomputable def split : SplitData 285191 where
  t0 := Elkies28.K28Q018.datum245.translatedRoot
  t1 := Elkies28.K28Q018.datum246.translatedRoot
  t2 := Elkies28.K28Q018.datum247.translatedRoot
  exponent := Elkies28.K28Q018.datum245.exponent
  root0 := Elkies28.K28Q018.datum245.root
  root1 := Elkies28.K28Q018.datum246.root
  root2 := Elkies28.K28Q018.datum247.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137802)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24862, by decide⟩ ⟨24863, by decide⟩ ⟨24864, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137802) = [(24862, 2), (24863, 2), (24864, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum245 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum246 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum247 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q018.datum245 (mem124 Elkies28.K28Q018.datum245 hm0) ⟨24862, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum246 (mem124 Elkies28.K28Q018.datum246 hm1) ⟨24863, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum247 (mem124 Elkies28.K28Q018.datum247 hm2) ⟨24864, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137802

namespace Row137803
local instance : Fact (Nat.Prime 285283) := ⟨Elkies28.K28Q018.datum252.prime⟩
noncomputable def split : SplitData 285283 where
  t0 := Elkies28.K28Q018.datum252.translatedRoot
  t1 := Elkies28.K28Q018.datum253.translatedRoot
  t2 := Elkies28.K28Q018.datum254.translatedRoot
  exponent := Elkies28.K28Q018.datum252.exponent
  root0 := Elkies28.K28Q018.datum252.root
  root1 := Elkies28.K28Q018.datum253.root
  root2 := Elkies28.K28Q018.datum254.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137803)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24869, by decide⟩ ⟨24870, by decide⟩ ⟨24871, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137803) = [(24869, 2), (24870, 2), (24871, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum252 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum253 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum254 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q018.datum252 (mem124 Elkies28.K28Q018.datum252 hm0) ⟨24869, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum253 (mem124 Elkies28.K28Q018.datum253 hm1) ⟨24870, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum254 (mem124 Elkies28.K28Q018.datum254 hm2) ⟨24871, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137803

namespace Row137804
local instance : Fact (Nat.Prime 285457) := ⟨Elkies28.K28Q018.datum262.prime⟩
noncomputable def split : SplitData 285457 where
  t0 := Elkies28.K28Q018.datum262.translatedRoot
  t1 := Elkies28.K28Q018.datum263.translatedRoot
  t2 := Elkies28.K28Q018.datum264.translatedRoot
  exponent := Elkies28.K28Q018.datum262.exponent
  root0 := Elkies28.K28Q018.datum262.root
  root1 := Elkies28.K28Q018.datum263.root
  root2 := Elkies28.K28Q018.datum264.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137804)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24879, by decide⟩ ⟨24880, by decide⟩ ⟨24881, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137804) = [(24879, 2), (24880, 2), (24881, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum262 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum263 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum264 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q018.datum262 (mem124 Elkies28.K28Q018.datum262 hm0) ⟨24879, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum263 (mem124 Elkies28.K28Q018.datum263 hm1) ⟨24880, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum264 (mem124 Elkies28.K28Q018.datum264 hm2) ⟨24881, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137804

namespace Row137805
local instance : Fact (Nat.Prime 285497) := ⟨Elkies28.K28Q018.datum267.prime⟩
noncomputable def split : SplitData 285497 where
  t0 := Elkies28.K28Q018.datum267.translatedRoot
  t1 := Elkies28.K28Q018.datum268.translatedRoot
  t2 := Elkies28.K28Q018.datum269.translatedRoot
  exponent := Elkies28.K28Q018.datum267.exponent
  root0 := Elkies28.K28Q018.datum267.root
  root1 := Elkies28.K28Q018.datum268.root
  root2 := Elkies28.K28Q018.datum269.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137805)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24884, by decide⟩ ⟨24885, by decide⟩ ⟨24886, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137805) = [(24884, 2), (24885, 2), (24886, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum267 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum268 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum269 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q018.datum267 (mem124 Elkies28.K28Q018.datum267 hm0) ⟨24884, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum268 (mem124 Elkies28.K28Q018.datum268 hm1) ⟨24885, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum269 (mem124 Elkies28.K28Q018.datum269 hm2) ⟨24886, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137805

namespace Row137806
local instance : Fact (Nat.Prime 285611) := ⟨Elkies28.K28Q018.datum275.prime⟩
noncomputable def split : SplitData 285611 where
  t0 := Elkies28.K28Q018.datum275.translatedRoot
  t1 := Elkies28.K28Q018.datum276.translatedRoot
  t2 := Elkies28.K28Q018.datum277.translatedRoot
  exponent := Elkies28.K28Q018.datum275.exponent
  root0 := Elkies28.K28Q018.datum275.root
  root1 := Elkies28.K28Q018.datum276.root
  root2 := Elkies28.K28Q018.datum277.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137806)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24892, by decide⟩ ⟨24893, by decide⟩ ⟨24894, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137806) = [(24892, 2), (24893, 2), (24894, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum275 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum276 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum277 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q018.datum275 (mem124 Elkies28.K28Q018.datum275 hm0) ⟨24892, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum276 (mem124 Elkies28.K28Q018.datum276 hm1) ⟨24893, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum277 (mem124 Elkies28.K28Q018.datum277 hm2) ⟨24894, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137806

namespace Row137807
local instance : Fact (Nat.Prime 285631) := ⟨Elkies28.K28Q018.datum280.prime⟩
noncomputable def split : SplitData 285631 where
  t0 := Elkies28.K28Q018.datum280.translatedRoot
  t1 := Elkies28.K28Q018.datum281.translatedRoot
  t2 := Elkies28.K28Q018.datum282.translatedRoot
  exponent := Elkies28.K28Q018.datum280.exponent
  root0 := Elkies28.K28Q018.datum280.root
  root1 := Elkies28.K28Q018.datum281.root
  root2 := Elkies28.K28Q018.datum282.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137807)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24897, by decide⟩ ⟨24898, by decide⟩ ⟨24899, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137807) = [(24897, 2), (24898, 2), (24899, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum280 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum281 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum282 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q018.datum280 (mem124 Elkies28.K28Q018.datum280 hm0) ⟨24897, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum281 (mem124 Elkies28.K28Q018.datum281 hm1) ⟨24898, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum282 (mem124 Elkies28.K28Q018.datum282 hm2) ⟨24899, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137807

namespace Row137808
local instance : Fact (Nat.Prime 285643) := ⟨Elkies28.K28Q018.datum284.prime⟩
noncomputable def split : SplitData 285643 where
  t0 := Elkies28.K28Q018.datum284.translatedRoot
  t1 := Elkies28.K28Q018.datum285.translatedRoot
  t2 := Elkies28.K28Q018.datum286.translatedRoot
  exponent := Elkies28.K28Q018.datum284.exponent
  root0 := Elkies28.K28Q018.datum284.root
  root1 := Elkies28.K28Q018.datum285.root
  root2 := Elkies28.K28Q018.datum286.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137808)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24901, by decide⟩ ⟨24902, by decide⟩ ⟨24903, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137808) = [(24901, 2), (24902, 2), (24903, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum284 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum285 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum286 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q018.datum284 (mem124 Elkies28.K28Q018.datum284 hm0) ⟨24901, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum285 (mem124 Elkies28.K28Q018.datum285 hm1) ⟨24902, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum286 (mem124 Elkies28.K28Q018.datum286 hm2) ⟨24903, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137808

namespace Row137809
local instance : Fact (Nat.Prime 285661) := ⟨Elkies28.K28Q018.datum287.prime⟩
noncomputable def split : SplitData 285661 where
  t0 := Elkies28.K28Q018.datum287.translatedRoot
  t1 := Elkies28.K28Q018.datum288.translatedRoot
  t2 := Elkies28.K28Q018.datum289.translatedRoot
  exponent := Elkies28.K28Q018.datum287.exponent
  root0 := Elkies28.K28Q018.datum287.root
  root1 := Elkies28.K28Q018.datum288.root
  root2 := Elkies28.K28Q018.datum289.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137809)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24904, by decide⟩ ⟨24905, by decide⟩ ⟨24906, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137809) = [(24904, 2), (24905, 2), (24906, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum287 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum288 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum289 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q018.datum287 (mem124 Elkies28.K28Q018.datum287 hm0) ⟨24904, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum288 (mem124 Elkies28.K28Q018.datum288 hm1) ⟨24905, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum289 (mem124 Elkies28.K28Q018.datum289 hm2) ⟨24906, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137809

namespace Row137810
local instance : Fact (Nat.Prime 285697) := ⟨Elkies28.K28Q018.datum291.prime⟩
noncomputable def split : SplitData 285697 where
  t0 := Elkies28.K28Q018.datum291.translatedRoot
  t1 := Elkies28.K28Q018.datum292.translatedRoot
  t2 := Elkies28.K28Q018.datum293.translatedRoot
  exponent := Elkies28.K28Q018.datum291.exponent
  root0 := Elkies28.K28Q018.datum291.root
  root1 := Elkies28.K28Q018.datum292.root
  root2 := Elkies28.K28Q018.datum293.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137810)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24908, by decide⟩ ⟨24909, by decide⟩ ⟨24910, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137810) = [(24908, 2), (24909, 2), (24910, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum291 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum292 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum293 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q018.datum291 (mem124 Elkies28.K28Q018.datum291 hm0) ⟨24908, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum292 (mem124 Elkies28.K28Q018.datum292 hm1) ⟨24909, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum293 (mem124 Elkies28.K28Q018.datum293 hm2) ⟨24910, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137810

namespace Row137811
local instance : Fact (Nat.Prime 285763) := ⟨Elkies28.K28Q018.datum298.prime⟩
noncomputable def split : SplitData 285763 where
  t0 := Elkies28.K28Q018.datum298.translatedRoot
  t1 := Elkies28.K28Q018.datum299.translatedRoot
  t2 := Elkies28.K28Q018.datum300.translatedRoot
  exponent := Elkies28.K28Q018.datum298.exponent
  root0 := Elkies28.K28Q018.datum298.root
  root1 := Elkies28.K28Q018.datum299.root
  root2 := Elkies28.K28Q018.datum300.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137811)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24915, by decide⟩ ⟨24916, by decide⟩ ⟨24917, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137811) = [(24915, 2), (24916, 2), (24917, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum298 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum299 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum300 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q018.datum298 (mem124 Elkies28.K28Q018.datum298 hm0) ⟨24915, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum299 (mem124 Elkies28.K28Q018.datum299 hm1) ⟨24916, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum300 (mem124 Elkies28.K28Q018.datum300 hm2) ⟨24917, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137811

namespace Row137812
local instance : Fact (Nat.Prime 285839) := ⟨Elkies28.K28Q018.datum305.prime⟩
noncomputable def split : SplitData 285839 where
  t0 := Elkies28.K28Q018.datum305.translatedRoot
  t1 := Elkies28.K28Q018.datum306.translatedRoot
  t2 := Elkies28.K28Q018.datum307.translatedRoot
  exponent := Elkies28.K28Q018.datum305.exponent
  root0 := Elkies28.K28Q018.datum305.root
  root1 := Elkies28.K28Q018.datum306.root
  root2 := Elkies28.K28Q018.datum307.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137812)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24922, by decide⟩ ⟨24923, by decide⟩ ⟨24924, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137812) = [(24922, 2), (24923, 2), (24924, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum305 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum306 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum307 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q018.datum305 (mem124 Elkies28.K28Q018.datum305 hm0) ⟨24922, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum306 (mem124 Elkies28.K28Q018.datum306 hm1) ⟨24923, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum307 (mem124 Elkies28.K28Q018.datum307 hm2) ⟨24924, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137812

namespace Row137813
local instance : Fact (Nat.Prime 285977) := ⟨Elkies28.K28Q018.datum309.prime⟩
noncomputable def split : SplitData 285977 where
  t0 := Elkies28.K28Q018.datum309.translatedRoot
  t1 := Elkies28.K28Q018.datum310.translatedRoot
  t2 := Elkies28.K28Q018.datum311.translatedRoot
  exponent := Elkies28.K28Q018.datum309.exponent
  root0 := Elkies28.K28Q018.datum309.root
  root1 := Elkies28.K28Q018.datum310.root
  root2 := Elkies28.K28Q018.datum311.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137813)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24926, by decide⟩ ⟨24927, by decide⟩ ⟨24928, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137813) = [(24926, 2), (24927, 2), (24928, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum309 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum310 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum311 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q018.datum309 (mem124 Elkies28.K28Q018.datum309 hm0) ⟨24926, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum310 (mem124 Elkies28.K28Q018.datum310 hm1) ⟨24927, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum311 (mem124 Elkies28.K28Q018.datum311 hm2) ⟨24928, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137813

namespace Row137814
local instance : Fact (Nat.Prime 285997) := ⟨Elkies28.K28Q018.datum314.prime⟩
noncomputable def split : SplitData 285997 where
  t0 := Elkies28.K28Q018.datum314.translatedRoot
  t1 := Elkies28.K28Q018.datum315.translatedRoot
  t2 := Elkies28.K28Q018.datum316.translatedRoot
  exponent := Elkies28.K28Q018.datum314.exponent
  root0 := Elkies28.K28Q018.datum314.root
  root1 := Elkies28.K28Q018.datum315.root
  root2 := Elkies28.K28Q018.datum316.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137814)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24931, by decide⟩ ⟨24932, by decide⟩ ⟨24933, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137814) = [(24931, 2), (24932, 2), (24933, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum314 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum315 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum316 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q018.datum314 (mem124 Elkies28.K28Q018.datum314 hm0) ⟨24931, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum315 (mem124 Elkies28.K28Q018.datum315 hm1) ⟨24932, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum316 (mem124 Elkies28.K28Q018.datum316 hm2) ⟨24933, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137814

namespace Row137815
local instance : Fact (Nat.Prime 286049) := ⟨Elkies28.K28Q018.datum319.prime⟩
noncomputable def split : SplitData 286049 where
  t0 := Elkies28.K28Q018.datum319.translatedRoot
  t1 := Elkies28.K28Q018.datum320.translatedRoot
  t2 := Elkies28.K28Q018.datum321.translatedRoot
  exponent := Elkies28.K28Q018.datum319.exponent
  root0 := Elkies28.K28Q018.datum319.root
  root1 := Elkies28.K28Q018.datum320.root
  root2 := Elkies28.K28Q018.datum321.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137815)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24936, by decide⟩ ⟨24937, by decide⟩ ⟨24938, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137815) = [(24936, 2), (24937, 2), (24938, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum319 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum320 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum321 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q018.datum319 (mem124 Elkies28.K28Q018.datum319 hm0) ⟨24936, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum320 (mem124 Elkies28.K28Q018.datum320 hm1) ⟨24937, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum321 (mem124 Elkies28.K28Q018.datum321 hm2) ⟨24938, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137815

namespace Row137816
local instance : Fact (Nat.Prime 286063) := ⟨Elkies28.K28Q018.datum322.prime⟩
noncomputable def split : SplitData 286063 where
  t0 := Elkies28.K28Q018.datum322.translatedRoot
  t1 := Elkies28.K28Q018.datum323.translatedRoot
  t2 := Elkies28.K28Q018.datum324.translatedRoot
  exponent := Elkies28.K28Q018.datum322.exponent
  root0 := Elkies28.K28Q018.datum322.root
  root1 := Elkies28.K28Q018.datum323.root
  root2 := Elkies28.K28Q018.datum324.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137816)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24939, by decide⟩ ⟨24940, by decide⟩ ⟨24941, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137816) = [(24939, 2), (24940, 2), (24941, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum322 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum323 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum324 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q018.datum322 (mem124 Elkies28.K28Q018.datum322 hm0) ⟨24939, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum323 (mem124 Elkies28.K28Q018.datum323 hm1) ⟨24940, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum324 (mem124 Elkies28.K28Q018.datum324 hm2) ⟨24941, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137816

namespace Row137817
local instance : Fact (Nat.Prime 286243) := ⟨Elkies28.K28Q018.datum329.prime⟩
noncomputable def split : SplitData 286243 where
  t0 := Elkies28.K28Q018.datum329.translatedRoot
  t1 := Elkies28.K28Q018.datum330.translatedRoot
  t2 := Elkies28.K28Q018.datum331.translatedRoot
  exponent := Elkies28.K28Q018.datum329.exponent
  root0 := Elkies28.K28Q018.datum329.root
  root1 := Elkies28.K28Q018.datum330.root
  root2 := Elkies28.K28Q018.datum331.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137817)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24946, by decide⟩ ⟨24947, by decide⟩ ⟨24948, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137817) = [(24946, 2), (24947, 2), (24948, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum329 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum330 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum331 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q018.datum329 (mem124 Elkies28.K28Q018.datum329 hm0) ⟨24946, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum330 (mem124 Elkies28.K28Q018.datum330 hm1) ⟨24947, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum331 (mem124 Elkies28.K28Q018.datum331 hm2) ⟨24948, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137817

namespace Row137818
local instance : Fact (Nat.Prime 286289) := ⟨Elkies28.K28Q018.datum332.prime⟩
noncomputable def split : SplitData 286289 where
  t0 := Elkies28.K28Q018.datum332.translatedRoot
  t1 := Elkies28.K28Q018.datum333.translatedRoot
  t2 := Elkies28.K28Q018.datum334.translatedRoot
  exponent := Elkies28.K28Q018.datum332.exponent
  root0 := Elkies28.K28Q018.datum332.root
  root1 := Elkies28.K28Q018.datum333.root
  root2 := Elkies28.K28Q018.datum334.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137818)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24949, by decide⟩ ⟨24950, by decide⟩ ⟨24951, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137818) = [(24949, 2), (24950, 2), (24951, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum332 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum333 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum334 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q018.datum332 (mem124 Elkies28.K28Q018.datum332 hm0) ⟨24949, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum333 (mem124 Elkies28.K28Q018.datum333 hm1) ⟨24950, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum334 (mem124 Elkies28.K28Q018.datum334 hm2) ⟨24951, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137818

namespace Row137819
local instance : Fact (Nat.Prime 286421) := ⟨Elkies28.K28Q018.datum342.prime⟩
noncomputable def split : SplitData 286421 where
  t0 := Elkies28.K28Q018.datum342.translatedRoot
  t1 := Elkies28.K28Q018.datum343.translatedRoot
  t2 := Elkies28.K28Q018.datum344.translatedRoot
  exponent := Elkies28.K28Q018.datum342.exponent
  root0 := Elkies28.K28Q018.datum342.root
  root1 := Elkies28.K28Q018.datum343.root
  root2 := Elkies28.K28Q018.datum344.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137819)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24959, by decide⟩ ⟨24960, by decide⟩ ⟨24961, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137819) = [(24959, 2), (24960, 2), (24961, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum342 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum343 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum344 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q018.datum342 (mem124 Elkies28.K28Q018.datum342 hm0) ⟨24959, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum343 (mem124 Elkies28.K28Q018.datum343 hm1) ⟨24960, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum344 (mem124 Elkies28.K28Q018.datum344 hm2) ⟨24961, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137819

namespace Row137820
local instance : Fact (Nat.Prime 286427) := ⟨Elkies28.K28Q018.datum345.prime⟩
noncomputable def split : SplitData 286427 where
  t0 := Elkies28.K28Q018.datum345.translatedRoot
  t1 := Elkies28.K28Q018.datum346.translatedRoot
  t2 := Elkies28.K28Q018.datum347.translatedRoot
  exponent := Elkies28.K28Q018.datum345.exponent
  root0 := Elkies28.K28Q018.datum345.root
  root1 := Elkies28.K28Q018.datum346.root
  root2 := Elkies28.K28Q018.datum347.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137820)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24962, by decide⟩ ⟨24963, by decide⟩ ⟨24964, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137820) = [(24962, 2), (24963, 2), (24964, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum345 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum346 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum347 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q018.datum345 (mem124 Elkies28.K28Q018.datum345 hm0) ⟨24962, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum346 (mem124 Elkies28.K28Q018.datum346 hm1) ⟨24963, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum347 (mem124 Elkies28.K28Q018.datum347 hm2) ⟨24964, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137820

namespace Row137821
local instance : Fact (Nat.Prime 286493) := ⟨Elkies28.K28Q018.datum351.prime⟩
noncomputable def split : SplitData 286493 where
  t0 := Elkies28.K28Q018.datum351.translatedRoot
  t1 := Elkies28.K28Q018.datum352.translatedRoot
  t2 := Elkies28.K28Q018.datum353.translatedRoot
  exponent := Elkies28.K28Q018.datum351.exponent
  root0 := Elkies28.K28Q018.datum351.root
  root1 := Elkies28.K28Q018.datum352.root
  root2 := Elkies28.K28Q018.datum353.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137821)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24968, by decide⟩ ⟨24969, by decide⟩ ⟨24970, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137821) = [(24968, 2), (24969, 2), (24970, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum351 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum352 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum353 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q018.datum351 (mem124 Elkies28.K28Q018.datum351 hm0) ⟨24968, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum352 (mem124 Elkies28.K28Q018.datum352 hm1) ⟨24969, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum353 (mem124 Elkies28.K28Q018.datum353 hm2) ⟨24970, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137821

namespace Row137822
local instance : Fact (Nat.Prime 286619) := ⟨Elkies28.K28Q018.datum362.prime⟩
noncomputable def split : SplitData 286619 where
  t0 := Elkies28.K28Q018.datum362.translatedRoot
  t1 := Elkies28.K28Q018.datum363.translatedRoot
  t2 := Elkies28.K28Q018.datum364.translatedRoot
  exponent := Elkies28.K28Q018.datum362.exponent
  root0 := Elkies28.K28Q018.datum362.root
  root1 := Elkies28.K28Q018.datum363.root
  root2 := Elkies28.K28Q018.datum364.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137822)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24979, by decide⟩ ⟨24980, by decide⟩ ⟨24981, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137822) = [(24979, 2), (24980, 2), (24981, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum362 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum363 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum364 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q018.datum362 (mem124 Elkies28.K28Q018.datum362 hm0) ⟨24979, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum363 (mem124 Elkies28.K28Q018.datum363 hm1) ⟨24980, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum364 (mem124 Elkies28.K28Q018.datum364 hm2) ⟨24981, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137822

namespace Row137823
local instance : Fact (Nat.Prime 286673) := ⟨Elkies28.K28Q018.datum367.prime⟩
noncomputable def split : SplitData 286673 where
  t0 := Elkies28.K28Q018.datum367.translatedRoot
  t1 := Elkies28.K28Q018.datum368.translatedRoot
  t2 := Elkies28.K28Q018.datum369.translatedRoot
  exponent := Elkies28.K28Q018.datum367.exponent
  root0 := Elkies28.K28Q018.datum367.root
  root1 := Elkies28.K28Q018.datum368.root
  root2 := Elkies28.K28Q018.datum369.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137823)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24984, by decide⟩ ⟨24985, by decide⟩ ⟨24986, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137823) = [(24984, 2), (24985, 2), (24986, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum367 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum368 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum369 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q018.datum367 (mem124 Elkies28.K28Q018.datum367 hm0) ⟨24984, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum368 (mem124 Elkies28.K28Q018.datum368 hm1) ⟨24985, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum369 (mem124 Elkies28.K28Q018.datum369 hm2) ⟨24986, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137823

namespace Row137824
local instance : Fact (Nat.Prime 286697) := ⟨Elkies28.K28Q018.datum371.prime⟩
noncomputable def split : SplitData 286697 where
  t0 := Elkies28.K28Q018.datum371.translatedRoot
  t1 := Elkies28.K28Q018.datum372.translatedRoot
  t2 := Elkies28.K28Q018.datum373.translatedRoot
  exponent := Elkies28.K28Q018.datum371.exponent
  root0 := Elkies28.K28Q018.datum371.root
  root1 := Elkies28.K28Q018.datum372.root
  root2 := Elkies28.K28Q018.datum373.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137824)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24988, by decide⟩ ⟨24989, by decide⟩ ⟨24990, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137824) = [(24988, 2), (24989, 2), (24990, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum371 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum372 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum373 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q018.datum371 (mem124 Elkies28.K28Q018.datum371 hm0) ⟨24988, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum372 (mem124 Elkies28.K28Q018.datum372 hm1) ⟨24989, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum373 (mem124 Elkies28.K28Q018.datum373 hm2) ⟨24990, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137824

namespace Row137825
local instance : Fact (Nat.Prime 286733) := ⟨Elkies28.K28Q018.datum375.prime⟩
noncomputable def split : SplitData 286733 where
  t0 := Elkies28.K28Q018.datum375.translatedRoot
  t1 := Elkies28.K28Q018.datum376.translatedRoot
  t2 := Elkies28.K28Q018.datum377.translatedRoot
  exponent := Elkies28.K28Q018.datum375.exponent
  root0 := Elkies28.K28Q018.datum375.root
  root1 := Elkies28.K28Q018.datum376.root
  root2 := Elkies28.K28Q018.datum377.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137825)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24992, by decide⟩ ⟨24993, by decide⟩ ⟨24994, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137825) = [(24992, 2), (24993, 2), (24994, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum375 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum376 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum377 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q018.datum375 (mem124 Elkies28.K28Q018.datum375 hm0) ⟨24992, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum376 (mem124 Elkies28.K28Q018.datum376 hm1) ⟨24993, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum377 (mem124 Elkies28.K28Q018.datum377 hm2) ⟨24994, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137825

namespace Row137826
local instance : Fact (Nat.Prime 286789) := ⟨Elkies28.K28Q018.datum381.prime⟩
noncomputable def split : SplitData 286789 where
  t0 := Elkies28.K28Q018.datum381.translatedRoot
  t1 := Elkies28.K28Q018.datum382.translatedRoot
  t2 := Elkies28.K28Q018.datum383.translatedRoot
  exponent := Elkies28.K28Q018.datum381.exponent
  root0 := Elkies28.K28Q018.datum381.root
  root1 := Elkies28.K28Q018.datum382.root
  root2 := Elkies28.K28Q018.datum383.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137826)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨24998, by decide⟩ ⟨24999, by decide⟩ ⟨25000, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137826) = [(24998, 2), (24999, 2), (25000, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum381 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum382 ∈ Elkies28.K28C124.rawData := by simp [Elkies28.K28C124.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum383 ∈ Elkies28.K28C125.rawData := by simp [Elkies28.K28C125.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q018.datum381 (mem124 Elkies28.K28Q018.datum381 hm0) ⟨24998, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum382 (mem124 Elkies28.K28Q018.datum382 hm1) ⟨24999, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum383 (mem125 Elkies28.K28Q018.datum383 hm2) ⟨25000, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137826

namespace Row137827
local instance : Fact (Nat.Prime 287057) := ⟨Elkies28.K28Q018.datum390.prime⟩
noncomputable def split : SplitData 287057 where
  t0 := Elkies28.K28Q018.datum390.translatedRoot
  t1 := Elkies28.K28Q018.datum391.translatedRoot
  t2 := Elkies28.K28Q018.datum392.translatedRoot
  exponent := Elkies28.K28Q018.datum390.exponent
  root0 := Elkies28.K28Q018.datum390.root
  root1 := Elkies28.K28Q018.datum391.root
  root2 := Elkies28.K28Q018.datum392.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137827)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25007, by decide⟩ ⟨25008, by decide⟩ ⟨25009, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137827) = [(25007, 2), (25008, 2), (25009, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum390 ∈ Elkies28.K28C125.rawData := by simp [Elkies28.K28C125.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum391 ∈ Elkies28.K28C125.rawData := by simp [Elkies28.K28C125.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum392 ∈ Elkies28.K28C125.rawData := by simp [Elkies28.K28C125.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q018.datum390 (mem125 Elkies28.K28Q018.datum390 hm0) ⟨25007, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum391 (mem125 Elkies28.K28Q018.datum391 hm1) ⟨25008, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum392 (mem125 Elkies28.K28Q018.datum392 hm2) ⟨25009, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137827

namespace Row137828
local instance : Fact (Nat.Prime 287087) := ⟨Elkies28.K28Q018.datum394.prime⟩
noncomputable def split : SplitData 287087 where
  t0 := Elkies28.K28Q018.datum394.translatedRoot
  t1 := Elkies28.K28Q018.datum395.translatedRoot
  t2 := Elkies28.K28Q018.datum396.translatedRoot
  exponent := Elkies28.K28Q018.datum394.exponent
  root0 := Elkies28.K28Q018.datum394.root
  root1 := Elkies28.K28Q018.datum395.root
  root2 := Elkies28.K28Q018.datum396.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137828)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25011, by decide⟩ ⟨25012, by decide⟩ ⟨25013, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137828) = [(25011, 2), (25012, 2), (25013, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum394 ∈ Elkies28.K28C125.rawData := by simp [Elkies28.K28C125.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum395 ∈ Elkies28.K28C125.rawData := by simp [Elkies28.K28C125.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum396 ∈ Elkies28.K28C125.rawData := by simp [Elkies28.K28C125.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q018.datum394 (mem125 Elkies28.K28Q018.datum394 hm0) ⟨25011, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum395 (mem125 Elkies28.K28Q018.datum395 hm1) ⟨25012, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum396 (mem125 Elkies28.K28Q018.datum396 hm2) ⟨25013, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137828

namespace Row137829
local instance : Fact (Nat.Prime 287099) := ⟨Elkies28.K28Q018.datum398.prime⟩
noncomputable def split : SplitData 287099 where
  t0 := Elkies28.K28Q018.datum398.translatedRoot
  t1 := Elkies28.K28Q018.datum399.translatedRoot
  t2 := Elkies28.K28Q019.datum000.translatedRoot
  exponent := Elkies28.K28Q018.datum398.exponent
  root0 := Elkies28.K28Q018.datum398.root
  root1 := Elkies28.K28Q018.datum399.root
  root2 := Elkies28.K28Q019.datum000.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137829)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25015, by decide⟩ ⟨25016, by decide⟩ ⟨25017, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137829) = [(25015, 2), (25016, 2), (25017, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum398 ∈ Elkies28.K28C125.rawData := by simp [Elkies28.K28C125.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum399 ∈ Elkies28.K28C125.rawData := by simp [Elkies28.K28C125.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum000 ∈ Elkies28.K28C125.rawData := by simp [Elkies28.K28C125.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q018.datum398 (mem125 Elkies28.K28Q018.datum398 hm0) ⟨25015, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q018.datum399 (mem125 Elkies28.K28Q018.datum399 hm1) ⟨25016, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum000 (mem125 Elkies28.K28Q019.datum000 hm2) ⟨25017, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137829

namespace Row137830
local instance : Fact (Nat.Prime 287191) := ⟨Elkies28.K28Q019.datum006.prime⟩
noncomputable def split : SplitData 287191 where
  t0 := Elkies28.K28Q019.datum006.translatedRoot
  t1 := Elkies28.K28Q019.datum007.translatedRoot
  t2 := Elkies28.K28Q019.datum008.translatedRoot
  exponent := Elkies28.K28Q019.datum006.exponent
  root0 := Elkies28.K28Q019.datum006.root
  root1 := Elkies28.K28Q019.datum007.root
  root2 := Elkies28.K28Q019.datum008.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137830)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25023, by decide⟩ ⟨25024, by decide⟩ ⟨25025, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137830) = [(25023, 2), (25024, 2), (25025, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum006 ∈ Elkies28.K28C125.rawData := by simp [Elkies28.K28C125.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum007 ∈ Elkies28.K28C125.rawData := by simp [Elkies28.K28C125.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum008 ∈ Elkies28.K28C125.rawData := by simp [Elkies28.K28C125.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q019.datum006 (mem125 Elkies28.K28Q019.datum006 hm0) ⟨25023, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum007 (mem125 Elkies28.K28Q019.datum007 hm1) ⟨25024, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum008 (mem125 Elkies28.K28Q019.datum008 hm2) ⟨25025, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137830

namespace Row137831
local instance : Fact (Nat.Prime 287257) := ⟨Elkies28.K28Q019.datum012.prime⟩
noncomputable def split : SplitData 287257 where
  t0 := Elkies28.K28Q019.datum012.translatedRoot
  t1 := Elkies28.K28Q019.datum013.translatedRoot
  t2 := Elkies28.K28Q019.datum014.translatedRoot
  exponent := Elkies28.K28Q019.datum012.exponent
  root0 := Elkies28.K28Q019.datum012.root
  root1 := Elkies28.K28Q019.datum013.root
  root2 := Elkies28.K28Q019.datum014.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137831)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25029, by decide⟩ ⟨25030, by decide⟩ ⟨25031, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137831) = [(25029, 2), (25030, 2), (25031, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum012 ∈ Elkies28.K28C125.rawData := by simp [Elkies28.K28C125.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum013 ∈ Elkies28.K28C125.rawData := by simp [Elkies28.K28C125.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum014 ∈ Elkies28.K28C125.rawData := by simp [Elkies28.K28C125.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q019.datum012 (mem125 Elkies28.K28Q019.datum012 hm0) ⟨25029, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum013 (mem125 Elkies28.K28Q019.datum013 hm1) ⟨25030, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum014 (mem125 Elkies28.K28Q019.datum014 hm2) ⟨25031, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137831

namespace Row137832
local instance : Fact (Nat.Prime 287269) := ⟨Elkies28.K28Q019.datum015.prime⟩
noncomputable def split : SplitData 287269 where
  t0 := Elkies28.K28Q019.datum015.translatedRoot
  t1 := Elkies28.K28Q019.datum016.translatedRoot
  t2 := Elkies28.K28Q019.datum017.translatedRoot
  exponent := Elkies28.K28Q019.datum015.exponent
  root0 := Elkies28.K28Q019.datum015.root
  root1 := Elkies28.K28Q019.datum016.root
  root2 := Elkies28.K28Q019.datum017.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137832)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25032, by decide⟩ ⟨25033, by decide⟩ ⟨25034, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137832) = [(25032, 2), (25033, 2), (25034, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum015 ∈ Elkies28.K28C125.rawData := by simp [Elkies28.K28C125.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum016 ∈ Elkies28.K28C125.rawData := by simp [Elkies28.K28C125.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum017 ∈ Elkies28.K28C125.rawData := by simp [Elkies28.K28C125.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q019.datum015 (mem125 Elkies28.K28Q019.datum015 hm0) ⟨25032, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum016 (mem125 Elkies28.K28Q019.datum016 hm1) ⟨25033, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum017 (mem125 Elkies28.K28Q019.datum017 hm2) ⟨25034, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137832

namespace Row137833
local instance : Fact (Nat.Prime 287291) := ⟨Elkies28.K28Q019.datum019.prime⟩
noncomputable def split : SplitData 287291 where
  t0 := Elkies28.K28Q019.datum019.translatedRoot
  t1 := Elkies28.K28Q019.datum020.translatedRoot
  t2 := Elkies28.K28Q019.datum021.translatedRoot
  exponent := Elkies28.K28Q019.datum019.exponent
  root0 := Elkies28.K28Q019.datum019.root
  root1 := Elkies28.K28Q019.datum020.root
  root2 := Elkies28.K28Q019.datum021.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137833)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25036, by decide⟩ ⟨25037, by decide⟩ ⟨25038, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137833) = [(25036, 2), (25037, 2), (25038, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum019 ∈ Elkies28.K28C125.rawData := by simp [Elkies28.K28C125.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum020 ∈ Elkies28.K28C125.rawData := by simp [Elkies28.K28C125.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum021 ∈ Elkies28.K28C125.rawData := by simp [Elkies28.K28C125.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q019.datum019 (mem125 Elkies28.K28Q019.datum019 hm0) ⟨25036, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum020 (mem125 Elkies28.K28Q019.datum020 hm1) ⟨25037, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum021 (mem125 Elkies28.K28Q019.datum021 hm2) ⟨25038, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137833

namespace Row137834
local instance : Fact (Nat.Prime 287387) := ⟨Elkies28.K28Q019.datum027.prime⟩
noncomputable def split : SplitData 287387 where
  t0 := Elkies28.K28Q019.datum027.translatedRoot
  t1 := Elkies28.K28Q019.datum028.translatedRoot
  t2 := Elkies28.K28Q019.datum029.translatedRoot
  exponent := Elkies28.K28Q019.datum027.exponent
  root0 := Elkies28.K28Q019.datum027.root
  root1 := Elkies28.K28Q019.datum028.root
  root2 := Elkies28.K28Q019.datum029.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137834)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25044, by decide⟩ ⟨25045, by decide⟩ ⟨25046, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137834) = [(25044, 2), (25045, 2), (25046, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum027 ∈ Elkies28.K28C125.rawData := by simp [Elkies28.K28C125.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum028 ∈ Elkies28.K28C125.rawData := by simp [Elkies28.K28C125.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum029 ∈ Elkies28.K28C125.rawData := by simp [Elkies28.K28C125.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q019.datum027 (mem125 Elkies28.K28Q019.datum027 hm0) ⟨25044, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum028 (mem125 Elkies28.K28Q019.datum028 hm1) ⟨25045, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum029 (mem125 Elkies28.K28Q019.datum029 hm2) ⟨25046, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137834

namespace Row137835
local instance : Fact (Nat.Prime 287437) := ⟨Elkies28.K28Q019.datum031.prime⟩
noncomputable def split : SplitData 287437 where
  t0 := Elkies28.K28Q019.datum031.translatedRoot
  t1 := Elkies28.K28Q019.datum032.translatedRoot
  t2 := Elkies28.K28Q019.datum033.translatedRoot
  exponent := Elkies28.K28Q019.datum031.exponent
  root0 := Elkies28.K28Q019.datum031.root
  root1 := Elkies28.K28Q019.datum032.root
  root2 := Elkies28.K28Q019.datum033.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137835)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25048, by decide⟩ ⟨25049, by decide⟩ ⟨25050, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137835) = [(25048, 2), (25049, 2), (25050, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum031 ∈ Elkies28.K28C125.rawData := by simp [Elkies28.K28C125.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum032 ∈ Elkies28.K28C125.rawData := by simp [Elkies28.K28C125.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum033 ∈ Elkies28.K28C125.rawData := by simp [Elkies28.K28C125.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q019.datum031 (mem125 Elkies28.K28Q019.datum031 hm0) ⟨25048, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum032 (mem125 Elkies28.K28Q019.datum032 hm1) ⟨25049, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum033 (mem125 Elkies28.K28Q019.datum033 hm2) ⟨25050, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137835

namespace Row137836
local instance : Fact (Nat.Prime 287629) := ⟨Elkies28.K28Q019.datum039.prime⟩
noncomputable def split : SplitData 287629 where
  t0 := Elkies28.K28Q019.datum039.translatedRoot
  t1 := Elkies28.K28Q019.datum040.translatedRoot
  t2 := Elkies28.K28Q019.datum041.translatedRoot
  exponent := Elkies28.K28Q019.datum039.exponent
  root0 := Elkies28.K28Q019.datum039.root
  root1 := Elkies28.K28Q019.datum040.root
  root2 := Elkies28.K28Q019.datum041.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137836)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25056, by decide⟩ ⟨25057, by decide⟩ ⟨25058, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137836) = [(25056, 2), (25057, 2), (25058, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum039 ∈ Elkies28.K28C125.rawData := by simp [Elkies28.K28C125.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum040 ∈ Elkies28.K28C125.rawData := by simp [Elkies28.K28C125.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum041 ∈ Elkies28.K28C125.rawData := by simp [Elkies28.K28C125.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q019.datum039 (mem125 Elkies28.K28Q019.datum039 hm0) ⟨25056, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum040 (mem125 Elkies28.K28Q019.datum040 hm1) ⟨25057, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum041 (mem125 Elkies28.K28Q019.datum041 hm2) ⟨25058, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137836

namespace Row137837
local instance : Fact (Nat.Prime 287669) := ⟨Elkies28.K28Q019.datum042.prime⟩
noncomputable def split : SplitData 287669 where
  t0 := Elkies28.K28Q019.datum042.translatedRoot
  t1 := Elkies28.K28Q019.datum043.translatedRoot
  t2 := Elkies28.K28Q019.datum044.translatedRoot
  exponent := Elkies28.K28Q019.datum042.exponent
  root0 := Elkies28.K28Q019.datum042.root
  root1 := Elkies28.K28Q019.datum043.root
  root2 := Elkies28.K28Q019.datum044.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137837)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25059, by decide⟩ ⟨25060, by decide⟩ ⟨25061, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137837) = [(25059, 2), (25060, 2), (25061, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum042 ∈ Elkies28.K28C125.rawData := by simp [Elkies28.K28C125.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum043 ∈ Elkies28.K28C125.rawData := by simp [Elkies28.K28C125.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum044 ∈ Elkies28.K28C125.rawData := by simp [Elkies28.K28C125.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q019.datum042 (mem125 Elkies28.K28Q019.datum042 hm0) ⟨25059, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum043 (mem125 Elkies28.K28Q019.datum043 hm1) ⟨25060, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum044 (mem125 Elkies28.K28Q019.datum044 hm2) ⟨25061, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137837

namespace Row137838
local instance : Fact (Nat.Prime 287851) := ⟨Elkies28.K28Q019.datum053.prime⟩
noncomputable def split : SplitData 287851 where
  t0 := Elkies28.K28Q019.datum053.translatedRoot
  t1 := Elkies28.K28Q019.datum054.translatedRoot
  t2 := Elkies28.K28Q019.datum055.translatedRoot
  exponent := Elkies28.K28Q019.datum053.exponent
  root0 := Elkies28.K28Q019.datum053.root
  root1 := Elkies28.K28Q019.datum054.root
  root2 := Elkies28.K28Q019.datum055.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137838)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25070, by decide⟩ ⟨25071, by decide⟩ ⟨25072, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137838) = [(25070, 2), (25071, 2), (25072, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum053 ∈ Elkies28.K28C125.rawData := by simp [Elkies28.K28C125.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum054 ∈ Elkies28.K28C125.rawData := by simp [Elkies28.K28C125.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum055 ∈ Elkies28.K28C125.rawData := by simp [Elkies28.K28C125.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q019.datum053 (mem125 Elkies28.K28Q019.datum053 hm0) ⟨25070, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum054 (mem125 Elkies28.K28Q019.datum054 hm1) ⟨25071, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum055 (mem125 Elkies28.K28Q019.datum055 hm2) ⟨25072, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137838

namespace Row137839
local instance : Fact (Nat.Prime 288109) := ⟨Elkies28.K28Q019.datum066.prime⟩
noncomputable def split : SplitData 288109 where
  t0 := Elkies28.K28Q019.datum066.translatedRoot
  t1 := Elkies28.K28Q019.datum067.translatedRoot
  t2 := Elkies28.K28Q019.datum068.translatedRoot
  exponent := Elkies28.K28Q019.datum066.exponent
  root0 := Elkies28.K28Q019.datum066.root
  root1 := Elkies28.K28Q019.datum067.root
  root2 := Elkies28.K28Q019.datum068.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137839)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25083, by decide⟩ ⟨25084, by decide⟩ ⟨25085, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137839) = [(25083, 2), (25084, 2), (25085, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum066 ∈ Elkies28.K28C125.rawData := by simp [Elkies28.K28C125.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum067 ∈ Elkies28.K28C125.rawData := by simp [Elkies28.K28C125.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum068 ∈ Elkies28.K28C125.rawData := by simp [Elkies28.K28C125.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q019.datum066 (mem125 Elkies28.K28Q019.datum066 hm0) ⟨25083, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum067 (mem125 Elkies28.K28Q019.datum067 hm1) ⟨25084, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum068 (mem125 Elkies28.K28Q019.datum068 hm2) ⟨25085, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137839

namespace Row137840
local instance : Fact (Nat.Prime 288137) := ⟨Elkies28.K28Q019.datum069.prime⟩
noncomputable def split : SplitData 288137 where
  t0 := Elkies28.K28Q019.datum069.translatedRoot
  t1 := Elkies28.K28Q019.datum070.translatedRoot
  t2 := Elkies28.K28Q019.datum071.translatedRoot
  exponent := Elkies28.K28Q019.datum069.exponent
  root0 := Elkies28.K28Q019.datum069.root
  root1 := Elkies28.K28Q019.datum070.root
  root2 := Elkies28.K28Q019.datum071.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137840)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25086, by decide⟩ ⟨25087, by decide⟩ ⟨25088, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137840) = [(25086, 2), (25087, 2), (25088, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum069 ∈ Elkies28.K28C125.rawData := by simp [Elkies28.K28C125.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum070 ∈ Elkies28.K28C125.rawData := by simp [Elkies28.K28C125.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum071 ∈ Elkies28.K28C125.rawData := by simp [Elkies28.K28C125.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q019.datum069 (mem125 Elkies28.K28Q019.datum069 hm0) ⟨25086, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum070 (mem125 Elkies28.K28Q019.datum070 hm1) ⟨25087, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum071 (mem125 Elkies28.K28Q019.datum071 hm2) ⟨25088, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137840

namespace Row137841
local instance : Fact (Nat.Prime 288191) := ⟨Elkies28.K28Q019.datum074.prime⟩
noncomputable def split : SplitData 288191 where
  t0 := Elkies28.K28Q019.datum074.translatedRoot
  t1 := Elkies28.K28Q019.datum075.translatedRoot
  t2 := Elkies28.K28Q019.datum076.translatedRoot
  exponent := Elkies28.K28Q019.datum074.exponent
  root0 := Elkies28.K28Q019.datum074.root
  root1 := Elkies28.K28Q019.datum075.root
  root2 := Elkies28.K28Q019.datum076.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137841)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25091, by decide⟩ ⟨25092, by decide⟩ ⟨25093, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137841) = [(25091, 2), (25092, 2), (25093, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum074 ∈ Elkies28.K28C125.rawData := by simp [Elkies28.K28C125.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum075 ∈ Elkies28.K28C125.rawData := by simp [Elkies28.K28C125.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum076 ∈ Elkies28.K28C125.rawData := by simp [Elkies28.K28C125.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q019.datum074 (mem125 Elkies28.K28Q019.datum074 hm0) ⟨25091, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum075 (mem125 Elkies28.K28Q019.datum075 hm1) ⟨25092, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum076 (mem125 Elkies28.K28Q019.datum076 hm2) ⟨25093, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137841

namespace Row137842
local instance : Fact (Nat.Prime 288257) := ⟨Elkies28.K28Q019.datum081.prime⟩
noncomputable def split : SplitData 288257 where
  t0 := Elkies28.K28Q019.datum081.translatedRoot
  t1 := Elkies28.K28Q019.datum082.translatedRoot
  t2 := Elkies28.K28Q019.datum083.translatedRoot
  exponent := Elkies28.K28Q019.datum081.exponent
  root0 := Elkies28.K28Q019.datum081.root
  root1 := Elkies28.K28Q019.datum082.root
  root2 := Elkies28.K28Q019.datum083.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137842)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25098, by decide⟩ ⟨25099, by decide⟩ ⟨25100, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137842) = [(25098, 2), (25099, 2), (25100, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum081 ∈ Elkies28.K28C125.rawData := by simp [Elkies28.K28C125.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum082 ∈ Elkies28.K28C125.rawData := by simp [Elkies28.K28C125.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum083 ∈ Elkies28.K28C125.rawData := by simp [Elkies28.K28C125.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q019.datum081 (mem125 Elkies28.K28Q019.datum081 hm0) ⟨25098, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum082 (mem125 Elkies28.K28Q019.datum082 hm1) ⟨25099, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum083 (mem125 Elkies28.K28Q019.datum083 hm2) ⟨25100, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137842

namespace Row137843
local instance : Fact (Nat.Prime 288307) := ⟨Elkies28.K28Q019.datum086.prime⟩
noncomputable def split : SplitData 288307 where
  t0 := Elkies28.K28Q019.datum086.translatedRoot
  t1 := Elkies28.K28Q019.datum087.translatedRoot
  t2 := Elkies28.K28Q019.datum088.translatedRoot
  exponent := Elkies28.K28Q019.datum086.exponent
  root0 := Elkies28.K28Q019.datum086.root
  root1 := Elkies28.K28Q019.datum087.root
  root2 := Elkies28.K28Q019.datum088.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137843)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25103, by decide⟩ ⟨25104, by decide⟩ ⟨25105, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137843) = [(25103, 2), (25104, 2), (25105, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum086 ∈ Elkies28.K28C125.rawData := by simp [Elkies28.K28C125.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum087 ∈ Elkies28.K28C125.rawData := by simp [Elkies28.K28C125.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum088 ∈ Elkies28.K28C125.rawData := by simp [Elkies28.K28C125.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q019.datum086 (mem125 Elkies28.K28Q019.datum086 hm0) ⟨25103, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum087 (mem125 Elkies28.K28Q019.datum087 hm1) ⟨25104, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum088 (mem125 Elkies28.K28Q019.datum088 hm2) ⟨25105, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137843

namespace Row137844
local instance : Fact (Nat.Prime 288313) := ⟨Elkies28.K28Q019.datum089.prime⟩
noncomputable def split : SplitData 288313 where
  t0 := Elkies28.K28Q019.datum089.translatedRoot
  t1 := Elkies28.K28Q019.datum090.translatedRoot
  t2 := Elkies28.K28Q019.datum091.translatedRoot
  exponent := Elkies28.K28Q019.datum089.exponent
  root0 := Elkies28.K28Q019.datum089.root
  root1 := Elkies28.K28Q019.datum090.root
  root2 := Elkies28.K28Q019.datum091.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137844)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25106, by decide⟩ ⟨25107, by decide⟩ ⟨25108, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137844) = [(25106, 2), (25107, 2), (25108, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum089 ∈ Elkies28.K28C125.rawData := by simp [Elkies28.K28C125.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum090 ∈ Elkies28.K28C125.rawData := by simp [Elkies28.K28C125.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum091 ∈ Elkies28.K28C125.rawData := by simp [Elkies28.K28C125.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q019.datum089 (mem125 Elkies28.K28Q019.datum089 hm0) ⟨25106, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum090 (mem125 Elkies28.K28Q019.datum090 hm1) ⟨25107, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum091 (mem125 Elkies28.K28Q019.datum091 hm2) ⟨25108, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137844

namespace Row137845
local instance : Fact (Nat.Prime 288349) := ⟨Elkies28.K28Q019.datum092.prime⟩
noncomputable def split : SplitData 288349 where
  t0 := Elkies28.K28Q019.datum092.translatedRoot
  t1 := Elkies28.K28Q019.datum093.translatedRoot
  t2 := Elkies28.K28Q019.datum094.translatedRoot
  exponent := Elkies28.K28Q019.datum092.exponent
  root0 := Elkies28.K28Q019.datum092.root
  root1 := Elkies28.K28Q019.datum093.root
  root2 := Elkies28.K28Q019.datum094.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137845)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25109, by decide⟩ ⟨25110, by decide⟩ ⟨25111, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137845) = [(25109, 2), (25110, 2), (25111, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum092 ∈ Elkies28.K28C125.rawData := by simp [Elkies28.K28C125.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum093 ∈ Elkies28.K28C125.rawData := by simp [Elkies28.K28C125.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum094 ∈ Elkies28.K28C125.rawData := by simp [Elkies28.K28C125.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q019.datum092 (mem125 Elkies28.K28Q019.datum092 hm0) ⟨25109, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum093 (mem125 Elkies28.K28Q019.datum093 hm1) ⟨25110, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum094 (mem125 Elkies28.K28Q019.datum094 hm2) ⟨25111, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137845

namespace Row137846
local instance : Fact (Nat.Prime 288403) := ⟨Elkies28.K28Q019.datum099.prime⟩
noncomputable def split : SplitData 288403 where
  t0 := Elkies28.K28Q019.datum099.translatedRoot
  t1 := Elkies28.K28Q019.datum100.translatedRoot
  t2 := Elkies28.K28Q019.datum101.translatedRoot
  exponent := Elkies28.K28Q019.datum099.exponent
  root0 := Elkies28.K28Q019.datum099.root
  root1 := Elkies28.K28Q019.datum100.root
  root2 := Elkies28.K28Q019.datum101.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137846)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25116, by decide⟩ ⟨25117, by decide⟩ ⟨25118, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137846) = [(25116, 2), (25117, 2), (25118, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum099 ∈ Elkies28.K28C125.rawData := by simp [Elkies28.K28C125.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum100 ∈ Elkies28.K28C125.rawData := by simp [Elkies28.K28C125.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum101 ∈ Elkies28.K28C125.rawData := by simp [Elkies28.K28C125.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q019.datum099 (mem125 Elkies28.K28Q019.datum099 hm0) ⟨25116, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum100 (mem125 Elkies28.K28Q019.datum100 hm1) ⟨25117, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum101 (mem125 Elkies28.K28Q019.datum101 hm2) ⟨25118, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137846

namespace Row137847
local instance : Fact (Nat.Prime 288493) := ⟨Elkies28.K28Q019.datum107.prime⟩
noncomputable def split : SplitData 288493 where
  t0 := Elkies28.K28Q019.datum107.translatedRoot
  t1 := Elkies28.K28Q019.datum108.translatedRoot
  t2 := Elkies28.K28Q019.datum109.translatedRoot
  exponent := Elkies28.K28Q019.datum107.exponent
  root0 := Elkies28.K28Q019.datum107.root
  root1 := Elkies28.K28Q019.datum108.root
  root2 := Elkies28.K28Q019.datum109.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137847)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25124, by decide⟩ ⟨25125, by decide⟩ ⟨25126, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137847) = [(25124, 2), (25125, 2), (25126, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum107 ∈ Elkies28.K28C125.rawData := by simp [Elkies28.K28C125.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum108 ∈ Elkies28.K28C125.rawData := by simp [Elkies28.K28C125.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum109 ∈ Elkies28.K28C125.rawData := by simp [Elkies28.K28C125.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q019.datum107 (mem125 Elkies28.K28Q019.datum107 hm0) ⟨25124, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum108 (mem125 Elkies28.K28Q019.datum108 hm1) ⟨25125, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum109 (mem125 Elkies28.K28Q019.datum109 hm2) ⟨25126, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137847

def part000 : List (Fin 149155) := [rowFin 137748, rowFin 137749, rowFin 137750, rowFin 137751, rowFin 137752, rowFin 137753, rowFin 137754, rowFin 137755, rowFin 137756, rowFin 137757]

def part001 : List (Fin 149155) := [rowFin 137758, rowFin 137759, rowFin 137760, rowFin 137761, rowFin 137762, rowFin 137763, rowFin 137764, rowFin 137765, rowFin 137766, rowFin 137767]

def part002 : List (Fin 149155) := [rowFin 137768, rowFin 137769, rowFin 137770, rowFin 137771, rowFin 137772, rowFin 137773, rowFin 137774, rowFin 137775, rowFin 137776, rowFin 137777]

def part003 : List (Fin 149155) := [rowFin 137778, rowFin 137779, rowFin 137780, rowFin 137781, rowFin 137782, rowFin 137783, rowFin 137784, rowFin 137785, rowFin 137786, rowFin 137787]

def part004 : List (Fin 149155) := [rowFin 137788, rowFin 137789, rowFin 137790, rowFin 137791, rowFin 137792, rowFin 137793, rowFin 137794, rowFin 137795, rowFin 137796, rowFin 137797]

def part005 : List (Fin 149155) := [rowFin 137798, rowFin 137799, rowFin 137800, rowFin 137801, rowFin 137802, rowFin 137803, rowFin 137804, rowFin 137805, rowFin 137806, rowFin 137807]

def part006 : List (Fin 149155) := [rowFin 137808, rowFin 137809, rowFin 137810, rowFin 137811, rowFin 137812, rowFin 137813, rowFin 137814, rowFin 137815, rowFin 137816, rowFin 137817]

def part007 : List (Fin 149155) := [rowFin 137818, rowFin 137819, rowFin 137820, rowFin 137821, rowFin 137822, rowFin 137823, rowFin 137824, rowFin 137825, rowFin 137826, rowFin 137827]

def part008 : List (Fin 149155) := [rowFin 137828, rowFin 137829, rowFin 137830, rowFin 137831, rowFin 137832, rowFin 137833, rowFin 137834, rowFin 137835, rowFin 137836, rowFin 137837]

def part009 : List (Fin 149155) := [rowFin 137838, rowFin 137839, rowFin 137840, rowFin 137841, rowFin 137842, rowFin 137843, rowFin 137844, rowFin 137845, rowFin 137846, rowFin 137847]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137748.done (And.intro Row137749.done (And.intro Row137750.done (And.intro Row137751.done (And.intro Row137752.done (And.intro Row137753.done (And.intro Row137754.done (And.intro Row137755.done (And.intro Row137756.done (Row137757.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137758.done (And.intro Row137759.done (And.intro Row137760.done (And.intro Row137761.done (And.intro Row137762.done (And.intro Row137763.done (And.intro Row137764.done (And.intro Row137765.done (And.intro Row137766.done (Row137767.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137768.done (And.intro Row137769.done (And.intro Row137770.done (And.intro Row137771.done (And.intro Row137772.done (And.intro Row137773.done (And.intro Row137774.done (And.intro Row137775.done (And.intro Row137776.done (Row137777.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137778.done (And.intro Row137779.done (And.intro Row137780.done (And.intro Row137781.done (And.intro Row137782.done (And.intro Row137783.done (And.intro Row137784.done (And.intro Row137785.done (And.intro Row137786.done (Row137787.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137788.done (And.intro Row137789.done (And.intro Row137790.done (And.intro Row137791.done (And.intro Row137792.done (And.intro Row137793.done (And.intro Row137794.done (And.intro Row137795.done (And.intro Row137796.done (Row137797.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137798.done (And.intro Row137799.done (And.intro Row137800.done (And.intro Row137801.done (And.intro Row137802.done (And.intro Row137803.done (And.intro Row137804.done (And.intro Row137805.done (And.intro Row137806.done (Row137807.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137808.done (And.intro Row137809.done (And.intro Row137810.done (And.intro Row137811.done (And.intro Row137812.done (And.intro Row137813.done (And.intro Row137814.done (And.intro Row137815.done (And.intro Row137816.done (Row137817.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137818.done (And.intro Row137819.done (And.intro Row137820.done (And.intro Row137821.done (And.intro Row137822.done (And.intro Row137823.done (And.intro Row137824.done (And.intro Row137825.done (And.intro Row137826.done (Row137827.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137828.done (And.intro Row137829.done (And.intro Row137830.done (And.intro Row137831.done (And.intro Row137832.done (And.intro Row137833.done (And.intro Row137834.done (And.intro Row137835.done (And.intro Row137836.done (Row137837.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137838.done (And.intro Row137839.done (And.intro Row137840.done (And.intro Row137841.done (And.intro Row137842.done (And.intro Row137843.done (And.intro Row137844.done (And.intro Row137845.done (And.intro Row137846.done (Row137847.done)))))))))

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
end Elkies28.ScalarShards.G042
