import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Z036

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G141
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem418 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C418.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N006.rawData,
    Elkies28.K28T00N052.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))

private lemma mem419 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C419.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N006.rawData,
    Elkies28.K28T00N052.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))

private lemma mem420 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C420.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N006.rawData,
    Elkies28.K28T00N052.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))

private lemma mem421 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C421.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N006.rawData,
    Elkies28.K28T00N052.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))

namespace Row147648
local instance : Fact (Nat.Prime 1073321) := ⟨Elkies28.K28Z036.datum330.prime⟩
noncomputable def split : SplitData 1073321 where
  t0 := Elkies28.K28Z036.datum330.translatedRoot
  t1 := Elkies28.K28Z036.datum331.translatedRoot
  t2 := Elkies28.K28Z036.datum332.translatedRoot
  exponent := Elkies28.K28Z036.datum330.exponent
  root0 := Elkies28.K28Z036.datum330.root
  root1 := Elkies28.K28Z036.datum331.root
  root2 := Elkies28.K28Z036.datum332.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147648)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83747, by decide⟩ ⟨83748, by decide⟩ ⟨83749, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147648) = [(83747, 2), (83748, 2), (83749, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum330 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum331 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum332 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum330 (mem418 Elkies28.K28Z036.datum330 hm0) ⟨83747, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum331 (mem418 Elkies28.K28Z036.datum331 hm1) ⟨83748, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum332 (mem418 Elkies28.K28Z036.datum332 hm2) ⟨83749, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147648

namespace Row147649
local instance : Fact (Nat.Prime 1073381) := ⟨Elkies28.K28Z036.datum334.prime⟩
noncomputable def split : SplitData 1073381 where
  t0 := Elkies28.K28Z036.datum334.translatedRoot
  t1 := Elkies28.K28Z036.datum335.translatedRoot
  t2 := Elkies28.K28Z036.datum336.translatedRoot
  exponent := Elkies28.K28Z036.datum334.exponent
  root0 := Elkies28.K28Z036.datum334.root
  root1 := Elkies28.K28Z036.datum335.root
  root2 := Elkies28.K28Z036.datum336.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147649)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83751, by decide⟩ ⟨83752, by decide⟩ ⟨83753, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147649) = [(83751, 2), (83752, 2), (83753, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum334 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum335 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum336 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum334 (mem418 Elkies28.K28Z036.datum334 hm0) ⟨83751, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum335 (mem418 Elkies28.K28Z036.datum335 hm1) ⟨83752, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum336 (mem418 Elkies28.K28Z036.datum336 hm2) ⟨83753, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147649

namespace Row147650
local instance : Fact (Nat.Prime 1073383) := ⟨Elkies28.K28Z036.datum337.prime⟩
noncomputable def split : SplitData 1073383 where
  t0 := Elkies28.K28Z036.datum337.translatedRoot
  t1 := Elkies28.K28Z036.datum338.translatedRoot
  t2 := Elkies28.K28Z036.datum339.translatedRoot
  exponent := Elkies28.K28Z036.datum337.exponent
  root0 := Elkies28.K28Z036.datum337.root
  root1 := Elkies28.K28Z036.datum338.root
  root2 := Elkies28.K28Z036.datum339.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147650)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83754, by decide⟩ ⟨83755, by decide⟩ ⟨83756, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147650) = [(83754, 2), (83755, 2), (83756, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum337 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum338 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum339 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum337 (mem418 Elkies28.K28Z036.datum337 hm0) ⟨83754, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum338 (mem418 Elkies28.K28Z036.datum338 hm1) ⟨83755, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum339 (mem418 Elkies28.K28Z036.datum339 hm2) ⟨83756, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147650

namespace Row147651
local instance : Fact (Nat.Prime 1073537) := ⟨Elkies28.K28Z036.datum345.prime⟩
noncomputable def split : SplitData 1073537 where
  t0 := Elkies28.K28Z036.datum345.translatedRoot
  t1 := Elkies28.K28Z036.datum346.translatedRoot
  t2 := Elkies28.K28Z036.datum347.translatedRoot
  exponent := Elkies28.K28Z036.datum345.exponent
  root0 := Elkies28.K28Z036.datum345.root
  root1 := Elkies28.K28Z036.datum346.root
  root2 := Elkies28.K28Z036.datum347.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147651)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83762, by decide⟩ ⟨83763, by decide⟩ ⟨83764, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147651) = [(83762, 2), (83763, 2), (83764, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum345 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum346 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum347 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum345 (mem418 Elkies28.K28Z036.datum345 hm0) ⟨83762, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum346 (mem418 Elkies28.K28Z036.datum346 hm1) ⟨83763, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum347 (mem418 Elkies28.K28Z036.datum347 hm2) ⟨83764, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147651

namespace Row147652
local instance : Fact (Nat.Prime 1073627) := ⟨Elkies28.K28Z036.datum353.prime⟩
noncomputable def split : SplitData 1073627 where
  t0 := Elkies28.K28Z036.datum353.translatedRoot
  t1 := Elkies28.K28Z036.datum354.translatedRoot
  t2 := Elkies28.K28Z036.datum355.translatedRoot
  exponent := Elkies28.K28Z036.datum353.exponent
  root0 := Elkies28.K28Z036.datum353.root
  root1 := Elkies28.K28Z036.datum354.root
  root2 := Elkies28.K28Z036.datum355.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147652)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83770, by decide⟩ ⟨83771, by decide⟩ ⟨83772, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147652) = [(83770, 2), (83771, 2), (83772, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum353 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum354 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum355 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum353 (mem418 Elkies28.K28Z036.datum353 hm0) ⟨83770, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum354 (mem418 Elkies28.K28Z036.datum354 hm1) ⟨83771, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum355 (mem418 Elkies28.K28Z036.datum355 hm2) ⟨83772, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147652

namespace Row147653
local instance : Fact (Nat.Prime 1073647) := ⟨Elkies28.K28Z036.datum356.prime⟩
noncomputable def split : SplitData 1073647 where
  t0 := Elkies28.K28Z036.datum356.translatedRoot
  t1 := Elkies28.K28Z036.datum357.translatedRoot
  t2 := Elkies28.K28Z036.datum358.translatedRoot
  exponent := Elkies28.K28Z036.datum356.exponent
  root0 := Elkies28.K28Z036.datum356.root
  root1 := Elkies28.K28Z036.datum357.root
  root2 := Elkies28.K28Z036.datum358.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147653)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83773, by decide⟩ ⟨83774, by decide⟩ ⟨83775, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147653) = [(83773, 2), (83774, 2), (83775, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum356 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum357 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum358 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum356 (mem418 Elkies28.K28Z036.datum356 hm0) ⟨83773, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum357 (mem418 Elkies28.K28Z036.datum357 hm1) ⟨83774, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum358 (mem418 Elkies28.K28Z036.datum358 hm2) ⟨83775, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147653

namespace Row147654
local instance : Fact (Nat.Prime 1073717) := ⟨Elkies28.K28Z036.datum361.prime⟩
noncomputable def split : SplitData 1073717 where
  t0 := Elkies28.K28Z036.datum361.translatedRoot
  t1 := Elkies28.K28Z036.datum362.translatedRoot
  t2 := Elkies28.K28Z036.datum363.translatedRoot
  exponent := Elkies28.K28Z036.datum361.exponent
  root0 := Elkies28.K28Z036.datum361.root
  root1 := Elkies28.K28Z036.datum362.root
  root2 := Elkies28.K28Z036.datum363.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147654)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83778, by decide⟩ ⟨83779, by decide⟩ ⟨83780, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147654) = [(83778, 2), (83779, 2), (83780, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum361 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum362 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum363 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum361 (mem418 Elkies28.K28Z036.datum361 hm0) ⟨83778, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum362 (mem418 Elkies28.K28Z036.datum362 hm1) ⟨83779, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum363 (mem418 Elkies28.K28Z036.datum363 hm2) ⟨83780, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147654

namespace Row147655
local instance : Fact (Nat.Prime 1073729) := ⟨Elkies28.K28Z036.datum364.prime⟩
noncomputable def split : SplitData 1073729 where
  t0 := Elkies28.K28Z036.datum364.translatedRoot
  t1 := Elkies28.K28Z036.datum365.translatedRoot
  t2 := Elkies28.K28Z036.datum366.translatedRoot
  exponent := Elkies28.K28Z036.datum364.exponent
  root0 := Elkies28.K28Z036.datum364.root
  root1 := Elkies28.K28Z036.datum365.root
  root2 := Elkies28.K28Z036.datum366.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147655)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83781, by decide⟩ ⟨83782, by decide⟩ ⟨83783, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147655) = [(83781, 2), (83782, 2), (83783, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum364 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum365 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum366 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum364 (mem418 Elkies28.K28Z036.datum364 hm0) ⟨83781, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum365 (mem418 Elkies28.K28Z036.datum365 hm1) ⟨83782, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum366 (mem418 Elkies28.K28Z036.datum366 hm2) ⟨83783, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147655

namespace Row147656
local instance : Fact (Nat.Prime 1073837) := ⟨Elkies28.K28Z036.datum370.prime⟩
noncomputable def split : SplitData 1073837 where
  t0 := Elkies28.K28Z036.datum370.translatedRoot
  t1 := Elkies28.K28Z036.datum371.translatedRoot
  t2 := Elkies28.K28Z036.datum372.translatedRoot
  exponent := Elkies28.K28Z036.datum370.exponent
  root0 := Elkies28.K28Z036.datum370.root
  root1 := Elkies28.K28Z036.datum371.root
  root2 := Elkies28.K28Z036.datum372.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147656)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83787, by decide⟩ ⟨83788, by decide⟩ ⟨83789, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147656) = [(83787, 2), (83788, 2), (83789, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum370 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum371 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum372 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum370 (mem418 Elkies28.K28Z036.datum370 hm0) ⟨83787, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum371 (mem418 Elkies28.K28Z036.datum371 hm1) ⟨83788, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum372 (mem418 Elkies28.K28Z036.datum372 hm2) ⟨83789, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147656

namespace Row147657
local instance : Fact (Nat.Prime 1073857) := ⟨Elkies28.K28Z036.datum373.prime⟩
noncomputable def split : SplitData 1073857 where
  t0 := Elkies28.K28Z036.datum373.translatedRoot
  t1 := Elkies28.K28Z036.datum374.translatedRoot
  t2 := Elkies28.K28Z036.datum375.translatedRoot
  exponent := Elkies28.K28Z036.datum373.exponent
  root0 := Elkies28.K28Z036.datum373.root
  root1 := Elkies28.K28Z036.datum374.root
  root2 := Elkies28.K28Z036.datum375.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147657)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83790, by decide⟩ ⟨83791, by decide⟩ ⟨83792, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147657) = [(83790, 2), (83791, 2), (83792, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum373 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum374 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum375 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum373 (mem418 Elkies28.K28Z036.datum373 hm0) ⟨83790, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum374 (mem418 Elkies28.K28Z036.datum374 hm1) ⟨83791, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum375 (mem418 Elkies28.K28Z036.datum375 hm2) ⟨83792, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147657

namespace Row147658
local instance : Fact (Nat.Prime 1073881) := ⟨Elkies28.K28Z036.datum378.prime⟩
noncomputable def split : SplitData 1073881 where
  t0 := Elkies28.K28Z036.datum378.translatedRoot
  t1 := Elkies28.K28Z036.datum379.translatedRoot
  t2 := Elkies28.K28Z036.datum380.translatedRoot
  exponent := Elkies28.K28Z036.datum378.exponent
  root0 := Elkies28.K28Z036.datum378.root
  root1 := Elkies28.K28Z036.datum379.root
  root2 := Elkies28.K28Z036.datum380.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147658)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83795, by decide⟩ ⟨83796, by decide⟩ ⟨83797, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147658) = [(83795, 2), (83796, 2), (83797, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum378 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum379 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum380 ∈ Elkies28.K28C418.rawData := by simp [Elkies28.K28C418.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum378 (mem418 Elkies28.K28Z036.datum378 hm0) ⟨83795, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum379 (mem418 Elkies28.K28Z036.datum379 hm1) ⟨83796, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum380 (mem418 Elkies28.K28Z036.datum380 hm2) ⟨83797, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147658

namespace Row147659
local instance : Fact (Nat.Prime 1073951) := ⟨Elkies28.K28Z036.datum384.prime⟩
noncomputable def split : SplitData 1073951 where
  t0 := Elkies28.K28Z036.datum384.translatedRoot
  t1 := Elkies28.K28Z036.datum385.translatedRoot
  t2 := Elkies28.K28Z036.datum386.translatedRoot
  exponent := Elkies28.K28Z036.datum384.exponent
  root0 := Elkies28.K28Z036.datum384.root
  root1 := Elkies28.K28Z036.datum385.root
  root2 := Elkies28.K28Z036.datum386.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147659)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83801, by decide⟩ ⟨83802, by decide⟩ ⟨83803, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147659) = [(83801, 2), (83802, 2), (83803, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum384 ∈ Elkies28.K28C419.rawData := by simp [Elkies28.K28C419.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum385 ∈ Elkies28.K28C419.rawData := by simp [Elkies28.K28C419.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum386 ∈ Elkies28.K28C419.rawData := by simp [Elkies28.K28C419.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum384 (mem419 Elkies28.K28Z036.datum384 hm0) ⟨83801, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum385 (mem419 Elkies28.K28Z036.datum385 hm1) ⟨83802, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum386 (mem419 Elkies28.K28Z036.datum386 hm2) ⟨83803, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147659

namespace Row147660
local instance : Fact (Nat.Prime 1074253) := ⟨Elkies28.K28Z036.datum400.prime⟩
noncomputable def split : SplitData 1074253 where
  t0 := Elkies28.K28Z036.datum400.translatedRoot
  t1 := Elkies28.K28Z036.datum401.translatedRoot
  t2 := Elkies28.K28Z036.datum402.translatedRoot
  exponent := Elkies28.K28Z036.datum400.exponent
  root0 := Elkies28.K28Z036.datum400.root
  root1 := Elkies28.K28Z036.datum401.root
  root2 := Elkies28.K28Z036.datum402.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147660)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83817, by decide⟩ ⟨83818, by decide⟩ ⟨83819, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147660) = [(83817, 2), (83818, 2), (83819, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum400 ∈ Elkies28.K28C419.rawData := by simp [Elkies28.K28C419.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum401 ∈ Elkies28.K28C419.rawData := by simp [Elkies28.K28C419.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum402 ∈ Elkies28.K28C419.rawData := by simp [Elkies28.K28C419.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum400 (mem419 Elkies28.K28Z036.datum400 hm0) ⟨83817, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum401 (mem419 Elkies28.K28Z036.datum401 hm1) ⟨83818, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum402 (mem419 Elkies28.K28Z036.datum402 hm2) ⟨83819, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147660

namespace Row147661
local instance : Fact (Nat.Prime 1074371) := ⟨Elkies28.K28Z036.datum408.prime⟩
noncomputable def split : SplitData 1074371 where
  t0 := Elkies28.K28Z036.datum408.translatedRoot
  t1 := Elkies28.K28Z036.datum409.translatedRoot
  t2 := Elkies28.K28Z036.datum410.translatedRoot
  exponent := Elkies28.K28Z036.datum408.exponent
  root0 := Elkies28.K28Z036.datum408.root
  root1 := Elkies28.K28Z036.datum409.root
  root2 := Elkies28.K28Z036.datum410.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147661)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83825, by decide⟩ ⟨83826, by decide⟩ ⟨83827, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147661) = [(83825, 2), (83826, 2), (83827, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum408 ∈ Elkies28.K28C419.rawData := by simp [Elkies28.K28C419.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum409 ∈ Elkies28.K28C419.rawData := by simp [Elkies28.K28C419.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum410 ∈ Elkies28.K28C419.rawData := by simp [Elkies28.K28C419.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum408 (mem419 Elkies28.K28Z036.datum408 hm0) ⟨83825, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum409 (mem419 Elkies28.K28Z036.datum409 hm1) ⟨83826, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum410 (mem419 Elkies28.K28Z036.datum410 hm2) ⟨83827, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147661

namespace Row147662
local instance : Fact (Nat.Prime 1074389) := ⟨Elkies28.K28Z036.datum413.prime⟩
noncomputable def split : SplitData 1074389 where
  t0 := Elkies28.K28Z036.datum413.translatedRoot
  t1 := Elkies28.K28Z036.datum414.translatedRoot
  t2 := Elkies28.K28Z036.datum415.translatedRoot
  exponent := Elkies28.K28Z036.datum413.exponent
  root0 := Elkies28.K28Z036.datum413.root
  root1 := Elkies28.K28Z036.datum414.root
  root2 := Elkies28.K28Z036.datum415.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147662)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83830, by decide⟩ ⟨83831, by decide⟩ ⟨83832, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147662) = [(83830, 2), (83831, 2), (83832, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum413 ∈ Elkies28.K28C419.rawData := by simp [Elkies28.K28C419.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum414 ∈ Elkies28.K28C419.rawData := by simp [Elkies28.K28C419.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum415 ∈ Elkies28.K28C419.rawData := by simp [Elkies28.K28C419.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum413 (mem419 Elkies28.K28Z036.datum413 hm0) ⟨83830, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum414 (mem419 Elkies28.K28Z036.datum414 hm1) ⟨83831, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum415 (mem419 Elkies28.K28Z036.datum415 hm2) ⟨83832, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147662

namespace Row147663
local instance : Fact (Nat.Prime 1074509) := ⟨Elkies28.K28Z036.datum421.prime⟩
noncomputable def split : SplitData 1074509 where
  t0 := Elkies28.K28Z036.datum421.translatedRoot
  t1 := Elkies28.K28Z036.datum422.translatedRoot
  t2 := Elkies28.K28Z036.datum423.translatedRoot
  exponent := Elkies28.K28Z036.datum421.exponent
  root0 := Elkies28.K28Z036.datum421.root
  root1 := Elkies28.K28Z036.datum422.root
  root2 := Elkies28.K28Z036.datum423.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147663)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83838, by decide⟩ ⟨83839, by decide⟩ ⟨83840, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147663) = [(83838, 2), (83839, 2), (83840, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum421 ∈ Elkies28.K28C419.rawData := by simp [Elkies28.K28C419.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum422 ∈ Elkies28.K28C419.rawData := by simp [Elkies28.K28C419.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum423 ∈ Elkies28.K28C419.rawData := by simp [Elkies28.K28C419.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum421 (mem419 Elkies28.K28Z036.datum421 hm0) ⟨83838, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum422 (mem419 Elkies28.K28Z036.datum422 hm1) ⟨83839, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum423 (mem419 Elkies28.K28Z036.datum423 hm2) ⟨83840, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147663

namespace Row147664
local instance : Fact (Nat.Prime 1074761) := ⟨Elkies28.K28Z036.datum435.prime⟩
noncomputable def split : SplitData 1074761 where
  t0 := Elkies28.K28Z036.datum435.translatedRoot
  t1 := Elkies28.K28Z036.datum436.translatedRoot
  t2 := Elkies28.K28Z036.datum437.translatedRoot
  exponent := Elkies28.K28Z036.datum435.exponent
  root0 := Elkies28.K28Z036.datum435.root
  root1 := Elkies28.K28Z036.datum436.root
  root2 := Elkies28.K28Z036.datum437.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147664)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83852, by decide⟩ ⟨83853, by decide⟩ ⟨83854, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147664) = [(83852, 2), (83853, 2), (83854, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum435 ∈ Elkies28.K28C419.rawData := by simp [Elkies28.K28C419.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum436 ∈ Elkies28.K28C419.rawData := by simp [Elkies28.K28C419.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum437 ∈ Elkies28.K28C419.rawData := by simp [Elkies28.K28C419.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum435 (mem419 Elkies28.K28Z036.datum435 hm0) ⟨83852, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum436 (mem419 Elkies28.K28Z036.datum436 hm1) ⟨83853, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum437 (mem419 Elkies28.K28Z036.datum437 hm2) ⟨83854, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147664

namespace Row147665
local instance : Fact (Nat.Prime 1074839) := ⟨Elkies28.K28Z036.datum440.prime⟩
noncomputable def split : SplitData 1074839 where
  t0 := Elkies28.K28Z036.datum440.translatedRoot
  t1 := Elkies28.K28Z036.datum441.translatedRoot
  t2 := Elkies28.K28Z036.datum442.translatedRoot
  exponent := Elkies28.K28Z036.datum440.exponent
  root0 := Elkies28.K28Z036.datum440.root
  root1 := Elkies28.K28Z036.datum441.root
  root2 := Elkies28.K28Z036.datum442.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147665)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83857, by decide⟩ ⟨83858, by decide⟩ ⟨83859, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147665) = [(83857, 2), (83858, 2), (83859, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum440 ∈ Elkies28.K28C419.rawData := by simp [Elkies28.K28C419.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum441 ∈ Elkies28.K28C419.rawData := by simp [Elkies28.K28C419.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum442 ∈ Elkies28.K28C419.rawData := by simp [Elkies28.K28C419.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum440 (mem419 Elkies28.K28Z036.datum440 hm0) ⟨83857, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum441 (mem419 Elkies28.K28Z036.datum441 hm1) ⟨83858, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum442 (mem419 Elkies28.K28Z036.datum442 hm2) ⟨83859, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147665

namespace Row147666
local instance : Fact (Nat.Prime 1074877) := ⟨Elkies28.K28Z036.datum445.prime⟩
noncomputable def split : SplitData 1074877 where
  t0 := Elkies28.K28Z036.datum445.translatedRoot
  t1 := Elkies28.K28Z036.datum446.translatedRoot
  t2 := Elkies28.K28Z036.datum447.translatedRoot
  exponent := Elkies28.K28Z036.datum445.exponent
  root0 := Elkies28.K28Z036.datum445.root
  root1 := Elkies28.K28Z036.datum446.root
  root2 := Elkies28.K28Z036.datum447.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147666)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83862, by decide⟩ ⟨83863, by decide⟩ ⟨83864, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147666) = [(83862, 2), (83863, 2), (83864, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum445 ∈ Elkies28.K28C419.rawData := by simp [Elkies28.K28C419.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum446 ∈ Elkies28.K28C419.rawData := by simp [Elkies28.K28C419.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum447 ∈ Elkies28.K28C419.rawData := by simp [Elkies28.K28C419.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum445 (mem419 Elkies28.K28Z036.datum445 hm0) ⟨83862, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum446 (mem419 Elkies28.K28Z036.datum446 hm1) ⟨83863, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum447 (mem419 Elkies28.K28Z036.datum447 hm2) ⟨83864, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147666

namespace Row147667
local instance : Fact (Nat.Prime 1074907) := ⟨Elkies28.K28Z036.datum451.prime⟩
noncomputable def split : SplitData 1074907 where
  t0 := Elkies28.K28Z036.datum451.translatedRoot
  t1 := Elkies28.K28Z036.datum452.translatedRoot
  t2 := Elkies28.K28Z036.datum453.translatedRoot
  exponent := Elkies28.K28Z036.datum451.exponent
  root0 := Elkies28.K28Z036.datum451.root
  root1 := Elkies28.K28Z036.datum452.root
  root2 := Elkies28.K28Z036.datum453.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147667)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83868, by decide⟩ ⟨83869, by decide⟩ ⟨83870, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147667) = [(83868, 2), (83869, 2), (83870, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum451 ∈ Elkies28.K28C419.rawData := by simp [Elkies28.K28C419.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum452 ∈ Elkies28.K28C419.rawData := by simp [Elkies28.K28C419.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum453 ∈ Elkies28.K28C419.rawData := by simp [Elkies28.K28C419.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum451 (mem419 Elkies28.K28Z036.datum451 hm0) ⟨83868, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum452 (mem419 Elkies28.K28Z036.datum452 hm1) ⟨83869, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum453 (mem419 Elkies28.K28Z036.datum453 hm2) ⟨83870, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147667

namespace Row147668
local instance : Fact (Nat.Prime 1074917) := ⟨Elkies28.K28Z036.datum454.prime⟩
noncomputable def split : SplitData 1074917 where
  t0 := Elkies28.K28Z036.datum454.translatedRoot
  t1 := Elkies28.K28Z036.datum455.translatedRoot
  t2 := Elkies28.K28Z036.datum456.translatedRoot
  exponent := Elkies28.K28Z036.datum454.exponent
  root0 := Elkies28.K28Z036.datum454.root
  root1 := Elkies28.K28Z036.datum455.root
  root2 := Elkies28.K28Z036.datum456.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147668)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83871, by decide⟩ ⟨83872, by decide⟩ ⟨83873, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147668) = [(83871, 2), (83872, 2), (83873, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum454 ∈ Elkies28.K28C419.rawData := by simp [Elkies28.K28C419.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum455 ∈ Elkies28.K28C419.rawData := by simp [Elkies28.K28C419.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum456 ∈ Elkies28.K28C419.rawData := by simp [Elkies28.K28C419.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum454 (mem419 Elkies28.K28Z036.datum454 hm0) ⟨83871, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum455 (mem419 Elkies28.K28Z036.datum455 hm1) ⟨83872, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum456 (mem419 Elkies28.K28Z036.datum456 hm2) ⟨83873, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147668

namespace Row147669
local instance : Fact (Nat.Prime 1074989) := ⟨Elkies28.K28Z036.datum464.prime⟩
noncomputable def split : SplitData 1074989 where
  t0 := Elkies28.K28Z036.datum464.translatedRoot
  t1 := Elkies28.K28Z036.datum465.translatedRoot
  t2 := Elkies28.K28Z036.datum466.translatedRoot
  exponent := Elkies28.K28Z036.datum464.exponent
  root0 := Elkies28.K28Z036.datum464.root
  root1 := Elkies28.K28Z036.datum465.root
  root2 := Elkies28.K28Z036.datum466.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147669)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83881, by decide⟩ ⟨83882, by decide⟩ ⟨83883, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147669) = [(83881, 2), (83882, 2), (83883, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum464 ∈ Elkies28.K28C419.rawData := by simp [Elkies28.K28C419.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum465 ∈ Elkies28.K28C419.rawData := by simp [Elkies28.K28C419.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum466 ∈ Elkies28.K28C419.rawData := by simp [Elkies28.K28C419.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum464 (mem419 Elkies28.K28Z036.datum464 hm0) ⟨83881, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum465 (mem419 Elkies28.K28Z036.datum465 hm1) ⟨83882, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum466 (mem419 Elkies28.K28Z036.datum466 hm2) ⟨83883, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147669

namespace Row147670
local instance : Fact (Nat.Prime 1075013) := ⟨Elkies28.K28Z036.datum468.prime⟩
noncomputable def split : SplitData 1075013 where
  t0 := Elkies28.K28Z036.datum468.translatedRoot
  t1 := Elkies28.K28Z036.datum469.translatedRoot
  t2 := Elkies28.K28Z036.datum470.translatedRoot
  exponent := Elkies28.K28Z036.datum468.exponent
  root0 := Elkies28.K28Z036.datum468.root
  root1 := Elkies28.K28Z036.datum469.root
  root2 := Elkies28.K28Z036.datum470.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147670)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83885, by decide⟩ ⟨83886, by decide⟩ ⟨83887, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147670) = [(83885, 2), (83886, 2), (83887, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum468 ∈ Elkies28.K28C419.rawData := by simp [Elkies28.K28C419.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum469 ∈ Elkies28.K28C419.rawData := by simp [Elkies28.K28C419.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum470 ∈ Elkies28.K28C419.rawData := by simp [Elkies28.K28C419.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum468 (mem419 Elkies28.K28Z036.datum468 hm0) ⟨83885, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum469 (mem419 Elkies28.K28Z036.datum469 hm1) ⟨83886, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum470 (mem419 Elkies28.K28Z036.datum470 hm2) ⟨83887, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147670

namespace Row147671
local instance : Fact (Nat.Prime 1075027) := ⟨Elkies28.K28Z036.datum472.prime⟩
noncomputable def split : SplitData 1075027 where
  t0 := Elkies28.K28Z036.datum472.translatedRoot
  t1 := Elkies28.K28Z036.datum473.translatedRoot
  t2 := Elkies28.K28Z036.datum474.translatedRoot
  exponent := Elkies28.K28Z036.datum472.exponent
  root0 := Elkies28.K28Z036.datum472.root
  root1 := Elkies28.K28Z036.datum473.root
  root2 := Elkies28.K28Z036.datum474.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147671)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83889, by decide⟩ ⟨83890, by decide⟩ ⟨83891, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147671) = [(83889, 2), (83890, 2), (83891, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum472 ∈ Elkies28.K28C419.rawData := by simp [Elkies28.K28C419.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum473 ∈ Elkies28.K28C419.rawData := by simp [Elkies28.K28C419.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum474 ∈ Elkies28.K28C419.rawData := by simp [Elkies28.K28C419.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum472 (mem419 Elkies28.K28Z036.datum472 hm0) ⟨83889, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum473 (mem419 Elkies28.K28Z036.datum473 hm1) ⟨83890, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum474 (mem419 Elkies28.K28Z036.datum474 hm2) ⟨83891, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147671

namespace Row147672
local instance : Fact (Nat.Prime 1075201) := ⟨Elkies28.K28Z036.datum483.prime⟩
noncomputable def split : SplitData 1075201 where
  t0 := Elkies28.K28Z036.datum483.translatedRoot
  t1 := Elkies28.K28Z036.datum484.translatedRoot
  t2 := Elkies28.K28Z036.datum485.translatedRoot
  exponent := Elkies28.K28Z036.datum483.exponent
  root0 := Elkies28.K28Z036.datum483.root
  root1 := Elkies28.K28Z036.datum484.root
  root2 := Elkies28.K28Z036.datum485.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147672)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83900, by decide⟩ ⟨83901, by decide⟩ ⟨83902, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147672) = [(83900, 2), (83901, 2), (83902, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum483 ∈ Elkies28.K28C419.rawData := by simp [Elkies28.K28C419.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum484 ∈ Elkies28.K28C419.rawData := by simp [Elkies28.K28C419.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum485 ∈ Elkies28.K28C419.rawData := by simp [Elkies28.K28C419.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum483 (mem419 Elkies28.K28Z036.datum483 hm0) ⟨83900, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum484 (mem419 Elkies28.K28Z036.datum484 hm1) ⟨83901, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum485 (mem419 Elkies28.K28Z036.datum485 hm2) ⟨83902, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147672

namespace Row147673
local instance : Fact (Nat.Prime 1075279) := ⟨Elkies28.K28Z036.datum488.prime⟩
noncomputable def split : SplitData 1075279 where
  t0 := Elkies28.K28Z036.datum488.translatedRoot
  t1 := Elkies28.K28Z036.datum489.translatedRoot
  t2 := Elkies28.K28Z036.datum490.translatedRoot
  exponent := Elkies28.K28Z036.datum488.exponent
  root0 := Elkies28.K28Z036.datum488.root
  root1 := Elkies28.K28Z036.datum489.root
  root2 := Elkies28.K28Z036.datum490.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147673)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83905, by decide⟩ ⟨83906, by decide⟩ ⟨83907, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147673) = [(83905, 2), (83906, 2), (83907, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum488 ∈ Elkies28.K28C419.rawData := by simp [Elkies28.K28C419.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum489 ∈ Elkies28.K28C419.rawData := by simp [Elkies28.K28C419.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum490 ∈ Elkies28.K28C419.rawData := by simp [Elkies28.K28C419.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum488 (mem419 Elkies28.K28Z036.datum488 hm0) ⟨83905, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum489 (mem419 Elkies28.K28Z036.datum489 hm1) ⟨83906, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum490 (mem419 Elkies28.K28Z036.datum490 hm2) ⟨83907, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147673

namespace Row147674
local instance : Fact (Nat.Prime 1075289) := ⟨Elkies28.K28Z036.datum491.prime⟩
noncomputable def split : SplitData 1075289 where
  t0 := Elkies28.K28Z036.datum491.translatedRoot
  t1 := Elkies28.K28Z036.datum492.translatedRoot
  t2 := Elkies28.K28Z036.datum493.translatedRoot
  exponent := Elkies28.K28Z036.datum491.exponent
  root0 := Elkies28.K28Z036.datum491.root
  root1 := Elkies28.K28Z036.datum492.root
  root2 := Elkies28.K28Z036.datum493.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147674)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83908, by decide⟩ ⟨83909, by decide⟩ ⟨83910, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147674) = [(83908, 2), (83909, 2), (83910, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum491 ∈ Elkies28.K28C419.rawData := by simp [Elkies28.K28C419.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum492 ∈ Elkies28.K28C419.rawData := by simp [Elkies28.K28C419.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum493 ∈ Elkies28.K28C419.rawData := by simp [Elkies28.K28C419.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum491 (mem419 Elkies28.K28Z036.datum491 hm0) ⟨83908, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum492 (mem419 Elkies28.K28Z036.datum492 hm1) ⟨83909, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum493 (mem419 Elkies28.K28Z036.datum493 hm2) ⟨83910, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147674

namespace Row147675
local instance : Fact (Nat.Prime 1075303) := ⟨Elkies28.K28Z036.datum494.prime⟩
noncomputable def split : SplitData 1075303 where
  t0 := Elkies28.K28Z036.datum494.translatedRoot
  t1 := Elkies28.K28Z036.datum495.translatedRoot
  t2 := Elkies28.K28Z036.datum496.translatedRoot
  exponent := Elkies28.K28Z036.datum494.exponent
  root0 := Elkies28.K28Z036.datum494.root
  root1 := Elkies28.K28Z036.datum495.root
  root2 := Elkies28.K28Z036.datum496.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147675)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83911, by decide⟩ ⟨83912, by decide⟩ ⟨83913, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147675) = [(83911, 2), (83912, 2), (83913, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum494 ∈ Elkies28.K28C419.rawData := by simp [Elkies28.K28C419.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum495 ∈ Elkies28.K28C419.rawData := by simp [Elkies28.K28C419.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum496 ∈ Elkies28.K28C419.rawData := by simp [Elkies28.K28C419.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum494 (mem419 Elkies28.K28Z036.datum494 hm0) ⟨83911, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum495 (mem419 Elkies28.K28Z036.datum495 hm1) ⟨83912, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum496 (mem419 Elkies28.K28Z036.datum496 hm2) ⟨83913, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147675

namespace Row147676
local instance : Fact (Nat.Prime 1075337) := ⟨Elkies28.K28Z036.datum497.prime⟩
noncomputable def split : SplitData 1075337 where
  t0 := Elkies28.K28Z036.datum497.translatedRoot
  t1 := Elkies28.K28Z036.datum498.translatedRoot
  t2 := Elkies28.K28Z036.datum499.translatedRoot
  exponent := Elkies28.K28Z036.datum497.exponent
  root0 := Elkies28.K28Z036.datum497.root
  root1 := Elkies28.K28Z036.datum498.root
  root2 := Elkies28.K28Z036.datum499.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147676)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83914, by decide⟩ ⟨83915, by decide⟩ ⟨83916, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147676) = [(83914, 2), (83915, 2), (83916, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum497 ∈ Elkies28.K28C419.rawData := by simp [Elkies28.K28C419.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum498 ∈ Elkies28.K28C419.rawData := by simp [Elkies28.K28C419.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum499 ∈ Elkies28.K28C419.rawData := by simp [Elkies28.K28C419.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum497 (mem419 Elkies28.K28Z036.datum497 hm0) ⟨83914, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum498 (mem419 Elkies28.K28Z036.datum498 hm1) ⟨83915, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum499 (mem419 Elkies28.K28Z036.datum499 hm2) ⟨83916, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147676

namespace Row147677
local instance : Fact (Nat.Prime 1075441) := ⟨Elkies28.K28Z036.datum505.prime⟩
noncomputable def split : SplitData 1075441 where
  t0 := Elkies28.K28Z036.datum505.translatedRoot
  t1 := Elkies28.K28Z036.datum506.translatedRoot
  t2 := Elkies28.K28Z036.datum507.translatedRoot
  exponent := Elkies28.K28Z036.datum505.exponent
  root0 := Elkies28.K28Z036.datum505.root
  root1 := Elkies28.K28Z036.datum506.root
  root2 := Elkies28.K28Z036.datum507.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147677)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83922, by decide⟩ ⟨83923, by decide⟩ ⟨83924, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147677) = [(83922, 2), (83923, 2), (83924, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum505 ∈ Elkies28.K28C419.rawData := by simp [Elkies28.K28C419.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum506 ∈ Elkies28.K28C419.rawData := by simp [Elkies28.K28C419.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum507 ∈ Elkies28.K28C419.rawData := by simp [Elkies28.K28C419.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum505 (mem419 Elkies28.K28Z036.datum505 hm0) ⟨83922, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum506 (mem419 Elkies28.K28Z036.datum506 hm1) ⟨83923, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum507 (mem419 Elkies28.K28Z036.datum507 hm2) ⟨83924, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147677

namespace Row147678
local instance : Fact (Nat.Prime 1075651) := ⟨Elkies28.K28Z036.datum522.prime⟩
noncomputable def split : SplitData 1075651 where
  t0 := Elkies28.K28Z036.datum522.translatedRoot
  t1 := Elkies28.K28Z036.datum523.translatedRoot
  t2 := Elkies28.K28Z036.datum524.translatedRoot
  exponent := Elkies28.K28Z036.datum522.exponent
  root0 := Elkies28.K28Z036.datum522.root
  root1 := Elkies28.K28Z036.datum523.root
  root2 := Elkies28.K28Z036.datum524.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147678)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83939, by decide⟩ ⟨83940, by decide⟩ ⟨83941, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147678) = [(83939, 2), (83940, 2), (83941, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum522 ∈ Elkies28.K28C419.rawData := by simp [Elkies28.K28C419.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum523 ∈ Elkies28.K28C419.rawData := by simp [Elkies28.K28C419.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum524 ∈ Elkies28.K28C419.rawData := by simp [Elkies28.K28C419.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum522 (mem419 Elkies28.K28Z036.datum522 hm0) ⟨83939, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum523 (mem419 Elkies28.K28Z036.datum523 hm1) ⟨83940, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum524 (mem419 Elkies28.K28Z036.datum524 hm2) ⟨83941, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147678

namespace Row147679
local instance : Fact (Nat.Prime 1075667) := ⟨Elkies28.K28Z036.datum526.prime⟩
noncomputable def split : SplitData 1075667 where
  t0 := Elkies28.K28Z036.datum526.translatedRoot
  t1 := Elkies28.K28Z036.datum527.translatedRoot
  t2 := Elkies28.K28Z036.datum528.translatedRoot
  exponent := Elkies28.K28Z036.datum526.exponent
  root0 := Elkies28.K28Z036.datum526.root
  root1 := Elkies28.K28Z036.datum527.root
  root2 := Elkies28.K28Z036.datum528.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147679)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83943, by decide⟩ ⟨83944, by decide⟩ ⟨83945, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147679) = [(83943, 2), (83944, 2), (83945, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum526 ∈ Elkies28.K28C419.rawData := by simp [Elkies28.K28C419.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum527 ∈ Elkies28.K28C419.rawData := by simp [Elkies28.K28C419.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum528 ∈ Elkies28.K28C419.rawData := by simp [Elkies28.K28C419.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum526 (mem419 Elkies28.K28Z036.datum526 hm0) ⟨83943, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum527 (mem419 Elkies28.K28Z036.datum527 hm1) ⟨83944, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum528 (mem419 Elkies28.K28Z036.datum528 hm2) ⟨83945, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147679

namespace Row147680
local instance : Fact (Nat.Prime 1075703) := ⟨Elkies28.K28Z036.datum530.prime⟩
noncomputable def split : SplitData 1075703 where
  t0 := Elkies28.K28Z036.datum530.translatedRoot
  t1 := Elkies28.K28Z036.datum531.translatedRoot
  t2 := Elkies28.K28Z036.datum532.translatedRoot
  exponent := Elkies28.K28Z036.datum530.exponent
  root0 := Elkies28.K28Z036.datum530.root
  root1 := Elkies28.K28Z036.datum531.root
  root2 := Elkies28.K28Z036.datum532.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147680)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83947, by decide⟩ ⟨83948, by decide⟩ ⟨83949, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147680) = [(83947, 2), (83948, 2), (83949, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum530 ∈ Elkies28.K28C419.rawData := by simp [Elkies28.K28C419.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum531 ∈ Elkies28.K28C419.rawData := by simp [Elkies28.K28C419.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum532 ∈ Elkies28.K28C419.rawData := by simp [Elkies28.K28C419.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum530 (mem419 Elkies28.K28Z036.datum530 hm0) ⟨83947, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum531 (mem419 Elkies28.K28Z036.datum531 hm1) ⟨83948, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum532 (mem419 Elkies28.K28Z036.datum532 hm2) ⟨83949, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147680

namespace Row147681
local instance : Fact (Nat.Prime 1075769) := ⟨Elkies28.K28Z036.datum535.prime⟩
noncomputable def split : SplitData 1075769 where
  t0 := Elkies28.K28Z036.datum535.translatedRoot
  t1 := Elkies28.K28Z036.datum536.translatedRoot
  t2 := Elkies28.K28Z036.datum537.translatedRoot
  exponent := Elkies28.K28Z036.datum535.exponent
  root0 := Elkies28.K28Z036.datum535.root
  root1 := Elkies28.K28Z036.datum536.root
  root2 := Elkies28.K28Z036.datum537.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147681)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83952, by decide⟩ ⟨83953, by decide⟩ ⟨83954, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147681) = [(83952, 2), (83953, 2), (83954, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum535 ∈ Elkies28.K28C419.rawData := by simp [Elkies28.K28C419.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum536 ∈ Elkies28.K28C419.rawData := by simp [Elkies28.K28C419.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum537 ∈ Elkies28.K28C419.rawData := by simp [Elkies28.K28C419.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum535 (mem419 Elkies28.K28Z036.datum535 hm0) ⟨83952, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum536 (mem419 Elkies28.K28Z036.datum536 hm1) ⟨83953, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum537 (mem419 Elkies28.K28Z036.datum537 hm2) ⟨83954, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147681

namespace Row147682
local instance : Fact (Nat.Prime 1076039) := ⟨Elkies28.K28Z036.datum547.prime⟩
noncomputable def split : SplitData 1076039 where
  t0 := Elkies28.K28Z036.datum547.translatedRoot
  t1 := Elkies28.K28Z036.datum548.translatedRoot
  t2 := Elkies28.K28Z036.datum549.translatedRoot
  exponent := Elkies28.K28Z036.datum547.exponent
  root0 := Elkies28.K28Z036.datum547.root
  root1 := Elkies28.K28Z036.datum548.root
  root2 := Elkies28.K28Z036.datum549.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147682)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83964, by decide⟩ ⟨83965, by decide⟩ ⟨83966, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147682) = [(83964, 2), (83965, 2), (83966, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum547 ∈ Elkies28.K28C419.rawData := by simp [Elkies28.K28C419.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum548 ∈ Elkies28.K28C419.rawData := by simp [Elkies28.K28C419.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum549 ∈ Elkies28.K28C419.rawData := by simp [Elkies28.K28C419.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum547 (mem419 Elkies28.K28Z036.datum547 hm0) ⟨83964, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum548 (mem419 Elkies28.K28Z036.datum548 hm1) ⟨83965, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum549 (mem419 Elkies28.K28Z036.datum549 hm2) ⟨83966, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147682

namespace Row147683
local instance : Fact (Nat.Prime 1076057) := ⟨Elkies28.K28Z036.datum550.prime⟩
noncomputable def split : SplitData 1076057 where
  t0 := Elkies28.K28Z036.datum550.translatedRoot
  t1 := Elkies28.K28Z036.datum551.translatedRoot
  t2 := Elkies28.K28Z036.datum552.translatedRoot
  exponent := Elkies28.K28Z036.datum550.exponent
  root0 := Elkies28.K28Z036.datum550.root
  root1 := Elkies28.K28Z036.datum551.root
  root2 := Elkies28.K28Z036.datum552.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147683)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83967, by decide⟩ ⟨83968, by decide⟩ ⟨83969, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147683) = [(83967, 2), (83968, 2), (83969, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum550 ∈ Elkies28.K28C419.rawData := by simp [Elkies28.K28C419.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum551 ∈ Elkies28.K28C419.rawData := by simp [Elkies28.K28C419.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum552 ∈ Elkies28.K28C419.rawData := by simp [Elkies28.K28C419.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum550 (mem419 Elkies28.K28Z036.datum550 hm0) ⟨83967, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum551 (mem419 Elkies28.K28Z036.datum551 hm1) ⟨83968, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum552 (mem419 Elkies28.K28Z036.datum552 hm2) ⟨83969, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147683

namespace Row147684
local instance : Fact (Nat.Prime 1076129) := ⟨Elkies28.K28Z036.datum555.prime⟩
noncomputable def split : SplitData 1076129 where
  t0 := Elkies28.K28Z036.datum555.translatedRoot
  t1 := Elkies28.K28Z036.datum556.translatedRoot
  t2 := Elkies28.K28Z036.datum557.translatedRoot
  exponent := Elkies28.K28Z036.datum555.exponent
  root0 := Elkies28.K28Z036.datum555.root
  root1 := Elkies28.K28Z036.datum556.root
  root2 := Elkies28.K28Z036.datum557.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147684)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83972, by decide⟩ ⟨83973, by decide⟩ ⟨83974, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147684) = [(83972, 2), (83973, 2), (83974, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum555 ∈ Elkies28.K28C419.rawData := by simp [Elkies28.K28C419.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum556 ∈ Elkies28.K28C419.rawData := by simp [Elkies28.K28C419.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum557 ∈ Elkies28.K28C419.rawData := by simp [Elkies28.K28C419.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum555 (mem419 Elkies28.K28Z036.datum555 hm0) ⟨83972, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum556 (mem419 Elkies28.K28Z036.datum556 hm1) ⟨83973, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum557 (mem419 Elkies28.K28Z036.datum557 hm2) ⟨83974, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147684

namespace Row147685
local instance : Fact (Nat.Prime 1076381) := ⟨Elkies28.K28Z036.datum568.prime⟩
noncomputable def split : SplitData 1076381 where
  t0 := Elkies28.K28Z036.datum568.translatedRoot
  t1 := Elkies28.K28Z036.datum569.translatedRoot
  t2 := Elkies28.K28Z036.datum570.translatedRoot
  exponent := Elkies28.K28Z036.datum568.exponent
  root0 := Elkies28.K28Z036.datum568.root
  root1 := Elkies28.K28Z036.datum569.root
  root2 := Elkies28.K28Z036.datum570.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147685)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83985, by decide⟩ ⟨83986, by decide⟩ ⟨83987, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147685) = [(83985, 2), (83986, 2), (83987, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum568 ∈ Elkies28.K28C419.rawData := by simp [Elkies28.K28C419.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum569 ∈ Elkies28.K28C419.rawData := by simp [Elkies28.K28C419.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum570 ∈ Elkies28.K28C419.rawData := by simp [Elkies28.K28C419.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum568 (mem419 Elkies28.K28Z036.datum568 hm0) ⟨83985, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum569 (mem419 Elkies28.K28Z036.datum569 hm1) ⟨83986, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum570 (mem419 Elkies28.K28Z036.datum570 hm2) ⟨83987, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147685

namespace Row147686
local instance : Fact (Nat.Prime 1076399) := ⟨Elkies28.K28Z036.datum571.prime⟩
noncomputable def split : SplitData 1076399 where
  t0 := Elkies28.K28Z036.datum571.translatedRoot
  t1 := Elkies28.K28Z036.datum572.translatedRoot
  t2 := Elkies28.K28Z036.datum573.translatedRoot
  exponent := Elkies28.K28Z036.datum571.exponent
  root0 := Elkies28.K28Z036.datum571.root
  root1 := Elkies28.K28Z036.datum572.root
  root2 := Elkies28.K28Z036.datum573.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147686)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83988, by decide⟩ ⟨83989, by decide⟩ ⟨83990, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147686) = [(83988, 2), (83989, 2), (83990, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum571 ∈ Elkies28.K28C419.rawData := by simp [Elkies28.K28C419.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum572 ∈ Elkies28.K28C419.rawData := by simp [Elkies28.K28C419.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum573 ∈ Elkies28.K28C419.rawData := by simp [Elkies28.K28C419.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum571 (mem419 Elkies28.K28Z036.datum571 hm0) ⟨83988, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum572 (mem419 Elkies28.K28Z036.datum572 hm1) ⟨83989, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum573 (mem419 Elkies28.K28Z036.datum573 hm2) ⟨83990, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147686

namespace Row147687
local instance : Fact (Nat.Prime 1076429) := ⟨Elkies28.K28Z036.datum575.prime⟩
noncomputable def split : SplitData 1076429 where
  t0 := Elkies28.K28Z036.datum575.translatedRoot
  t1 := Elkies28.K28Z036.datum576.translatedRoot
  t2 := Elkies28.K28Z036.datum577.translatedRoot
  exponent := Elkies28.K28Z036.datum575.exponent
  root0 := Elkies28.K28Z036.datum575.root
  root1 := Elkies28.K28Z036.datum576.root
  root2 := Elkies28.K28Z036.datum577.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147687)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83992, by decide⟩ ⟨83993, by decide⟩ ⟨83994, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147687) = [(83992, 2), (83993, 2), (83994, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum575 ∈ Elkies28.K28C419.rawData := by simp [Elkies28.K28C419.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum576 ∈ Elkies28.K28C419.rawData := by simp [Elkies28.K28C419.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum577 ∈ Elkies28.K28C419.rawData := by simp [Elkies28.K28C419.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum575 (mem419 Elkies28.K28Z036.datum575 hm0) ⟨83992, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum576 (mem419 Elkies28.K28Z036.datum576 hm1) ⟨83993, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum577 (mem419 Elkies28.K28Z036.datum577 hm2) ⟨83994, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147687

namespace Row147688
local instance : Fact (Nat.Prime 1076501) := ⟨Elkies28.K28Z036.datum581.prime⟩
noncomputable def split : SplitData 1076501 where
  t0 := Elkies28.K28Z036.datum581.translatedRoot
  t1 := Elkies28.K28Z036.datum582.translatedRoot
  t2 := Elkies28.K28Z036.datum583.translatedRoot
  exponent := Elkies28.K28Z036.datum581.exponent
  root0 := Elkies28.K28Z036.datum581.root
  root1 := Elkies28.K28Z036.datum582.root
  root2 := Elkies28.K28Z036.datum583.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147688)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨83998, by decide⟩ ⟨83999, by decide⟩ ⟨84000, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147688) = [(83998, 2), (83999, 2), (84000, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum581 ∈ Elkies28.K28C419.rawData := by simp [Elkies28.K28C419.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum582 ∈ Elkies28.K28C419.rawData := by simp [Elkies28.K28C419.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum583 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum581 (mem419 Elkies28.K28Z036.datum581 hm0) ⟨83998, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum582 (mem419 Elkies28.K28Z036.datum582 hm1) ⟨83999, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum583 (mem420 Elkies28.K28Z036.datum583 hm2) ⟨84000, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147688

namespace Row147689
local instance : Fact (Nat.Prime 1076587) := ⟨Elkies28.K28Z036.datum588.prime⟩
noncomputable def split : SplitData 1076587 where
  t0 := Elkies28.K28Z036.datum588.translatedRoot
  t1 := Elkies28.K28Z036.datum589.translatedRoot
  t2 := Elkies28.K28Z036.datum590.translatedRoot
  exponent := Elkies28.K28Z036.datum588.exponent
  root0 := Elkies28.K28Z036.datum588.root
  root1 := Elkies28.K28Z036.datum589.root
  root2 := Elkies28.K28Z036.datum590.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147689)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84005, by decide⟩ ⟨84006, by decide⟩ ⟨84007, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147689) = [(84005, 2), (84006, 2), (84007, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum588 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum589 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum590 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum588 (mem420 Elkies28.K28Z036.datum588 hm0) ⟨84005, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum589 (mem420 Elkies28.K28Z036.datum589 hm1) ⟨84006, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum590 (mem420 Elkies28.K28Z036.datum590 hm2) ⟨84007, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147689

namespace Row147690
local instance : Fact (Nat.Prime 1076611) := ⟨Elkies28.K28Z036.datum591.prime⟩
noncomputable def split : SplitData 1076611 where
  t0 := Elkies28.K28Z036.datum591.translatedRoot
  t1 := Elkies28.K28Z036.datum592.translatedRoot
  t2 := Elkies28.K28Z036.datum593.translatedRoot
  exponent := Elkies28.K28Z036.datum591.exponent
  root0 := Elkies28.K28Z036.datum591.root
  root1 := Elkies28.K28Z036.datum592.root
  root2 := Elkies28.K28Z036.datum593.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147690)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84008, by decide⟩ ⟨84009, by decide⟩ ⟨84010, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147690) = [(84008, 2), (84009, 2), (84010, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum591 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum592 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum593 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum591 (mem420 Elkies28.K28Z036.datum591 hm0) ⟨84008, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum592 (mem420 Elkies28.K28Z036.datum592 hm1) ⟨84009, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum593 (mem420 Elkies28.K28Z036.datum593 hm2) ⟨84010, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147690

namespace Row147691
local instance : Fact (Nat.Prime 1076639) := ⟨Elkies28.K28Z036.datum594.prime⟩
noncomputable def split : SplitData 1076639 where
  t0 := Elkies28.K28Z036.datum594.translatedRoot
  t1 := Elkies28.K28Z036.datum595.translatedRoot
  t2 := Elkies28.K28Z036.datum596.translatedRoot
  exponent := Elkies28.K28Z036.datum594.exponent
  root0 := Elkies28.K28Z036.datum594.root
  root1 := Elkies28.K28Z036.datum595.root
  root2 := Elkies28.K28Z036.datum596.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147691)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84011, by decide⟩ ⟨84012, by decide⟩ ⟨84013, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147691) = [(84011, 2), (84012, 2), (84013, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum594 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum595 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum596 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum594 (mem420 Elkies28.K28Z036.datum594 hm0) ⟨84011, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum595 (mem420 Elkies28.K28Z036.datum595 hm1) ⟨84012, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum596 (mem420 Elkies28.K28Z036.datum596 hm2) ⟨84013, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147691

namespace Row147692
local instance : Fact (Nat.Prime 1076821) := ⟨Elkies28.K28Z036.datum604.prime⟩
noncomputable def split : SplitData 1076821 where
  t0 := Elkies28.K28Z036.datum604.translatedRoot
  t1 := Elkies28.K28Z036.datum605.translatedRoot
  t2 := Elkies28.K28Z036.datum606.translatedRoot
  exponent := Elkies28.K28Z036.datum604.exponent
  root0 := Elkies28.K28Z036.datum604.root
  root1 := Elkies28.K28Z036.datum605.root
  root2 := Elkies28.K28Z036.datum606.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147692)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84021, by decide⟩ ⟨84022, by decide⟩ ⟨84023, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147692) = [(84021, 2), (84022, 2), (84023, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum604 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum605 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum606 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum604 (mem420 Elkies28.K28Z036.datum604 hm0) ⟨84021, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum605 (mem420 Elkies28.K28Z036.datum605 hm1) ⟨84022, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum606 (mem420 Elkies28.K28Z036.datum606 hm2) ⟨84023, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147692

namespace Row147693
local instance : Fact (Nat.Prime 1076879) := ⟨Elkies28.K28Z036.datum610.prime⟩
noncomputable def split : SplitData 1076879 where
  t0 := Elkies28.K28Z036.datum610.translatedRoot
  t1 := Elkies28.K28Z036.datum611.translatedRoot
  t2 := Elkies28.K28Z036.datum612.translatedRoot
  exponent := Elkies28.K28Z036.datum610.exponent
  root0 := Elkies28.K28Z036.datum610.root
  root1 := Elkies28.K28Z036.datum611.root
  root2 := Elkies28.K28Z036.datum612.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147693)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84027, by decide⟩ ⟨84028, by decide⟩ ⟨84029, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147693) = [(84027, 2), (84028, 2), (84029, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum610 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum611 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum612 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum610 (mem420 Elkies28.K28Z036.datum610 hm0) ⟨84027, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum611 (mem420 Elkies28.K28Z036.datum611 hm1) ⟨84028, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum612 (mem420 Elkies28.K28Z036.datum612 hm2) ⟨84029, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147693

namespace Row147694
local instance : Fact (Nat.Prime 1077079) := ⟨Elkies28.K28Z036.datum618.prime⟩
noncomputable def split : SplitData 1077079 where
  t0 := Elkies28.K28Z036.datum618.translatedRoot
  t1 := Elkies28.K28Z036.datum619.translatedRoot
  t2 := Elkies28.K28Z036.datum620.translatedRoot
  exponent := Elkies28.K28Z036.datum618.exponent
  root0 := Elkies28.K28Z036.datum618.root
  root1 := Elkies28.K28Z036.datum619.root
  root2 := Elkies28.K28Z036.datum620.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147694)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84035, by decide⟩ ⟨84036, by decide⟩ ⟨84037, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147694) = [(84035, 2), (84036, 2), (84037, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum618 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum619 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum620 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum618 (mem420 Elkies28.K28Z036.datum618 hm0) ⟨84035, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum619 (mem420 Elkies28.K28Z036.datum619 hm1) ⟨84036, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum620 (mem420 Elkies28.K28Z036.datum620 hm2) ⟨84037, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147694

namespace Row147695
local instance : Fact (Nat.Prime 1077533) := ⟨Elkies28.K28Z036.datum632.prime⟩
noncomputable def split : SplitData 1077533 where
  t0 := Elkies28.K28Z036.datum632.translatedRoot
  t1 := Elkies28.K28Z036.datum633.translatedRoot
  t2 := Elkies28.K28Z036.datum634.translatedRoot
  exponent := Elkies28.K28Z036.datum632.exponent
  root0 := Elkies28.K28Z036.datum632.root
  root1 := Elkies28.K28Z036.datum633.root
  root2 := Elkies28.K28Z036.datum634.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147695)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84049, by decide⟩ ⟨84050, by decide⟩ ⟨84051, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147695) = [(84049, 2), (84050, 2), (84051, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum632 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum633 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum634 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum632 (mem420 Elkies28.K28Z036.datum632 hm0) ⟨84049, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum633 (mem420 Elkies28.K28Z036.datum633 hm1) ⟨84050, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum634 (mem420 Elkies28.K28Z036.datum634 hm2) ⟨84051, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147695

namespace Row147696
local instance : Fact (Nat.Prime 1077541) := ⟨Elkies28.K28Z036.datum635.prime⟩
noncomputable def split : SplitData 1077541 where
  t0 := Elkies28.K28Z036.datum635.translatedRoot
  t1 := Elkies28.K28Z036.datum636.translatedRoot
  t2 := Elkies28.K28Z036.datum637.translatedRoot
  exponent := Elkies28.K28Z036.datum635.exponent
  root0 := Elkies28.K28Z036.datum635.root
  root1 := Elkies28.K28Z036.datum636.root
  root2 := Elkies28.K28Z036.datum637.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147696)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84052, by decide⟩ ⟨84053, by decide⟩ ⟨84054, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147696) = [(84052, 2), (84053, 2), (84054, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum635 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum636 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum637 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum635 (mem420 Elkies28.K28Z036.datum635 hm0) ⟨84052, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum636 (mem420 Elkies28.K28Z036.datum636 hm1) ⟨84053, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum637 (mem420 Elkies28.K28Z036.datum637 hm2) ⟨84054, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147696

namespace Row147697
local instance : Fact (Nat.Prime 1077563) := ⟨Elkies28.K28Z036.datum638.prime⟩
noncomputable def split : SplitData 1077563 where
  t0 := Elkies28.K28Z036.datum638.translatedRoot
  t1 := Elkies28.K28Z036.datum639.translatedRoot
  t2 := Elkies28.K28Z036.datum640.translatedRoot
  exponent := Elkies28.K28Z036.datum638.exponent
  root0 := Elkies28.K28Z036.datum638.root
  root1 := Elkies28.K28Z036.datum639.root
  root2 := Elkies28.K28Z036.datum640.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147697)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84055, by decide⟩ ⟨84056, by decide⟩ ⟨84057, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147697) = [(84055, 2), (84056, 2), (84057, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum638 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum639 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum640 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum638 (mem420 Elkies28.K28Z036.datum638 hm0) ⟨84055, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum639 (mem420 Elkies28.K28Z036.datum639 hm1) ⟨84056, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum640 (mem420 Elkies28.K28Z036.datum640 hm2) ⟨84057, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147697

namespace Row147698
local instance : Fact (Nat.Prime 1077641) := ⟨Elkies28.K28Z036.datum641.prime⟩
noncomputable def split : SplitData 1077641 where
  t0 := Elkies28.K28Z036.datum641.translatedRoot
  t1 := Elkies28.K28Z036.datum642.translatedRoot
  t2 := Elkies28.K28Z036.datum643.translatedRoot
  exponent := Elkies28.K28Z036.datum641.exponent
  root0 := Elkies28.K28Z036.datum641.root
  root1 := Elkies28.K28Z036.datum642.root
  root2 := Elkies28.K28Z036.datum643.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147698)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84058, by decide⟩ ⟨84059, by decide⟩ ⟨84060, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147698) = [(84058, 2), (84059, 2), (84060, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum641 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum642 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum643 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum641 (mem420 Elkies28.K28Z036.datum641 hm0) ⟨84058, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum642 (mem420 Elkies28.K28Z036.datum642 hm1) ⟨84059, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum643 (mem420 Elkies28.K28Z036.datum643 hm2) ⟨84060, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147698

namespace Row147699
local instance : Fact (Nat.Prime 1077743) := ⟨Elkies28.K28Z036.datum650.prime⟩
noncomputable def split : SplitData 1077743 where
  t0 := Elkies28.K28Z036.datum650.translatedRoot
  t1 := Elkies28.K28Z036.datum651.translatedRoot
  t2 := Elkies28.K28Z036.datum652.translatedRoot
  exponent := Elkies28.K28Z036.datum650.exponent
  root0 := Elkies28.K28Z036.datum650.root
  root1 := Elkies28.K28Z036.datum651.root
  root2 := Elkies28.K28Z036.datum652.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147699)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84067, by decide⟩ ⟨84068, by decide⟩ ⟨84069, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147699) = [(84067, 2), (84068, 2), (84069, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum650 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum651 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum652 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum650 (mem420 Elkies28.K28Z036.datum650 hm0) ⟨84067, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum651 (mem420 Elkies28.K28Z036.datum651 hm1) ⟨84068, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum652 (mem420 Elkies28.K28Z036.datum652 hm2) ⟨84069, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147699

namespace Row147700
local instance : Fact (Nat.Prime 1077751) := ⟨Elkies28.K28Z036.datum653.prime⟩
noncomputable def split : SplitData 1077751 where
  t0 := Elkies28.K28Z036.datum653.translatedRoot
  t1 := Elkies28.K28Z036.datum654.translatedRoot
  t2 := Elkies28.K28Z036.datum655.translatedRoot
  exponent := Elkies28.K28Z036.datum653.exponent
  root0 := Elkies28.K28Z036.datum653.root
  root1 := Elkies28.K28Z036.datum654.root
  root2 := Elkies28.K28Z036.datum655.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147700)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84070, by decide⟩ ⟨84071, by decide⟩ ⟨84072, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147700) = [(84070, 2), (84071, 2), (84072, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum653 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum654 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum655 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum653 (mem420 Elkies28.K28Z036.datum653 hm0) ⟨84070, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum654 (mem420 Elkies28.K28Z036.datum654 hm1) ⟨84071, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum655 (mem420 Elkies28.K28Z036.datum655 hm2) ⟨84072, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147700

namespace Row147701
local instance : Fact (Nat.Prime 1077793) := ⟨Elkies28.K28Z036.datum658.prime⟩
noncomputable def split : SplitData 1077793 where
  t0 := Elkies28.K28Z036.datum658.translatedRoot
  t1 := Elkies28.K28Z036.datum659.translatedRoot
  t2 := Elkies28.K28Z036.datum660.translatedRoot
  exponent := Elkies28.K28Z036.datum658.exponent
  root0 := Elkies28.K28Z036.datum658.root
  root1 := Elkies28.K28Z036.datum659.root
  root2 := Elkies28.K28Z036.datum660.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147701)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84075, by decide⟩ ⟨84076, by decide⟩ ⟨84077, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147701) = [(84075, 2), (84076, 2), (84077, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum658 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum659 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum660 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum658 (mem420 Elkies28.K28Z036.datum658 hm0) ⟨84075, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum659 (mem420 Elkies28.K28Z036.datum659 hm1) ⟨84076, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum660 (mem420 Elkies28.K28Z036.datum660 hm2) ⟨84077, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147701

namespace Row147702
local instance : Fact (Nat.Prime 1077997) := ⟨Elkies28.K28Z036.datum668.prime⟩
noncomputable def split : SplitData 1077997 where
  t0 := Elkies28.K28Z036.datum668.translatedRoot
  t1 := Elkies28.K28Z036.datum669.translatedRoot
  t2 := Elkies28.K28Z036.datum670.translatedRoot
  exponent := Elkies28.K28Z036.datum668.exponent
  root0 := Elkies28.K28Z036.datum668.root
  root1 := Elkies28.K28Z036.datum669.root
  root2 := Elkies28.K28Z036.datum670.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147702)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84085, by decide⟩ ⟨84086, by decide⟩ ⟨84087, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147702) = [(84085, 2), (84086, 2), (84087, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum668 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum669 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum670 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum668 (mem420 Elkies28.K28Z036.datum668 hm0) ⟨84085, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum669 (mem420 Elkies28.K28Z036.datum669 hm1) ⟨84086, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum670 (mem420 Elkies28.K28Z036.datum670 hm2) ⟨84087, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147702

namespace Row147703
local instance : Fact (Nat.Prime 1078043) := ⟨Elkies28.K28Z036.datum674.prime⟩
noncomputable def split : SplitData 1078043 where
  t0 := Elkies28.K28Z036.datum674.translatedRoot
  t1 := Elkies28.K28Z036.datum675.translatedRoot
  t2 := Elkies28.K28Z036.datum676.translatedRoot
  exponent := Elkies28.K28Z036.datum674.exponent
  root0 := Elkies28.K28Z036.datum674.root
  root1 := Elkies28.K28Z036.datum675.root
  root2 := Elkies28.K28Z036.datum676.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147703)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84091, by decide⟩ ⟨84092, by decide⟩ ⟨84093, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147703) = [(84091, 2), (84092, 2), (84093, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum674 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum675 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum676 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum674 (mem420 Elkies28.K28Z036.datum674 hm0) ⟨84091, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum675 (mem420 Elkies28.K28Z036.datum675 hm1) ⟨84092, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum676 (mem420 Elkies28.K28Z036.datum676 hm2) ⟨84093, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147703

namespace Row147704
local instance : Fact (Nat.Prime 1078127) := ⟨Elkies28.K28Z036.datum679.prime⟩
noncomputable def split : SplitData 1078127 where
  t0 := Elkies28.K28Z036.datum679.translatedRoot
  t1 := Elkies28.K28Z036.datum680.translatedRoot
  t2 := Elkies28.K28Z036.datum681.translatedRoot
  exponent := Elkies28.K28Z036.datum679.exponent
  root0 := Elkies28.K28Z036.datum679.root
  root1 := Elkies28.K28Z036.datum680.root
  root2 := Elkies28.K28Z036.datum681.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147704)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84096, by decide⟩ ⟨84097, by decide⟩ ⟨84098, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147704) = [(84096, 2), (84097, 2), (84098, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum679 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum680 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum681 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum679 (mem420 Elkies28.K28Z036.datum679 hm0) ⟨84096, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum680 (mem420 Elkies28.K28Z036.datum680 hm1) ⟨84097, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum681 (mem420 Elkies28.K28Z036.datum681 hm2) ⟨84098, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147704

namespace Row147705
local instance : Fact (Nat.Prime 1078159) := ⟨Elkies28.K28Z036.datum684.prime⟩
noncomputable def split : SplitData 1078159 where
  t0 := Elkies28.K28Z036.datum684.translatedRoot
  t1 := Elkies28.K28Z036.datum685.translatedRoot
  t2 := Elkies28.K28Z036.datum686.translatedRoot
  exponent := Elkies28.K28Z036.datum684.exponent
  root0 := Elkies28.K28Z036.datum684.root
  root1 := Elkies28.K28Z036.datum685.root
  root2 := Elkies28.K28Z036.datum686.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147705)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84101, by decide⟩ ⟨84102, by decide⟩ ⟨84103, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147705) = [(84101, 2), (84102, 2), (84103, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum684 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum685 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum686 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum684 (mem420 Elkies28.K28Z036.datum684 hm0) ⟨84101, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum685 (mem420 Elkies28.K28Z036.datum685 hm1) ⟨84102, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum686 (mem420 Elkies28.K28Z036.datum686 hm2) ⟨84103, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147705

namespace Row147706
local instance : Fact (Nat.Prime 1078247) := ⟨Elkies28.K28Z036.datum690.prime⟩
noncomputable def split : SplitData 1078247 where
  t0 := Elkies28.K28Z036.datum690.translatedRoot
  t1 := Elkies28.K28Z036.datum691.translatedRoot
  t2 := Elkies28.K28Z036.datum692.translatedRoot
  exponent := Elkies28.K28Z036.datum690.exponent
  root0 := Elkies28.K28Z036.datum690.root
  root1 := Elkies28.K28Z036.datum691.root
  root2 := Elkies28.K28Z036.datum692.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147706)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84107, by decide⟩ ⟨84108, by decide⟩ ⟨84109, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147706) = [(84107, 2), (84108, 2), (84109, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum690 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum691 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum692 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum690 (mem420 Elkies28.K28Z036.datum690 hm0) ⟨84107, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum691 (mem420 Elkies28.K28Z036.datum691 hm1) ⟨84108, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum692 (mem420 Elkies28.K28Z036.datum692 hm2) ⟨84109, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147706

namespace Row147707
local instance : Fact (Nat.Prime 1078417) := ⟨Elkies28.K28Z036.datum699.prime⟩
noncomputable def split : SplitData 1078417 where
  t0 := Elkies28.K28Z036.datum699.translatedRoot
  t1 := Elkies28.K28Z036.datum700.translatedRoot
  t2 := Elkies28.K28Z036.datum701.translatedRoot
  exponent := Elkies28.K28Z036.datum699.exponent
  root0 := Elkies28.K28Z036.datum699.root
  root1 := Elkies28.K28Z036.datum700.root
  root2 := Elkies28.K28Z036.datum701.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147707)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84116, by decide⟩ ⟨84117, by decide⟩ ⟨84118, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147707) = [(84116, 2), (84117, 2), (84118, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum699 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum700 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum701 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum699 (mem420 Elkies28.K28Z036.datum699 hm0) ⟨84116, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum700 (mem420 Elkies28.K28Z036.datum700 hm1) ⟨84117, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum701 (mem420 Elkies28.K28Z036.datum701 hm2) ⟨84118, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147707

namespace Row147708
local instance : Fact (Nat.Prime 1078471) := ⟨Elkies28.K28Z036.datum702.prime⟩
noncomputable def split : SplitData 1078471 where
  t0 := Elkies28.K28Z036.datum702.translatedRoot
  t1 := Elkies28.K28Z036.datum703.translatedRoot
  t2 := Elkies28.K28Z036.datum704.translatedRoot
  exponent := Elkies28.K28Z036.datum702.exponent
  root0 := Elkies28.K28Z036.datum702.root
  root1 := Elkies28.K28Z036.datum703.root
  root2 := Elkies28.K28Z036.datum704.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147708)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84119, by decide⟩ ⟨84120, by decide⟩ ⟨84121, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147708) = [(84119, 2), (84120, 2), (84121, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum702 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum703 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum704 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum702 (mem420 Elkies28.K28Z036.datum702 hm0) ⟨84119, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum703 (mem420 Elkies28.K28Z036.datum703 hm1) ⟨84120, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum704 (mem420 Elkies28.K28Z036.datum704 hm2) ⟨84121, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147708

namespace Row147709
local instance : Fact (Nat.Prime 1078507) := ⟨Elkies28.K28Z036.datum706.prime⟩
noncomputable def split : SplitData 1078507 where
  t0 := Elkies28.K28Z036.datum706.translatedRoot
  t1 := Elkies28.K28Z036.datum707.translatedRoot
  t2 := Elkies28.K28Z036.datum708.translatedRoot
  exponent := Elkies28.K28Z036.datum706.exponent
  root0 := Elkies28.K28Z036.datum706.root
  root1 := Elkies28.K28Z036.datum707.root
  root2 := Elkies28.K28Z036.datum708.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147709)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84123, by decide⟩ ⟨84124, by decide⟩ ⟨84125, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147709) = [(84123, 2), (84124, 2), (84125, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum706 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum707 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum708 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum706 (mem420 Elkies28.K28Z036.datum706 hm0) ⟨84123, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum707 (mem420 Elkies28.K28Z036.datum707 hm1) ⟨84124, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum708 (mem420 Elkies28.K28Z036.datum708 hm2) ⟨84125, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147709

namespace Row147710
local instance : Fact (Nat.Prime 1078681) := ⟨Elkies28.K28Z036.datum713.prime⟩
noncomputable def split : SplitData 1078681 where
  t0 := Elkies28.K28Z036.datum713.translatedRoot
  t1 := Elkies28.K28Z036.datum714.translatedRoot
  t2 := Elkies28.K28Z036.datum715.translatedRoot
  exponent := Elkies28.K28Z036.datum713.exponent
  root0 := Elkies28.K28Z036.datum713.root
  root1 := Elkies28.K28Z036.datum714.root
  root2 := Elkies28.K28Z036.datum715.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147710)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84130, by decide⟩ ⟨84131, by decide⟩ ⟨84132, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147710) = [(84130, 2), (84131, 2), (84132, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum713 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum714 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum715 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum713 (mem420 Elkies28.K28Z036.datum713 hm0) ⟨84130, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum714 (mem420 Elkies28.K28Z036.datum714 hm1) ⟨84131, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum715 (mem420 Elkies28.K28Z036.datum715 hm2) ⟨84132, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147710

namespace Row147711
local instance : Fact (Nat.Prime 1078691) := ⟨Elkies28.K28Z036.datum716.prime⟩
noncomputable def split : SplitData 1078691 where
  t0 := Elkies28.K28Z036.datum716.translatedRoot
  t1 := Elkies28.K28Z036.datum717.translatedRoot
  t2 := Elkies28.K28Z036.datum718.translatedRoot
  exponent := Elkies28.K28Z036.datum716.exponent
  root0 := Elkies28.K28Z036.datum716.root
  root1 := Elkies28.K28Z036.datum717.root
  root2 := Elkies28.K28Z036.datum718.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147711)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84133, by decide⟩ ⟨84134, by decide⟩ ⟨84135, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147711) = [(84133, 2), (84134, 2), (84135, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum716 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum717 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum718 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum716 (mem420 Elkies28.K28Z036.datum716 hm0) ⟨84133, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum717 (mem420 Elkies28.K28Z036.datum717 hm1) ⟨84134, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum718 (mem420 Elkies28.K28Z036.datum718 hm2) ⟨84135, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147711

namespace Row147712
local instance : Fact (Nat.Prime 1078757) := ⟨Elkies28.K28Z036.datum722.prime⟩
noncomputable def split : SplitData 1078757 where
  t0 := Elkies28.K28Z036.datum722.translatedRoot
  t1 := Elkies28.K28Z036.datum723.translatedRoot
  t2 := Elkies28.K28Z036.datum724.translatedRoot
  exponent := Elkies28.K28Z036.datum722.exponent
  root0 := Elkies28.K28Z036.datum722.root
  root1 := Elkies28.K28Z036.datum723.root
  root2 := Elkies28.K28Z036.datum724.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147712)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84139, by decide⟩ ⟨84140, by decide⟩ ⟨84141, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147712) = [(84139, 2), (84140, 2), (84141, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum722 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum723 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum724 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum722 (mem420 Elkies28.K28Z036.datum722 hm0) ⟨84139, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum723 (mem420 Elkies28.K28Z036.datum723 hm1) ⟨84140, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum724 (mem420 Elkies28.K28Z036.datum724 hm2) ⟨84141, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147712

namespace Row147713
local instance : Fact (Nat.Prime 1078813) := ⟨Elkies28.K28Z036.datum726.prime⟩
noncomputable def split : SplitData 1078813 where
  t0 := Elkies28.K28Z036.datum726.translatedRoot
  t1 := Elkies28.K28Z036.datum727.translatedRoot
  t2 := Elkies28.K28Z036.datum728.translatedRoot
  exponent := Elkies28.K28Z036.datum726.exponent
  root0 := Elkies28.K28Z036.datum726.root
  root1 := Elkies28.K28Z036.datum727.root
  root2 := Elkies28.K28Z036.datum728.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147713)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84143, by decide⟩ ⟨84144, by decide⟩ ⟨84145, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147713) = [(84143, 2), (84144, 2), (84145, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum726 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum727 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum728 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum726 (mem420 Elkies28.K28Z036.datum726 hm0) ⟨84143, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum727 (mem420 Elkies28.K28Z036.datum727 hm1) ⟨84144, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum728 (mem420 Elkies28.K28Z036.datum728 hm2) ⟨84145, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147713

namespace Row147714
local instance : Fact (Nat.Prime 1078841) := ⟨Elkies28.K28Z036.datum729.prime⟩
noncomputable def split : SplitData 1078841 where
  t0 := Elkies28.K28Z036.datum729.translatedRoot
  t1 := Elkies28.K28Z036.datum730.translatedRoot
  t2 := Elkies28.K28Z036.datum731.translatedRoot
  exponent := Elkies28.K28Z036.datum729.exponent
  root0 := Elkies28.K28Z036.datum729.root
  root1 := Elkies28.K28Z036.datum730.root
  root2 := Elkies28.K28Z036.datum731.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147714)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84146, by decide⟩ ⟨84147, by decide⟩ ⟨84148, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147714) = [(84146, 2), (84147, 2), (84148, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum729 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum730 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum731 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum729 (mem420 Elkies28.K28Z036.datum729 hm0) ⟨84146, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum730 (mem420 Elkies28.K28Z036.datum730 hm1) ⟨84147, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum731 (mem420 Elkies28.K28Z036.datum731 hm2) ⟨84148, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147714

namespace Row147715
local instance : Fact (Nat.Prime 1078879) := ⟨Elkies28.K28Z036.datum733.prime⟩
noncomputable def split : SplitData 1078879 where
  t0 := Elkies28.K28Z036.datum733.translatedRoot
  t1 := Elkies28.K28Z036.datum734.translatedRoot
  t2 := Elkies28.K28Z036.datum735.translatedRoot
  exponent := Elkies28.K28Z036.datum733.exponent
  root0 := Elkies28.K28Z036.datum733.root
  root1 := Elkies28.K28Z036.datum734.root
  root2 := Elkies28.K28Z036.datum735.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147715)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84150, by decide⟩ ⟨84151, by decide⟩ ⟨84152, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147715) = [(84150, 2), (84151, 2), (84152, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum733 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum734 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum735 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum733 (mem420 Elkies28.K28Z036.datum733 hm0) ⟨84150, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum734 (mem420 Elkies28.K28Z036.datum734 hm1) ⟨84151, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum735 (mem420 Elkies28.K28Z036.datum735 hm2) ⟨84152, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147715

namespace Row147716
local instance : Fact (Nat.Prime 1079077) := ⟨Elkies28.K28Z036.datum745.prime⟩
noncomputable def split : SplitData 1079077 where
  t0 := Elkies28.K28Z036.datum745.translatedRoot
  t1 := Elkies28.K28Z036.datum746.translatedRoot
  t2 := Elkies28.K28Z036.datum747.translatedRoot
  exponent := Elkies28.K28Z036.datum745.exponent
  root0 := Elkies28.K28Z036.datum745.root
  root1 := Elkies28.K28Z036.datum746.root
  root2 := Elkies28.K28Z036.datum747.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147716)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84162, by decide⟩ ⟨84163, by decide⟩ ⟨84164, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147716) = [(84162, 2), (84163, 2), (84164, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum745 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum746 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum747 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum745 (mem420 Elkies28.K28Z036.datum745 hm0) ⟨84162, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum746 (mem420 Elkies28.K28Z036.datum746 hm1) ⟨84163, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum747 (mem420 Elkies28.K28Z036.datum747 hm2) ⟨84164, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147716

namespace Row147717
local instance : Fact (Nat.Prime 1079107) := ⟨Elkies28.K28Z036.datum749.prime⟩
noncomputable def split : SplitData 1079107 where
  t0 := Elkies28.K28Z036.datum749.translatedRoot
  t1 := Elkies28.K28Z036.datum750.translatedRoot
  t2 := Elkies28.K28Z036.datum751.translatedRoot
  exponent := Elkies28.K28Z036.datum749.exponent
  root0 := Elkies28.K28Z036.datum749.root
  root1 := Elkies28.K28Z036.datum750.root
  root2 := Elkies28.K28Z036.datum751.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147717)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84166, by decide⟩ ⟨84167, by decide⟩ ⟨84168, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147717) = [(84166, 2), (84167, 2), (84168, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum749 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum750 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum751 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum749 (mem420 Elkies28.K28Z036.datum749 hm0) ⟨84166, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum750 (mem420 Elkies28.K28Z036.datum750 hm1) ⟨84167, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum751 (mem420 Elkies28.K28Z036.datum751 hm2) ⟨84168, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147717

namespace Row147718
local instance : Fact (Nat.Prime 1079123) := ⟨Elkies28.K28Z036.datum752.prime⟩
noncomputable def split : SplitData 1079123 where
  t0 := Elkies28.K28Z036.datum752.translatedRoot
  t1 := Elkies28.K28Z036.datum753.translatedRoot
  t2 := Elkies28.K28Z036.datum754.translatedRoot
  exponent := Elkies28.K28Z036.datum752.exponent
  root0 := Elkies28.K28Z036.datum752.root
  root1 := Elkies28.K28Z036.datum753.root
  root2 := Elkies28.K28Z036.datum754.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147718)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84169, by decide⟩ ⟨84170, by decide⟩ ⟨84171, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147718) = [(84169, 2), (84170, 2), (84171, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum752 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum753 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum754 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum752 (mem420 Elkies28.K28Z036.datum752 hm0) ⟨84169, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum753 (mem420 Elkies28.K28Z036.datum753 hm1) ⟨84170, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum754 (mem420 Elkies28.K28Z036.datum754 hm2) ⟨84171, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147718

namespace Row147719
local instance : Fact (Nat.Prime 1079173) := ⟨Elkies28.K28Z036.datum756.prime⟩
noncomputable def split : SplitData 1079173 where
  t0 := Elkies28.K28Z036.datum756.translatedRoot
  t1 := Elkies28.K28Z036.datum757.translatedRoot
  t2 := Elkies28.K28Z036.datum758.translatedRoot
  exponent := Elkies28.K28Z036.datum756.exponent
  root0 := Elkies28.K28Z036.datum756.root
  root1 := Elkies28.K28Z036.datum757.root
  root2 := Elkies28.K28Z036.datum758.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147719)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84173, by decide⟩ ⟨84174, by decide⟩ ⟨84175, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147719) = [(84173, 2), (84174, 2), (84175, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum756 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum757 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum758 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum756 (mem420 Elkies28.K28Z036.datum756 hm0) ⟨84173, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum757 (mem420 Elkies28.K28Z036.datum757 hm1) ⟨84174, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum758 (mem420 Elkies28.K28Z036.datum758 hm2) ⟨84175, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147719

namespace Row147720
local instance : Fact (Nat.Prime 1079213) := ⟨Elkies28.K28Z036.datum760.prime⟩
noncomputable def split : SplitData 1079213 where
  t0 := Elkies28.K28Z036.datum760.translatedRoot
  t1 := Elkies28.K28Z036.datum761.translatedRoot
  t2 := Elkies28.K28Z036.datum762.translatedRoot
  exponent := Elkies28.K28Z036.datum760.exponent
  root0 := Elkies28.K28Z036.datum760.root
  root1 := Elkies28.K28Z036.datum761.root
  root2 := Elkies28.K28Z036.datum762.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147720)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84177, by decide⟩ ⟨84178, by decide⟩ ⟨84179, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147720) = [(84177, 2), (84178, 2), (84179, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum760 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum761 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum762 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum760 (mem420 Elkies28.K28Z036.datum760 hm0) ⟨84177, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum761 (mem420 Elkies28.K28Z036.datum761 hm1) ⟨84178, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum762 (mem420 Elkies28.K28Z036.datum762 hm2) ⟨84179, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147720

namespace Row147721
local instance : Fact (Nat.Prime 1079251) := ⟨Elkies28.K28Z036.datum765.prime⟩
noncomputable def split : SplitData 1079251 where
  t0 := Elkies28.K28Z036.datum765.translatedRoot
  t1 := Elkies28.K28Z036.datum766.translatedRoot
  t2 := Elkies28.K28Z036.datum767.translatedRoot
  exponent := Elkies28.K28Z036.datum765.exponent
  root0 := Elkies28.K28Z036.datum765.root
  root1 := Elkies28.K28Z036.datum766.root
  root2 := Elkies28.K28Z036.datum767.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147721)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84182, by decide⟩ ⟨84183, by decide⟩ ⟨84184, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147721) = [(84182, 2), (84183, 2), (84184, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum765 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum766 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum767 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum765 (mem420 Elkies28.K28Z036.datum765 hm0) ⟨84182, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum766 (mem420 Elkies28.K28Z036.datum766 hm1) ⟨84183, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum767 (mem420 Elkies28.K28Z036.datum767 hm2) ⟨84184, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147721

namespace Row147722
local instance : Fact (Nat.Prime 1079291) := ⟨Elkies28.K28Z036.datum768.prime⟩
noncomputable def split : SplitData 1079291 where
  t0 := Elkies28.K28Z036.datum768.translatedRoot
  t1 := Elkies28.K28Z036.datum769.translatedRoot
  t2 := Elkies28.K28Z036.datum770.translatedRoot
  exponent := Elkies28.K28Z036.datum768.exponent
  root0 := Elkies28.K28Z036.datum768.root
  root1 := Elkies28.K28Z036.datum769.root
  root2 := Elkies28.K28Z036.datum770.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147722)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84185, by decide⟩ ⟨84186, by decide⟩ ⟨84187, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147722) = [(84185, 2), (84186, 2), (84187, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum768 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum769 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum770 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum768 (mem420 Elkies28.K28Z036.datum768 hm0) ⟨84185, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum769 (mem420 Elkies28.K28Z036.datum769 hm1) ⟨84186, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum770 (mem420 Elkies28.K28Z036.datum770 hm2) ⟨84187, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147722

namespace Row147723
local instance : Fact (Nat.Prime 1079359) := ⟨Elkies28.K28Z036.datum776.prime⟩
noncomputable def split : SplitData 1079359 where
  t0 := Elkies28.K28Z036.datum776.translatedRoot
  t1 := Elkies28.K28Z036.datum777.translatedRoot
  t2 := Elkies28.K28Z036.datum778.translatedRoot
  exponent := Elkies28.K28Z036.datum776.exponent
  root0 := Elkies28.K28Z036.datum776.root
  root1 := Elkies28.K28Z036.datum777.root
  root2 := Elkies28.K28Z036.datum778.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147723)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84193, by decide⟩ ⟨84194, by decide⟩ ⟨84195, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147723) = [(84193, 2), (84194, 2), (84195, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum776 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum777 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum778 ∈ Elkies28.K28C420.rawData := by simp [Elkies28.K28C420.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum776 (mem420 Elkies28.K28Z036.datum776 hm0) ⟨84193, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum777 (mem420 Elkies28.K28Z036.datum777 hm1) ⟨84194, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum778 (mem420 Elkies28.K28Z036.datum778 hm2) ⟨84195, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147723

namespace Row147724
local instance : Fact (Nat.Prime 1079539) := ⟨Elkies28.K28Z036.datum787.prime⟩
noncomputable def split : SplitData 1079539 where
  t0 := Elkies28.K28Z036.datum787.translatedRoot
  t1 := Elkies28.K28Z036.datum788.translatedRoot
  t2 := Elkies28.K28Z036.datum789.translatedRoot
  exponent := Elkies28.K28Z036.datum787.exponent
  root0 := Elkies28.K28Z036.datum787.root
  root1 := Elkies28.K28Z036.datum788.root
  root2 := Elkies28.K28Z036.datum789.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147724)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84204, by decide⟩ ⟨84205, by decide⟩ ⟨84206, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147724) = [(84204, 2), (84205, 2), (84206, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum787 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum788 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum789 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum787 (mem421 Elkies28.K28Z036.datum787 hm0) ⟨84204, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum788 (mem421 Elkies28.K28Z036.datum788 hm1) ⟨84205, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum789 (mem421 Elkies28.K28Z036.datum789 hm2) ⟨84206, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147724

namespace Row147725
local instance : Fact (Nat.Prime 1079621) := ⟨Elkies28.K28Z036.datum791.prime⟩
noncomputable def split : SplitData 1079621 where
  t0 := Elkies28.K28Z036.datum791.translatedRoot
  t1 := Elkies28.K28Z036.datum792.translatedRoot
  t2 := Elkies28.K28Z036.datum793.translatedRoot
  exponent := Elkies28.K28Z036.datum791.exponent
  root0 := Elkies28.K28Z036.datum791.root
  root1 := Elkies28.K28Z036.datum792.root
  root2 := Elkies28.K28Z036.datum793.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147725)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84208, by decide⟩ ⟨84209, by decide⟩ ⟨84210, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147725) = [(84208, 2), (84209, 2), (84210, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum791 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum792 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum793 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum791 (mem421 Elkies28.K28Z036.datum791 hm0) ⟨84208, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum792 (mem421 Elkies28.K28Z036.datum792 hm1) ⟨84209, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum793 (mem421 Elkies28.K28Z036.datum793 hm2) ⟨84210, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147725

namespace Row147726
local instance : Fact (Nat.Prime 1079681) := ⟨Elkies28.K28Z036.datum797.prime⟩
noncomputable def split : SplitData 1079681 where
  t0 := Elkies28.K28Z036.datum797.translatedRoot
  t1 := Elkies28.K28Z036.datum798.translatedRoot
  t2 := Elkies28.K28Z036.datum799.translatedRoot
  exponent := Elkies28.K28Z036.datum797.exponent
  root0 := Elkies28.K28Z036.datum797.root
  root1 := Elkies28.K28Z036.datum798.root
  root2 := Elkies28.K28Z036.datum799.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147726)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84214, by decide⟩ ⟨84215, by decide⟩ ⟨84216, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147726) = [(84214, 2), (84215, 2), (84216, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum797 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum798 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum799 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum797 (mem421 Elkies28.K28Z036.datum797 hm0) ⟨84214, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum798 (mem421 Elkies28.K28Z036.datum798 hm1) ⟨84215, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum799 (mem421 Elkies28.K28Z036.datum799 hm2) ⟨84216, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147726

namespace Row147727
local instance : Fact (Nat.Prime 1079809) := ⟨Elkies28.K28Z036.datum806.prime⟩
noncomputable def split : SplitData 1079809 where
  t0 := Elkies28.K28Z036.datum806.translatedRoot
  t1 := Elkies28.K28Z036.datum807.translatedRoot
  t2 := Elkies28.K28Z036.datum808.translatedRoot
  exponent := Elkies28.K28Z036.datum806.exponent
  root0 := Elkies28.K28Z036.datum806.root
  root1 := Elkies28.K28Z036.datum807.root
  root2 := Elkies28.K28Z036.datum808.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147727)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84223, by decide⟩ ⟨84224, by decide⟩ ⟨84225, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147727) = [(84223, 2), (84224, 2), (84225, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum806 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum807 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum808 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum806 (mem421 Elkies28.K28Z036.datum806 hm0) ⟨84223, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum807 (mem421 Elkies28.K28Z036.datum807 hm1) ⟨84224, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum808 (mem421 Elkies28.K28Z036.datum808 hm2) ⟨84225, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147727

namespace Row147728
local instance : Fact (Nat.Prime 1079821) := ⟨Elkies28.K28Z036.datum809.prime⟩
noncomputable def split : SplitData 1079821 where
  t0 := Elkies28.K28Z036.datum809.translatedRoot
  t1 := Elkies28.K28Z036.datum810.translatedRoot
  t2 := Elkies28.K28Z036.datum811.translatedRoot
  exponent := Elkies28.K28Z036.datum809.exponent
  root0 := Elkies28.K28Z036.datum809.root
  root1 := Elkies28.K28Z036.datum810.root
  root2 := Elkies28.K28Z036.datum811.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147728)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84226, by decide⟩ ⟨84227, by decide⟩ ⟨84228, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147728) = [(84226, 2), (84227, 2), (84228, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum809 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum810 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum811 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum809 (mem421 Elkies28.K28Z036.datum809 hm0) ⟨84226, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum810 (mem421 Elkies28.K28Z036.datum810 hm1) ⟨84227, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum811 (mem421 Elkies28.K28Z036.datum811 hm2) ⟨84228, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147728

namespace Row147729
local instance : Fact (Nat.Prime 1079861) := ⟨Elkies28.K28Z036.datum813.prime⟩
noncomputable def split : SplitData 1079861 where
  t0 := Elkies28.K28Z036.datum813.translatedRoot
  t1 := Elkies28.K28Z036.datum814.translatedRoot
  t2 := Elkies28.K28Z036.datum815.translatedRoot
  exponent := Elkies28.K28Z036.datum813.exponent
  root0 := Elkies28.K28Z036.datum813.root
  root1 := Elkies28.K28Z036.datum814.root
  root2 := Elkies28.K28Z036.datum815.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147729)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84230, by decide⟩ ⟨84231, by decide⟩ ⟨84232, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147729) = [(84230, 2), (84231, 2), (84232, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum813 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum814 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum815 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum813 (mem421 Elkies28.K28Z036.datum813 hm0) ⟨84230, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum814 (mem421 Elkies28.K28Z036.datum814 hm1) ⟨84231, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum815 (mem421 Elkies28.K28Z036.datum815 hm2) ⟨84232, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147729

namespace Row147730
local instance : Fact (Nat.Prime 1079879) := ⟨Elkies28.K28Z036.datum817.prime⟩
noncomputable def split : SplitData 1079879 where
  t0 := Elkies28.K28Z036.datum817.translatedRoot
  t1 := Elkies28.K28Z036.datum818.translatedRoot
  t2 := Elkies28.K28Z036.datum819.translatedRoot
  exponent := Elkies28.K28Z036.datum817.exponent
  root0 := Elkies28.K28Z036.datum817.root
  root1 := Elkies28.K28Z036.datum818.root
  root2 := Elkies28.K28Z036.datum819.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147730)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84234, by decide⟩ ⟨84235, by decide⟩ ⟨84236, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147730) = [(84234, 2), (84235, 2), (84236, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum817 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum818 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum819 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum817 (mem421 Elkies28.K28Z036.datum817 hm0) ⟨84234, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum818 (mem421 Elkies28.K28Z036.datum818 hm1) ⟨84235, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum819 (mem421 Elkies28.K28Z036.datum819 hm2) ⟨84236, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147730

namespace Row147731
local instance : Fact (Nat.Prime 1079929) := ⟨Elkies28.K28Z036.datum822.prime⟩
noncomputable def split : SplitData 1079929 where
  t0 := Elkies28.K28Z036.datum822.translatedRoot
  t1 := Elkies28.K28Z036.datum823.translatedRoot
  t2 := Elkies28.K28Z036.datum824.translatedRoot
  exponent := Elkies28.K28Z036.datum822.exponent
  root0 := Elkies28.K28Z036.datum822.root
  root1 := Elkies28.K28Z036.datum823.root
  root2 := Elkies28.K28Z036.datum824.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147731)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84239, by decide⟩ ⟨84240, by decide⟩ ⟨84241, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147731) = [(84239, 2), (84240, 2), (84241, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum822 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum823 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum824 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum822 (mem421 Elkies28.K28Z036.datum822 hm0) ⟨84239, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum823 (mem421 Elkies28.K28Z036.datum823 hm1) ⟨84240, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum824 (mem421 Elkies28.K28Z036.datum824 hm2) ⟨84241, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147731

namespace Row147732
local instance : Fact (Nat.Prime 1079983) := ⟨Elkies28.K28Z036.datum827.prime⟩
noncomputable def split : SplitData 1079983 where
  t0 := Elkies28.K28Z036.datum827.translatedRoot
  t1 := Elkies28.K28Z036.datum828.translatedRoot
  t2 := Elkies28.K28Z036.datum829.translatedRoot
  exponent := Elkies28.K28Z036.datum827.exponent
  root0 := Elkies28.K28Z036.datum827.root
  root1 := Elkies28.K28Z036.datum828.root
  root2 := Elkies28.K28Z036.datum829.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147732)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84244, by decide⟩ ⟨84245, by decide⟩ ⟨84246, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147732) = [(84244, 2), (84245, 2), (84246, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum827 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum828 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum829 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum827 (mem421 Elkies28.K28Z036.datum827 hm0) ⟨84244, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum828 (mem421 Elkies28.K28Z036.datum828 hm1) ⟨84245, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum829 (mem421 Elkies28.K28Z036.datum829 hm2) ⟨84246, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147732

namespace Row147733
local instance : Fact (Nat.Prime 1079999) := ⟨Elkies28.K28Z036.datum831.prime⟩
noncomputable def split : SplitData 1079999 where
  t0 := Elkies28.K28Z036.datum831.translatedRoot
  t1 := Elkies28.K28Z036.datum832.translatedRoot
  t2 := Elkies28.K28Z036.datum833.translatedRoot
  exponent := Elkies28.K28Z036.datum831.exponent
  root0 := Elkies28.K28Z036.datum831.root
  root1 := Elkies28.K28Z036.datum832.root
  root2 := Elkies28.K28Z036.datum833.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147733)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84248, by decide⟩ ⟨84249, by decide⟩ ⟨84250, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147733) = [(84248, 2), (84249, 2), (84250, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum831 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum832 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum833 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum831 (mem421 Elkies28.K28Z036.datum831 hm0) ⟨84248, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum832 (mem421 Elkies28.K28Z036.datum832 hm1) ⟨84249, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum833 (mem421 Elkies28.K28Z036.datum833 hm2) ⟨84250, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147733

namespace Row147734
local instance : Fact (Nat.Prime 1080049) := ⟨Elkies28.K28Z036.datum836.prime⟩
noncomputable def split : SplitData 1080049 where
  t0 := Elkies28.K28Z036.datum836.translatedRoot
  t1 := Elkies28.K28Z036.datum837.translatedRoot
  t2 := Elkies28.K28Z036.datum838.translatedRoot
  exponent := Elkies28.K28Z036.datum836.exponent
  root0 := Elkies28.K28Z036.datum836.root
  root1 := Elkies28.K28Z036.datum837.root
  root2 := Elkies28.K28Z036.datum838.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147734)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84253, by decide⟩ ⟨84254, by decide⟩ ⟨84255, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147734) = [(84253, 2), (84254, 2), (84255, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum836 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum837 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum838 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum836 (mem421 Elkies28.K28Z036.datum836 hm0) ⟨84253, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum837 (mem421 Elkies28.K28Z036.datum837 hm1) ⟨84254, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum838 (mem421 Elkies28.K28Z036.datum838 hm2) ⟨84255, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147734

namespace Row147735
local instance : Fact (Nat.Prime 1080251) := ⟨Elkies28.K28Z036.datum847.prime⟩
noncomputable def split : SplitData 1080251 where
  t0 := Elkies28.K28Z036.datum847.translatedRoot
  t1 := Elkies28.K28Z036.datum848.translatedRoot
  t2 := Elkies28.K28Z036.datum849.translatedRoot
  exponent := Elkies28.K28Z036.datum847.exponent
  root0 := Elkies28.K28Z036.datum847.root
  root1 := Elkies28.K28Z036.datum848.root
  root2 := Elkies28.K28Z036.datum849.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147735)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84264, by decide⟩ ⟨84265, by decide⟩ ⟨84266, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147735) = [(84264, 2), (84265, 2), (84266, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum847 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum848 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum849 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum847 (mem421 Elkies28.K28Z036.datum847 hm0) ⟨84264, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum848 (mem421 Elkies28.K28Z036.datum848 hm1) ⟨84265, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum849 (mem421 Elkies28.K28Z036.datum849 hm2) ⟨84266, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147735

namespace Row147736
local instance : Fact (Nat.Prime 1080347) := ⟨Elkies28.K28Z036.datum858.prime⟩
noncomputable def split : SplitData 1080347 where
  t0 := Elkies28.K28Z036.datum858.translatedRoot
  t1 := Elkies28.K28Z036.datum859.translatedRoot
  t2 := Elkies28.K28Z036.datum860.translatedRoot
  exponent := Elkies28.K28Z036.datum858.exponent
  root0 := Elkies28.K28Z036.datum858.root
  root1 := Elkies28.K28Z036.datum859.root
  root2 := Elkies28.K28Z036.datum860.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147736)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84275, by decide⟩ ⟨84276, by decide⟩ ⟨84277, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147736) = [(84275, 2), (84276, 2), (84277, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum858 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum859 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum860 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum858 (mem421 Elkies28.K28Z036.datum858 hm0) ⟨84275, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum859 (mem421 Elkies28.K28Z036.datum859 hm1) ⟨84276, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum860 (mem421 Elkies28.K28Z036.datum860 hm2) ⟨84277, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147736

namespace Row147737
local instance : Fact (Nat.Prime 1080439) := ⟨Elkies28.K28Z036.datum862.prime⟩
noncomputable def split : SplitData 1080439 where
  t0 := Elkies28.K28Z036.datum862.translatedRoot
  t1 := Elkies28.K28Z036.datum863.translatedRoot
  t2 := Elkies28.K28Z036.datum864.translatedRoot
  exponent := Elkies28.K28Z036.datum862.exponent
  root0 := Elkies28.K28Z036.datum862.root
  root1 := Elkies28.K28Z036.datum863.root
  root2 := Elkies28.K28Z036.datum864.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147737)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84279, by decide⟩ ⟨84280, by decide⟩ ⟨84281, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147737) = [(84279, 2), (84280, 2), (84281, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum862 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum863 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum864 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum862 (mem421 Elkies28.K28Z036.datum862 hm0) ⟨84279, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum863 (mem421 Elkies28.K28Z036.datum863 hm1) ⟨84280, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum864 (mem421 Elkies28.K28Z036.datum864 hm2) ⟨84281, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147737

namespace Row147738
local instance : Fact (Nat.Prime 1080589) := ⟨Elkies28.K28Z036.datum873.prime⟩
noncomputable def split : SplitData 1080589 where
  t0 := Elkies28.K28Z036.datum873.translatedRoot
  t1 := Elkies28.K28Z036.datum874.translatedRoot
  t2 := Elkies28.K28Z036.datum875.translatedRoot
  exponent := Elkies28.K28Z036.datum873.exponent
  root0 := Elkies28.K28Z036.datum873.root
  root1 := Elkies28.K28Z036.datum874.root
  root2 := Elkies28.K28Z036.datum875.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147738)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84290, by decide⟩ ⟨84291, by decide⟩ ⟨84292, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147738) = [(84290, 2), (84291, 2), (84292, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum873 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum874 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum875 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum873 (mem421 Elkies28.K28Z036.datum873 hm0) ⟨84290, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum874 (mem421 Elkies28.K28Z036.datum874 hm1) ⟨84291, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum875 (mem421 Elkies28.K28Z036.datum875 hm2) ⟨84292, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147738

namespace Row147739
local instance : Fact (Nat.Prime 1080757) := ⟨Elkies28.K28Z036.datum879.prime⟩
noncomputable def split : SplitData 1080757 where
  t0 := Elkies28.K28Z036.datum879.translatedRoot
  t1 := Elkies28.K28Z036.datum880.translatedRoot
  t2 := Elkies28.K28Z036.datum881.translatedRoot
  exponent := Elkies28.K28Z036.datum879.exponent
  root0 := Elkies28.K28Z036.datum879.root
  root1 := Elkies28.K28Z036.datum880.root
  root2 := Elkies28.K28Z036.datum881.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147739)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84296, by decide⟩ ⟨84297, by decide⟩ ⟨84298, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147739) = [(84296, 2), (84297, 2), (84298, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum879 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum880 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum881 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum879 (mem421 Elkies28.K28Z036.datum879 hm0) ⟨84296, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum880 (mem421 Elkies28.K28Z036.datum880 hm1) ⟨84297, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum881 (mem421 Elkies28.K28Z036.datum881 hm2) ⟨84298, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147739

namespace Row147740
local instance : Fact (Nat.Prime 1080767) := ⟨Elkies28.K28Z036.datum883.prime⟩
noncomputable def split : SplitData 1080767 where
  t0 := Elkies28.K28Z036.datum883.translatedRoot
  t1 := Elkies28.K28Z036.datum884.translatedRoot
  t2 := Elkies28.K28Z036.datum885.translatedRoot
  exponent := Elkies28.K28Z036.datum883.exponent
  root0 := Elkies28.K28Z036.datum883.root
  root1 := Elkies28.K28Z036.datum884.root
  root2 := Elkies28.K28Z036.datum885.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147740)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84300, by decide⟩ ⟨84301, by decide⟩ ⟨84302, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147740) = [(84300, 2), (84301, 2), (84302, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum883 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum884 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum885 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum883 (mem421 Elkies28.K28Z036.datum883 hm0) ⟨84300, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum884 (mem421 Elkies28.K28Z036.datum884 hm1) ⟨84301, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum885 (mem421 Elkies28.K28Z036.datum885 hm2) ⟨84302, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147740

namespace Row147741
local instance : Fact (Nat.Prime 1080901) := ⟨Elkies28.K28Z036.datum892.prime⟩
noncomputable def split : SplitData 1080901 where
  t0 := Elkies28.K28Z036.datum892.translatedRoot
  t1 := Elkies28.K28Z036.datum893.translatedRoot
  t2 := Elkies28.K28Z036.datum894.translatedRoot
  exponent := Elkies28.K28Z036.datum892.exponent
  root0 := Elkies28.K28Z036.datum892.root
  root1 := Elkies28.K28Z036.datum893.root
  root2 := Elkies28.K28Z036.datum894.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147741)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84309, by decide⟩ ⟨84310, by decide⟩ ⟨84311, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147741) = [(84309, 2), (84310, 2), (84311, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum892 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum893 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum894 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum892 (mem421 Elkies28.K28Z036.datum892 hm0) ⟨84309, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum893 (mem421 Elkies28.K28Z036.datum893 hm1) ⟨84310, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum894 (mem421 Elkies28.K28Z036.datum894 hm2) ⟨84311, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147741

namespace Row147742
local instance : Fact (Nat.Prime 1080973) := ⟨Elkies28.K28Z036.datum898.prime⟩
noncomputable def split : SplitData 1080973 where
  t0 := Elkies28.K28Z036.datum898.translatedRoot
  t1 := Elkies28.K28Z036.datum899.translatedRoot
  t2 := Elkies28.K28Z036.datum900.translatedRoot
  exponent := Elkies28.K28Z036.datum898.exponent
  root0 := Elkies28.K28Z036.datum898.root
  root1 := Elkies28.K28Z036.datum899.root
  root2 := Elkies28.K28Z036.datum900.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147742)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84315, by decide⟩ ⟨84316, by decide⟩ ⟨84317, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147742) = [(84315, 2), (84316, 2), (84317, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum898 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum899 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum900 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum898 (mem421 Elkies28.K28Z036.datum898 hm0) ⟨84315, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum899 (mem421 Elkies28.K28Z036.datum899 hm1) ⟨84316, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum900 (mem421 Elkies28.K28Z036.datum900 hm2) ⟨84317, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147742

namespace Row147743
local instance : Fact (Nat.Prime 1081121) := ⟨Elkies28.K28Z036.datum908.prime⟩
noncomputable def split : SplitData 1081121 where
  t0 := Elkies28.K28Z036.datum908.translatedRoot
  t1 := Elkies28.K28Z036.datum909.translatedRoot
  t2 := Elkies28.K28Z036.datum910.translatedRoot
  exponent := Elkies28.K28Z036.datum908.exponent
  root0 := Elkies28.K28Z036.datum908.root
  root1 := Elkies28.K28Z036.datum909.root
  root2 := Elkies28.K28Z036.datum910.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147743)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84325, by decide⟩ ⟨84326, by decide⟩ ⟨84327, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147743) = [(84325, 2), (84326, 2), (84327, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum908 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum909 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum910 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum908 (mem421 Elkies28.K28Z036.datum908 hm0) ⟨84325, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum909 (mem421 Elkies28.K28Z036.datum909 hm1) ⟨84326, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum910 (mem421 Elkies28.K28Z036.datum910 hm2) ⟨84327, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147743

namespace Row147744
local instance : Fact (Nat.Prime 1081123) := ⟨Elkies28.K28Z036.datum911.prime⟩
noncomputable def split : SplitData 1081123 where
  t0 := Elkies28.K28Z036.datum911.translatedRoot
  t1 := Elkies28.K28Z036.datum912.translatedRoot
  t2 := Elkies28.K28Z036.datum913.translatedRoot
  exponent := Elkies28.K28Z036.datum911.exponent
  root0 := Elkies28.K28Z036.datum911.root
  root1 := Elkies28.K28Z036.datum912.root
  root2 := Elkies28.K28Z036.datum913.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147744)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84328, by decide⟩ ⟨84329, by decide⟩ ⟨84330, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147744) = [(84328, 2), (84329, 2), (84330, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum911 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum912 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum913 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum911 (mem421 Elkies28.K28Z036.datum911 hm0) ⟨84328, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum912 (mem421 Elkies28.K28Z036.datum912 hm1) ⟨84329, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum913 (mem421 Elkies28.K28Z036.datum913 hm2) ⟨84330, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147744

namespace Row147745
local instance : Fact (Nat.Prime 1081133) := ⟨Elkies28.K28Z036.datum915.prime⟩
noncomputable def split : SplitData 1081133 where
  t0 := Elkies28.K28Z036.datum915.translatedRoot
  t1 := Elkies28.K28Z036.datum916.translatedRoot
  t2 := Elkies28.K28Z036.datum917.translatedRoot
  exponent := Elkies28.K28Z036.datum915.exponent
  root0 := Elkies28.K28Z036.datum915.root
  root1 := Elkies28.K28Z036.datum916.root
  root2 := Elkies28.K28Z036.datum917.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147745)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84332, by decide⟩ ⟨84333, by decide⟩ ⟨84334, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147745) = [(84332, 2), (84333, 2), (84334, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum915 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum916 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum917 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum915 (mem421 Elkies28.K28Z036.datum915 hm0) ⟨84332, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum916 (mem421 Elkies28.K28Z036.datum916 hm1) ⟨84333, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum917 (mem421 Elkies28.K28Z036.datum917 hm2) ⟨84334, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147745

namespace Row147746
local instance : Fact (Nat.Prime 1081139) := ⟨Elkies28.K28Z036.datum918.prime⟩
noncomputable def split : SplitData 1081139 where
  t0 := Elkies28.K28Z036.datum918.translatedRoot
  t1 := Elkies28.K28Z036.datum919.translatedRoot
  t2 := Elkies28.K28Z036.datum920.translatedRoot
  exponent := Elkies28.K28Z036.datum918.exponent
  root0 := Elkies28.K28Z036.datum918.root
  root1 := Elkies28.K28Z036.datum919.root
  root2 := Elkies28.K28Z036.datum920.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147746)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84335, by decide⟩ ⟨84336, by decide⟩ ⟨84337, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147746) = [(84335, 2), (84336, 2), (84337, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum918 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum919 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum920 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum918 (mem421 Elkies28.K28Z036.datum918 hm0) ⟨84335, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum919 (mem421 Elkies28.K28Z036.datum919 hm1) ⟨84336, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum920 (mem421 Elkies28.K28Z036.datum920 hm2) ⟨84337, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147746

namespace Row147747
local instance : Fact (Nat.Prime 1081153) := ⟨Elkies28.K28Z036.datum921.prime⟩
noncomputable def split : SplitData 1081153 where
  t0 := Elkies28.K28Z036.datum921.translatedRoot
  t1 := Elkies28.K28Z036.datum922.translatedRoot
  t2 := Elkies28.K28Z036.datum923.translatedRoot
  exponent := Elkies28.K28Z036.datum921.exponent
  root0 := Elkies28.K28Z036.datum921.root
  root1 := Elkies28.K28Z036.datum922.root
  root2 := Elkies28.K28Z036.datum923.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147747)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84338, by decide⟩ ⟨84339, by decide⟩ ⟨84340, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147747) = [(84338, 2), (84339, 2), (84340, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum921 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum922 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum923 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum921 (mem421 Elkies28.K28Z036.datum921 hm0) ⟨84338, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum922 (mem421 Elkies28.K28Z036.datum922 hm1) ⟨84339, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum923 (mem421 Elkies28.K28Z036.datum923 hm2) ⟨84340, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147747

def part000 : List (Fin 149155) := [rowFin 147648, rowFin 147649, rowFin 147650, rowFin 147651, rowFin 147652, rowFin 147653, rowFin 147654, rowFin 147655, rowFin 147656, rowFin 147657]

def part001 : List (Fin 149155) := [rowFin 147658, rowFin 147659, rowFin 147660, rowFin 147661, rowFin 147662, rowFin 147663, rowFin 147664, rowFin 147665, rowFin 147666, rowFin 147667]

def part002 : List (Fin 149155) := [rowFin 147668, rowFin 147669, rowFin 147670, rowFin 147671, rowFin 147672, rowFin 147673, rowFin 147674, rowFin 147675, rowFin 147676, rowFin 147677]

def part003 : List (Fin 149155) := [rowFin 147678, rowFin 147679, rowFin 147680, rowFin 147681, rowFin 147682, rowFin 147683, rowFin 147684, rowFin 147685, rowFin 147686, rowFin 147687]

def part004 : List (Fin 149155) := [rowFin 147688, rowFin 147689, rowFin 147690, rowFin 147691, rowFin 147692, rowFin 147693, rowFin 147694, rowFin 147695, rowFin 147696, rowFin 147697]

def part005 : List (Fin 149155) := [rowFin 147698, rowFin 147699, rowFin 147700, rowFin 147701, rowFin 147702, rowFin 147703, rowFin 147704, rowFin 147705, rowFin 147706, rowFin 147707]

def part006 : List (Fin 149155) := [rowFin 147708, rowFin 147709, rowFin 147710, rowFin 147711, rowFin 147712, rowFin 147713, rowFin 147714, rowFin 147715, rowFin 147716, rowFin 147717]

def part007 : List (Fin 149155) := [rowFin 147718, rowFin 147719, rowFin 147720, rowFin 147721, rowFin 147722, rowFin 147723, rowFin 147724, rowFin 147725, rowFin 147726, rowFin 147727]

def part008 : List (Fin 149155) := [rowFin 147728, rowFin 147729, rowFin 147730, rowFin 147731, rowFin 147732, rowFin 147733, rowFin 147734, rowFin 147735, rowFin 147736, rowFin 147737]

def part009 : List (Fin 149155) := [rowFin 147738, rowFin 147739, rowFin 147740, rowFin 147741, rowFin 147742, rowFin 147743, rowFin 147744, rowFin 147745, rowFin 147746, rowFin 147747]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147648.done (And.intro Row147649.done (And.intro Row147650.done (And.intro Row147651.done (And.intro Row147652.done (And.intro Row147653.done (And.intro Row147654.done (And.intro Row147655.done (And.intro Row147656.done (Row147657.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147658.done (And.intro Row147659.done (And.intro Row147660.done (And.intro Row147661.done (And.intro Row147662.done (And.intro Row147663.done (And.intro Row147664.done (And.intro Row147665.done (And.intro Row147666.done (Row147667.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147668.done (And.intro Row147669.done (And.intro Row147670.done (And.intro Row147671.done (And.intro Row147672.done (And.intro Row147673.done (And.intro Row147674.done (And.intro Row147675.done (And.intro Row147676.done (Row147677.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147678.done (And.intro Row147679.done (And.intro Row147680.done (And.intro Row147681.done (And.intro Row147682.done (And.intro Row147683.done (And.intro Row147684.done (And.intro Row147685.done (And.intro Row147686.done (Row147687.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147688.done (And.intro Row147689.done (And.intro Row147690.done (And.intro Row147691.done (And.intro Row147692.done (And.intro Row147693.done (And.intro Row147694.done (And.intro Row147695.done (And.intro Row147696.done (Row147697.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147698.done (And.intro Row147699.done (And.intro Row147700.done (And.intro Row147701.done (And.intro Row147702.done (And.intro Row147703.done (And.intro Row147704.done (And.intro Row147705.done (And.intro Row147706.done (Row147707.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147708.done (And.intro Row147709.done (And.intro Row147710.done (And.intro Row147711.done (And.intro Row147712.done (And.intro Row147713.done (And.intro Row147714.done (And.intro Row147715.done (And.intro Row147716.done (Row147717.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147718.done (And.intro Row147719.done (And.intro Row147720.done (And.intro Row147721.done (And.intro Row147722.done (And.intro Row147723.done (And.intro Row147724.done (And.intro Row147725.done (And.intro Row147726.done (Row147727.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147728.done (And.intro Row147729.done (And.intro Row147730.done (And.intro Row147731.done (And.intro Row147732.done (And.intro Row147733.done (And.intro Row147734.done (And.intro Row147735.done (And.intro Row147736.done (Row147737.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147738.done (And.intro Row147739.done (And.intro Row147740.done (And.intro Row147741.done (And.intro Row147742.done (And.intro Row147743.done (And.intro Row147744.done (And.intro Row147745.done (And.intro Row147746.done (Row147747.done)))))))))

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
end Elkies28.ScalarShards.G141
