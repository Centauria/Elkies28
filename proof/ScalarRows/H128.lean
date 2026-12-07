import SparseScalarProducer
import K28RawPrimeLookupFinal

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid
open scoped nonZeroDivisors

namespace Elkies28.K28ScalarFactorization.Rows

noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28GlobalPrime Elkies28.K28RootDatum
open Elkies28.K28OrdinaryPresentation

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option linter.style.haveILetI false
/-- Fully split scalar CSR row 146446, above 975671. -/
theorem row_146446 : ordinaryPi (FullData.A.row (146446 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 975671) := ⟨Elkies28.K28Z029.datum266.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146446 : Fin 149155) 975671
    Elkies28.K28Z029.datum266.translatedRoot Elkies28.K28Z029.datum267.translatedRoot Elkies28.K28Z029.datum268.translatedRoot
    Elkies28.K28Z029.datum266.exponent Elkies28.K28Z029.datum267.exponent Elkies28.K28Z029.datum268.exponent
    Elkies28.K28Z029.datum266.root Elkies28.K28Z029.datum267.root Elkies28.K28Z029.datum268.root
    76683 76684 76685
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum266 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum266 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum266 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum266 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum266 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76683, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum267 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum267 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum267 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum267 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum267 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76684, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum268 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum268 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum268 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum268 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum268 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76685, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146446) =
      [(76683, 2), (76684, 2), (76685, 2)])

/-- Fully split scalar CSR row 146447, above 975797. -/
theorem row_146447 : ordinaryPi (FullData.A.row (146447 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 975797) := ⟨Elkies28.K28Z029.datum273.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146447 : Fin 149155) 975797
    Elkies28.K28Z029.datum273.translatedRoot Elkies28.K28Z029.datum274.translatedRoot Elkies28.K28Z029.datum275.translatedRoot
    Elkies28.K28Z029.datum273.exponent Elkies28.K28Z029.datum274.exponent Elkies28.K28Z029.datum275.exponent
    Elkies28.K28Z029.datum273.root Elkies28.K28Z029.datum274.root Elkies28.K28Z029.datum275.root
    76690 76691 76692
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum273 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum273 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum273 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum273 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum273 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76690, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum274 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum274 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum274 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum274 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum274 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76691, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum275 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum275 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum275 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum275 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum275 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76692, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146447) =
      [(76690, 2), (76691, 2), (76692, 2)])

/-- Fully split scalar CSR row 146448, above 975811. -/
theorem row_146448 : ordinaryPi (FullData.A.row (146448 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 975811) := ⟨Elkies28.K28Z029.datum276.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146448 : Fin 149155) 975811
    Elkies28.K28Z029.datum276.translatedRoot Elkies28.K28Z029.datum277.translatedRoot Elkies28.K28Z029.datum278.translatedRoot
    Elkies28.K28Z029.datum276.exponent Elkies28.K28Z029.datum277.exponent Elkies28.K28Z029.datum278.exponent
    Elkies28.K28Z029.datum276.root Elkies28.K28Z029.datum277.root Elkies28.K28Z029.datum278.root
    76693 76694 76695
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum276 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum276 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum276 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum276 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum276 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76693, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum277 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum277 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum277 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum277 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum277 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76694, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum278 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum278 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum278 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum278 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum278 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76695, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146448) =
      [(76693, 2), (76694, 2), (76695, 2)])

/-- Fully split scalar CSR row 146449, above 975899. -/
theorem row_146449 : ordinaryPi (FullData.A.row (146449 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 975899) := ⟨Elkies28.K28Z029.datum282.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146449 : Fin 149155) 975899
    Elkies28.K28Z029.datum282.translatedRoot Elkies28.K28Z029.datum283.translatedRoot Elkies28.K28Z029.datum284.translatedRoot
    Elkies28.K28Z029.datum282.exponent Elkies28.K28Z029.datum283.exponent Elkies28.K28Z029.datum284.exponent
    Elkies28.K28Z029.datum282.root Elkies28.K28Z029.datum283.root Elkies28.K28Z029.datum284.root
    76699 76700 76701
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum282 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum282 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum282 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum282 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum282 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76699, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum283 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum283 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum283 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum283 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum283 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76700, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum284 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum284 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum284 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum284 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum284 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76701, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146449) =
      [(76699, 2), (76700, 2), (76701, 2)])

/-- Fully split scalar CSR row 146450, above 975901. -/
theorem row_146450 : ordinaryPi (FullData.A.row (146450 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 975901) := ⟨Elkies28.K28Z029.datum285.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146450 : Fin 149155) 975901
    Elkies28.K28Z029.datum285.translatedRoot Elkies28.K28Z029.datum286.translatedRoot Elkies28.K28Z029.datum287.translatedRoot
    Elkies28.K28Z029.datum285.exponent Elkies28.K28Z029.datum286.exponent Elkies28.K28Z029.datum287.exponent
    Elkies28.K28Z029.datum285.root Elkies28.K28Z029.datum286.root Elkies28.K28Z029.datum287.root
    76702 76703 76704
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum285 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum285 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum285 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum285 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum285 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76702, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum286 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum286 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum286 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum286 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum286 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76703, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum287 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum287 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum287 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum287 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum287 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76704, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146450) =
      [(76702, 2), (76703, 2), (76704, 2)])

/-- Fully split scalar CSR row 146451, above 975941. -/
theorem row_146451 : ordinaryPi (FullData.A.row (146451 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 975941) := ⟨Elkies28.K28Z029.datum288.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146451 : Fin 149155) 975941
    Elkies28.K28Z029.datum288.translatedRoot Elkies28.K28Z029.datum289.translatedRoot Elkies28.K28Z029.datum290.translatedRoot
    Elkies28.K28Z029.datum288.exponent Elkies28.K28Z029.datum289.exponent Elkies28.K28Z029.datum290.exponent
    Elkies28.K28Z029.datum288.root Elkies28.K28Z029.datum289.root Elkies28.K28Z029.datum290.root
    76705 76706 76707
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum288 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum288 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum288 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum288 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum288 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76705, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum289 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum289 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum289 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum289 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum289 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76706, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum290 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum290 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum290 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum290 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum290 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76707, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146451) =
      [(76705, 2), (76706, 2), (76707, 2)])

/-- Fully split scalar CSR row 146452, above 976091. -/
theorem row_146452 : ordinaryPi (FullData.A.row (146452 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 976091) := ⟨Elkies28.K28Z029.datum298.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146452 : Fin 149155) 976091
    Elkies28.K28Z029.datum298.translatedRoot Elkies28.K28Z029.datum299.translatedRoot Elkies28.K28Z029.datum300.translatedRoot
    Elkies28.K28Z029.datum298.exponent Elkies28.K28Z029.datum299.exponent Elkies28.K28Z029.datum300.exponent
    Elkies28.K28Z029.datum298.root Elkies28.K28Z029.datum299.root Elkies28.K28Z029.datum300.root
    76715 76716 76717
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum298 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum298 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum298 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum298 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum298 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76715, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum299 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum299 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum299 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum299 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum299 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76716, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum300 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum300 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum300 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum300 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum300 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76717, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146452) =
      [(76715, 2), (76716, 2), (76717, 2)])

/-- Fully split scalar CSR row 146453, above 976177. -/
theorem row_146453 : ordinaryPi (FullData.A.row (146453 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 976177) := ⟨Elkies28.K28Z029.datum306.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146453 : Fin 149155) 976177
    Elkies28.K28Z029.datum306.translatedRoot Elkies28.K28Z029.datum307.translatedRoot Elkies28.K28Z029.datum308.translatedRoot
    Elkies28.K28Z029.datum306.exponent Elkies28.K28Z029.datum307.exponent Elkies28.K28Z029.datum308.exponent
    Elkies28.K28Z029.datum306.root Elkies28.K28Z029.datum307.root Elkies28.K28Z029.datum308.root
    76723 76724 76725
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum306 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum306 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum306 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum306 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum306 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76723, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum307 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum307 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum307 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum307 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum307 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76724, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum308 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum308 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum308 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum308 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum308 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76725, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146453) =
      [(76723, 2), (76724, 2), (76725, 2)])

/-- Fully split scalar CSR row 146454, above 976193. -/
theorem row_146454 : ordinaryPi (FullData.A.row (146454 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 976193) := ⟨Elkies28.K28Z029.datum310.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146454 : Fin 149155) 976193
    Elkies28.K28Z029.datum310.translatedRoot Elkies28.K28Z029.datum311.translatedRoot Elkies28.K28Z029.datum312.translatedRoot
    Elkies28.K28Z029.datum310.exponent Elkies28.K28Z029.datum311.exponent Elkies28.K28Z029.datum312.exponent
    Elkies28.K28Z029.datum310.root Elkies28.K28Z029.datum311.root Elkies28.K28Z029.datum312.root
    76727 76728 76729
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum310 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum310 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum310 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum310 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum310 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76727, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum311 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum311 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum311 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum311 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum311 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76728, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum312 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum312 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum312 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum312 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum312 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76729, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146454) =
      [(76727, 2), (76728, 2), (76729, 2)])

/-- Fully split scalar CSR row 146455, above 976211. -/
theorem row_146455 : ordinaryPi (FullData.A.row (146455 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 976211) := ⟨Elkies28.K28Z029.datum313.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146455 : Fin 149155) 976211
    Elkies28.K28Z029.datum313.translatedRoot Elkies28.K28Z029.datum314.translatedRoot Elkies28.K28Z029.datum315.translatedRoot
    Elkies28.K28Z029.datum313.exponent Elkies28.K28Z029.datum314.exponent Elkies28.K28Z029.datum315.exponent
    Elkies28.K28Z029.datum313.root Elkies28.K28Z029.datum314.root Elkies28.K28Z029.datum315.root
    76730 76731 76732
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum313 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum313 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum313 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum313 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum313 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76730, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum314 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum314 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum314 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum314 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum314 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76731, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum315 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum315 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum315 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum315 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum315 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76732, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146455) =
      [(76730, 2), (76731, 2), (76732, 2)])

/-- Fully split scalar CSR row 146456, above 976301. -/
theorem row_146456 : ordinaryPi (FullData.A.row (146456 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 976301) := ⟨Elkies28.K28Z029.datum317.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146456 : Fin 149155) 976301
    Elkies28.K28Z029.datum317.translatedRoot Elkies28.K28Z029.datum318.translatedRoot Elkies28.K28Z029.datum319.translatedRoot
    Elkies28.K28Z029.datum317.exponent Elkies28.K28Z029.datum318.exponent Elkies28.K28Z029.datum319.exponent
    Elkies28.K28Z029.datum317.root Elkies28.K28Z029.datum318.root Elkies28.K28Z029.datum319.root
    76734 76735 76736
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum317 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum317 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum317 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum317 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum317 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76734, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum318 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum318 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum318 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum318 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum318 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76735, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum319 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum319 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum319 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum319 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum319 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76736, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146456) =
      [(76734, 2), (76735, 2), (76736, 2)])

/-- Fully split scalar CSR row 146457, above 976369. -/
theorem row_146457 : ordinaryPi (FullData.A.row (146457 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 976369) := ⟨Elkies28.K28Z029.datum322.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146457 : Fin 149155) 976369
    Elkies28.K28Z029.datum322.translatedRoot Elkies28.K28Z029.datum323.translatedRoot Elkies28.K28Z029.datum324.translatedRoot
    Elkies28.K28Z029.datum322.exponent Elkies28.K28Z029.datum323.exponent Elkies28.K28Z029.datum324.exponent
    Elkies28.K28Z029.datum322.root Elkies28.K28Z029.datum323.root Elkies28.K28Z029.datum324.root
    76739 76740 76741
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum322 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum322 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum322 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum322 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum322 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76739, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum323 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum323 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum323 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum323 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum323 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76740, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum324 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum324 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum324 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum324 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum324 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76741, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146457) =
      [(76739, 2), (76740, 2), (76741, 2)])

/-- Fully split scalar CSR row 146458, above 976453. -/
theorem row_146458 : ordinaryPi (FullData.A.row (146458 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 976453) := ⟨Elkies28.K28Z029.datum328.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146458 : Fin 149155) 976453
    Elkies28.K28Z029.datum328.translatedRoot Elkies28.K28Z029.datum329.translatedRoot Elkies28.K28Z029.datum330.translatedRoot
    Elkies28.K28Z029.datum328.exponent Elkies28.K28Z029.datum329.exponent Elkies28.K28Z029.datum330.exponent
    Elkies28.K28Z029.datum328.root Elkies28.K28Z029.datum329.root Elkies28.K28Z029.datum330.root
    76745 76746 76747
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum328 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum328 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum328 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum328 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum328 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76745, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum329 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum329 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum329 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum329 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum329 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76746, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum330 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum330 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum330 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum330 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum330 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76747, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146458) =
      [(76745, 2), (76746, 2), (76747, 2)])

/-- Fully split scalar CSR row 146459, above 976501. -/
theorem row_146459 : ordinaryPi (FullData.A.row (146459 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 976501) := ⟨Elkies28.K28Z029.datum334.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146459 : Fin 149155) 976501
    Elkies28.K28Z029.datum334.translatedRoot Elkies28.K28Z029.datum335.translatedRoot Elkies28.K28Z029.datum336.translatedRoot
    Elkies28.K28Z029.datum334.exponent Elkies28.K28Z029.datum335.exponent Elkies28.K28Z029.datum336.exponent
    Elkies28.K28Z029.datum334.root Elkies28.K28Z029.datum335.root Elkies28.K28Z029.datum336.root
    76751 76752 76753
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum334 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum334 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum334 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum334 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum334 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76751, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum335 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum335 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum335 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum335 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum335 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76752, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum336 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum336 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum336 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum336 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum336 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76753, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146459) =
      [(76751, 2), (76752, 2), (76753, 2)])

/-- Fully split scalar CSR row 146460, above 976637. -/
theorem row_146460 : ordinaryPi (FullData.A.row (146460 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 976637) := ⟨Elkies28.K28Z029.datum340.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146460 : Fin 149155) 976637
    Elkies28.K28Z029.datum340.translatedRoot Elkies28.K28Z029.datum341.translatedRoot Elkies28.K28Z029.datum342.translatedRoot
    Elkies28.K28Z029.datum340.exponent Elkies28.K28Z029.datum341.exponent Elkies28.K28Z029.datum342.exponent
    Elkies28.K28Z029.datum340.root Elkies28.K28Z029.datum341.root Elkies28.K28Z029.datum342.root
    76757 76758 76759
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum340 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum340 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum340 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum340 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum340 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76757, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum341 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum341 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum341 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum341 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum341 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76758, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum342 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum342 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum342 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum342 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum342 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76759, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146460) =
      [(76757, 2), (76758, 2), (76759, 2)])

/-- Fully split scalar CSR row 146461, above 976669. -/
theorem row_146461 : ordinaryPi (FullData.A.row (146461 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 976669) := ⟨Elkies28.K28Z029.datum344.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146461 : Fin 149155) 976669
    Elkies28.K28Z029.datum344.translatedRoot Elkies28.K28Z029.datum345.translatedRoot Elkies28.K28Z029.datum346.translatedRoot
    Elkies28.K28Z029.datum344.exponent Elkies28.K28Z029.datum345.exponent Elkies28.K28Z029.datum346.exponent
    Elkies28.K28Z029.datum344.root Elkies28.K28Z029.datum345.root Elkies28.K28Z029.datum346.root
    76761 76762 76763
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum344 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum344 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum344 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum344 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum344 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76761, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum345 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum345 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum345 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum345 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum345 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76762, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum346 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum346 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum346 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum346 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum346 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76763, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146461) =
      [(76761, 2), (76762, 2), (76763, 2)])

/-- Fully split scalar CSR row 146462, above 976699. -/
theorem row_146462 : ordinaryPi (FullData.A.row (146462 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 976699) := ⟨Elkies28.K28Z029.datum347.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146462 : Fin 149155) 976699
    Elkies28.K28Z029.datum347.translatedRoot Elkies28.K28Z029.datum348.translatedRoot Elkies28.K28Z029.datum349.translatedRoot
    Elkies28.K28Z029.datum347.exponent Elkies28.K28Z029.datum348.exponent Elkies28.K28Z029.datum349.exponent
    Elkies28.K28Z029.datum347.root Elkies28.K28Z029.datum348.root Elkies28.K28Z029.datum349.root
    76764 76765 76766
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum347 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum347 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum347 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum347 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum347 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76764, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum348 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum348 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum348 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum348 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum348 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76765, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum349 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum349 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum349 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum349 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum349 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76766, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146462) =
      [(76764, 2), (76765, 2), (76766, 2)])

/-- Fully split scalar CSR row 146463, above 976951. -/
theorem row_146463 : ordinaryPi (FullData.A.row (146463 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 976951) := ⟨Elkies28.K28Z029.datum358.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146463 : Fin 149155) 976951
    Elkies28.K28Z029.datum358.translatedRoot Elkies28.K28Z029.datum359.translatedRoot Elkies28.K28Z029.datum360.translatedRoot
    Elkies28.K28Z029.datum358.exponent Elkies28.K28Z029.datum359.exponent Elkies28.K28Z029.datum360.exponent
    Elkies28.K28Z029.datum358.root Elkies28.K28Z029.datum359.root Elkies28.K28Z029.datum360.root
    76775 76776 76777
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum358 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum358 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum358 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum358 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum358 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76775, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum359 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum359 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum359 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum359 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum359 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76776, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum360 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum360 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum360 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum360 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum360 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76777, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146463) =
      [(76775, 2), (76776, 2), (76777, 2)])

/-- Fully split scalar CSR row 146464, above 977021. -/
theorem row_146464 : ordinaryPi (FullData.A.row (146464 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 977021) := ⟨Elkies28.K28Z029.datum363.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146464 : Fin 149155) 977021
    Elkies28.K28Z029.datum363.translatedRoot Elkies28.K28Z029.datum364.translatedRoot Elkies28.K28Z029.datum365.translatedRoot
    Elkies28.K28Z029.datum363.exponent Elkies28.K28Z029.datum364.exponent Elkies28.K28Z029.datum365.exponent
    Elkies28.K28Z029.datum363.root Elkies28.K28Z029.datum364.root Elkies28.K28Z029.datum365.root
    76780 76781 76782
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum363 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum363 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum363 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum363 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum363 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76780, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum364 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum364 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum364 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum364 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum364 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76781, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum365 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum365 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum365 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum365 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum365 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76782, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146464) =
      [(76780, 2), (76781, 2), (76782, 2)])

/-- Fully split scalar CSR row 146465, above 977069. -/
theorem row_146465 : ordinaryPi (FullData.A.row (146465 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 977069) := ⟨Elkies28.K28Z029.datum368.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146465 : Fin 149155) 977069
    Elkies28.K28Z029.datum368.translatedRoot Elkies28.K28Z029.datum369.translatedRoot Elkies28.K28Z029.datum370.translatedRoot
    Elkies28.K28Z029.datum368.exponent Elkies28.K28Z029.datum369.exponent Elkies28.K28Z029.datum370.exponent
    Elkies28.K28Z029.datum368.root Elkies28.K28Z029.datum369.root Elkies28.K28Z029.datum370.root
    76785 76786 76787
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum368 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum368 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum368 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum368 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum368 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76785, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum369 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum369 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum369 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum369 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum369 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76786, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum370 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum370 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum370 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum370 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum370 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76787, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146465) =
      [(76785, 2), (76786, 2), (76787, 2)])

/-- Fully split scalar CSR row 146466, above 977087. -/
theorem row_146466 : ordinaryPi (FullData.A.row (146466 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 977087) := ⟨Elkies28.K28Z029.datum371.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146466 : Fin 149155) 977087
    Elkies28.K28Z029.datum371.translatedRoot Elkies28.K28Z029.datum372.translatedRoot Elkies28.K28Z029.datum373.translatedRoot
    Elkies28.K28Z029.datum371.exponent Elkies28.K28Z029.datum372.exponent Elkies28.K28Z029.datum373.exponent
    Elkies28.K28Z029.datum371.root Elkies28.K28Z029.datum372.root Elkies28.K28Z029.datum373.root
    76788 76789 76790
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum371 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum371 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum371 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum371 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum371 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76788, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum372 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum372 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum372 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum372 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum372 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76789, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum373 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum373 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum373 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum373 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum373 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76790, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146466) =
      [(76788, 2), (76789, 2), (76790, 2)])

/-- Fully split scalar CSR row 146467, above 977191. -/
theorem row_146467 : ordinaryPi (FullData.A.row (146467 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 977191) := ⟨Elkies28.K28Z029.datum376.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146467 : Fin 149155) 977191
    Elkies28.K28Z029.datum376.translatedRoot Elkies28.K28Z029.datum377.translatedRoot Elkies28.K28Z029.datum378.translatedRoot
    Elkies28.K28Z029.datum376.exponent Elkies28.K28Z029.datum377.exponent Elkies28.K28Z029.datum378.exponent
    Elkies28.K28Z029.datum376.root Elkies28.K28Z029.datum377.root Elkies28.K28Z029.datum378.root
    76793 76794 76795
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum376 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum376 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum376 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum376 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum376 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76793, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum377 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum377 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum377 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum377 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum377 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76794, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum378 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum378 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum378 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum378 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum378 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76795, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146467) =
      [(76793, 2), (76794, 2), (76795, 2)])

/-- Fully split scalar CSR row 146468, above 977351. -/
theorem row_146468 : ordinaryPi (FullData.A.row (146468 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 977351) := ⟨Elkies28.K28Z029.datum384.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146468 : Fin 149155) 977351
    Elkies28.K28Z029.datum384.translatedRoot Elkies28.K28Z029.datum385.translatedRoot Elkies28.K28Z029.datum386.translatedRoot
    Elkies28.K28Z029.datum384.exponent Elkies28.K28Z029.datum385.exponent Elkies28.K28Z029.datum386.exponent
    Elkies28.K28Z029.datum384.root Elkies28.K28Z029.datum385.root Elkies28.K28Z029.datum386.root
    76801 76802 76803
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum384 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum384 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum384 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum384 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum384 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76801, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum385 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum385 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum385 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum385 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum385 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76802, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum386 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum386 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum386 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum386 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum386 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76803, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146468) =
      [(76801, 2), (76802, 2), (76803, 2)])

/-- Fully split scalar CSR row 146469, above 977411. -/
theorem row_146469 : ordinaryPi (FullData.A.row (146469 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 977411) := ⟨Elkies28.K28Z029.datum390.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146469 : Fin 149155) 977411
    Elkies28.K28Z029.datum390.translatedRoot Elkies28.K28Z029.datum391.translatedRoot Elkies28.K28Z029.datum392.translatedRoot
    Elkies28.K28Z029.datum390.exponent Elkies28.K28Z029.datum391.exponent Elkies28.K28Z029.datum392.exponent
    Elkies28.K28Z029.datum390.root Elkies28.K28Z029.datum391.root Elkies28.K28Z029.datum392.root
    76807 76808 76809
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum390 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum390 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum390 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum390 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum390 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76807, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum391 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum391 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum391 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum391 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum391 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76808, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum392 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum392 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum392 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum392 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum392 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76809, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146469) =
      [(76807, 2), (76808, 2), (76809, 2)])

/-- Fully split scalar CSR row 146470, above 977413. -/
theorem row_146470 : ordinaryPi (FullData.A.row (146470 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 977413) := ⟨Elkies28.K28Z029.datum393.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146470 : Fin 149155) 977413
    Elkies28.K28Z029.datum393.translatedRoot Elkies28.K28Z029.datum394.translatedRoot Elkies28.K28Z029.datum395.translatedRoot
    Elkies28.K28Z029.datum393.exponent Elkies28.K28Z029.datum394.exponent Elkies28.K28Z029.datum395.exponent
    Elkies28.K28Z029.datum393.root Elkies28.K28Z029.datum394.root Elkies28.K28Z029.datum395.root
    76810 76811 76812
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum393 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum393 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum393 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum393 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum393 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76810, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum394 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum394 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum394 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum394 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum394 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76811, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum395 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum395 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum395 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum395 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum395 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76812, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146470) =
      [(76810, 2), (76811, 2), (76812, 2)])

/-- Fully split scalar CSR row 146471, above 977507. -/
theorem row_146471 : ordinaryPi (FullData.A.row (146471 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 977507) := ⟨Elkies28.K28Z029.datum398.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146471 : Fin 149155) 977507
    Elkies28.K28Z029.datum398.translatedRoot Elkies28.K28Z029.datum399.translatedRoot Elkies28.K28Z029.datum400.translatedRoot
    Elkies28.K28Z029.datum398.exponent Elkies28.K28Z029.datum399.exponent Elkies28.K28Z029.datum400.exponent
    Elkies28.K28Z029.datum398.root Elkies28.K28Z029.datum399.root Elkies28.K28Z029.datum400.root
    76815 76816 76817
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum398 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum398 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum398 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum398 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum398 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76815, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum399 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum399 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum399 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum399 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum399 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76816, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum400 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum400 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum400 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum400 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum400 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76817, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146471) =
      [(76815, 2), (76816, 2), (76817, 2)])

/-- Fully split scalar CSR row 146472, above 977513. -/
theorem row_146472 : ordinaryPi (FullData.A.row (146472 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 977513) := ⟨Elkies28.K28Z029.datum401.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146472 : Fin 149155) 977513
    Elkies28.K28Z029.datum401.translatedRoot Elkies28.K28Z029.datum402.translatedRoot Elkies28.K28Z029.datum403.translatedRoot
    Elkies28.K28Z029.datum401.exponent Elkies28.K28Z029.datum402.exponent Elkies28.K28Z029.datum403.exponent
    Elkies28.K28Z029.datum401.root Elkies28.K28Z029.datum402.root Elkies28.K28Z029.datum403.root
    76818 76819 76820
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum401 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum401 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum401 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum401 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum401 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76818, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum402 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum402 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum402 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum402 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum402 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76819, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum403 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum403 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum403 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum403 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum403 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76820, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146472) =
      [(76818, 2), (76819, 2), (76820, 2)])

/-- Fully split scalar CSR row 146473, above 977567. -/
theorem row_146473 : ordinaryPi (FullData.A.row (146473 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 977567) := ⟨Elkies28.K28Z029.datum405.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146473 : Fin 149155) 977567
    Elkies28.K28Z029.datum405.translatedRoot Elkies28.K28Z029.datum406.translatedRoot Elkies28.K28Z029.datum407.translatedRoot
    Elkies28.K28Z029.datum405.exponent Elkies28.K28Z029.datum406.exponent Elkies28.K28Z029.datum407.exponent
    Elkies28.K28Z029.datum405.root Elkies28.K28Z029.datum406.root Elkies28.K28Z029.datum407.root
    76822 76823 76824
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum405 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum405 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum405 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum405 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum405 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76822, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum406 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum406 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum406 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum406 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum406 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76823, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum407 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum407 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum407 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum407 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum407 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76824, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146473) =
      [(76822, 2), (76823, 2), (76824, 2)])

/-- Fully split scalar CSR row 146474, above 977593. -/
theorem row_146474 : ordinaryPi (FullData.A.row (146474 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 977593) := ⟨Elkies28.K28Z029.datum408.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146474 : Fin 149155) 977593
    Elkies28.K28Z029.datum408.translatedRoot Elkies28.K28Z029.datum409.translatedRoot Elkies28.K28Z029.datum410.translatedRoot
    Elkies28.K28Z029.datum408.exponent Elkies28.K28Z029.datum409.exponent Elkies28.K28Z029.datum410.exponent
    Elkies28.K28Z029.datum408.root Elkies28.K28Z029.datum409.root Elkies28.K28Z029.datum410.root
    76825 76826 76827
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum408 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum408 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum408 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum408 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum408 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76825, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum409 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum409 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum409 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum409 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum409 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76826, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum410 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum410 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum410 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum410 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum410 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76827, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146474) =
      [(76825, 2), (76826, 2), (76827, 2)])

/-- Fully split scalar CSR row 146475, above 977611. -/
theorem row_146475 : ordinaryPi (FullData.A.row (146475 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 977611) := ⟨Elkies28.K28Z029.datum411.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146475 : Fin 149155) 977611
    Elkies28.K28Z029.datum411.translatedRoot Elkies28.K28Z029.datum412.translatedRoot Elkies28.K28Z029.datum413.translatedRoot
    Elkies28.K28Z029.datum411.exponent Elkies28.K28Z029.datum412.exponent Elkies28.K28Z029.datum413.exponent
    Elkies28.K28Z029.datum411.root Elkies28.K28Z029.datum412.root Elkies28.K28Z029.datum413.root
    76828 76829 76830
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum411 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum411 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum411 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum411 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum411 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76828, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum412 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum412 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum412 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum412 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum412 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76829, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum413 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum413 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum413 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum413 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum413 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76830, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146475) =
      [(76828, 2), (76829, 2), (76830, 2)])

/-- Fully split scalar CSR row 146476, above 977747. -/
theorem row_146476 : ordinaryPi (FullData.A.row (146476 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 977747) := ⟨Elkies28.K28Z029.datum418.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146476 : Fin 149155) 977747
    Elkies28.K28Z029.datum418.translatedRoot Elkies28.K28Z029.datum419.translatedRoot Elkies28.K28Z029.datum420.translatedRoot
    Elkies28.K28Z029.datum418.exponent Elkies28.K28Z029.datum419.exponent Elkies28.K28Z029.datum420.exponent
    Elkies28.K28Z029.datum418.root Elkies28.K28Z029.datum419.root Elkies28.K28Z029.datum420.root
    76835 76836 76837
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum418 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum418 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum418 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum418 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum418 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76835, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum419 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum419 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum419 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum419 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum419 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76836, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum420 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum420 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum420 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum420 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum420 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76837, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146476) =
      [(76835, 2), (76836, 2), (76837, 2)])

/-- Fully split scalar CSR row 146477, above 977813. -/
theorem row_146477 : ordinaryPi (FullData.A.row (146477 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 977813) := ⟨Elkies28.K28Z029.datum424.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146477 : Fin 149155) 977813
    Elkies28.K28Z029.datum424.translatedRoot Elkies28.K28Z029.datum425.translatedRoot Elkies28.K28Z029.datum426.translatedRoot
    Elkies28.K28Z029.datum424.exponent Elkies28.K28Z029.datum425.exponent Elkies28.K28Z029.datum426.exponent
    Elkies28.K28Z029.datum424.root Elkies28.K28Z029.datum425.root Elkies28.K28Z029.datum426.root
    76841 76842 76843
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum424 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum424 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum424 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum424 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum424 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76841, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum425 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum425 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum425 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum425 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum425 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76842, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum426 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum426 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum426 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum426 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum426 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76843, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146477) =
      [(76841, 2), (76842, 2), (76843, 2)])

/-- Fully split scalar CSR row 146478, above 977897. -/
theorem row_146478 : ordinaryPi (FullData.A.row (146478 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 977897) := ⟨Elkies28.K28Z029.datum431.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146478 : Fin 149155) 977897
    Elkies28.K28Z029.datum431.translatedRoot Elkies28.K28Z029.datum432.translatedRoot Elkies28.K28Z029.datum433.translatedRoot
    Elkies28.K28Z029.datum431.exponent Elkies28.K28Z029.datum432.exponent Elkies28.K28Z029.datum433.exponent
    Elkies28.K28Z029.datum431.root Elkies28.K28Z029.datum432.root Elkies28.K28Z029.datum433.root
    76848 76849 76850
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum431 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum431 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum431 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum431 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum431 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76848, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum432 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum432 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum432 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum432 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum432 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76849, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum433 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum433 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum433 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum433 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum433 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76850, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146478) =
      [(76848, 2), (76849, 2), (76850, 2)])

/-- Fully split scalar CSR row 146479, above 978151. -/
theorem row_146479 : ordinaryPi (FullData.A.row (146479 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 978151) := ⟨Elkies28.K28Z029.datum443.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146479 : Fin 149155) 978151
    Elkies28.K28Z029.datum443.translatedRoot Elkies28.K28Z029.datum444.translatedRoot Elkies28.K28Z029.datum445.translatedRoot
    Elkies28.K28Z029.datum443.exponent Elkies28.K28Z029.datum444.exponent Elkies28.K28Z029.datum445.exponent
    Elkies28.K28Z029.datum443.root Elkies28.K28Z029.datum444.root Elkies28.K28Z029.datum445.root
    76860 76861 76862
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum443 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum443 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum443 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum443 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum443 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76860, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum444 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum444 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum444 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum444 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum444 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76861, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum445 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum445 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum445 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum445 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum445 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76862, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146479) =
      [(76860, 2), (76861, 2), (76862, 2)])

/-- Fully split scalar CSR row 146480, above 978157. -/
theorem row_146480 : ordinaryPi (FullData.A.row (146480 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 978157) := ⟨Elkies28.K28Z029.datum446.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146480 : Fin 149155) 978157
    Elkies28.K28Z029.datum446.translatedRoot Elkies28.K28Z029.datum447.translatedRoot Elkies28.K28Z029.datum448.translatedRoot
    Elkies28.K28Z029.datum446.exponent Elkies28.K28Z029.datum447.exponent Elkies28.K28Z029.datum448.exponent
    Elkies28.K28Z029.datum446.root Elkies28.K28Z029.datum447.root Elkies28.K28Z029.datum448.root
    76863 76864 76865
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum446 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum446 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum446 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum446 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum446 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76863, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum447 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum447 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum447 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum447 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum447 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76864, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum448 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum448 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum448 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum448 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum448 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76865, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146480) =
      [(76863, 2), (76864, 2), (76865, 2)])

/-- Fully split scalar CSR row 146481, above 978179. -/
theorem row_146481 : ordinaryPi (FullData.A.row (146481 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 978179) := ⟨Elkies28.K28Z029.datum449.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146481 : Fin 149155) 978179
    Elkies28.K28Z029.datum449.translatedRoot Elkies28.K28Z029.datum450.translatedRoot Elkies28.K28Z029.datum451.translatedRoot
    Elkies28.K28Z029.datum449.exponent Elkies28.K28Z029.datum450.exponent Elkies28.K28Z029.datum451.exponent
    Elkies28.K28Z029.datum449.root Elkies28.K28Z029.datum450.root Elkies28.K28Z029.datum451.root
    76866 76867 76868
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum449 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum449 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum449 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum449 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum449 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76866, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum450 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum450 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum450 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum450 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum450 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76867, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum451 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum451 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum451 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum451 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum451 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76868, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146481) =
      [(76866, 2), (76867, 2), (76868, 2)])

/-- Fully split scalar CSR row 146482, above 978233. -/
theorem row_146482 : ordinaryPi (FullData.A.row (146482 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 978233) := ⟨Elkies28.K28Z029.datum456.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146482 : Fin 149155) 978233
    Elkies28.K28Z029.datum456.translatedRoot Elkies28.K28Z029.datum457.translatedRoot Elkies28.K28Z029.datum458.translatedRoot
    Elkies28.K28Z029.datum456.exponent Elkies28.K28Z029.datum457.exponent Elkies28.K28Z029.datum458.exponent
    Elkies28.K28Z029.datum456.root Elkies28.K28Z029.datum457.root Elkies28.K28Z029.datum458.root
    76873 76874 76875
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum456 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum456 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum456 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum456 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum456 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76873, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum457 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum457 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum457 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum457 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum457 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76874, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum458 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum458 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum458 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum458 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum458 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76875, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146482) =
      [(76873, 2), (76874, 2), (76875, 2)])

/-- Fully split scalar CSR row 146483, above 978239. -/
theorem row_146483 : ordinaryPi (FullData.A.row (146483 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 978239) := ⟨Elkies28.K28Z029.datum459.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146483 : Fin 149155) 978239
    Elkies28.K28Z029.datum459.translatedRoot Elkies28.K28Z029.datum460.translatedRoot Elkies28.K28Z029.datum461.translatedRoot
    Elkies28.K28Z029.datum459.exponent Elkies28.K28Z029.datum460.exponent Elkies28.K28Z029.datum461.exponent
    Elkies28.K28Z029.datum459.root Elkies28.K28Z029.datum460.root Elkies28.K28Z029.datum461.root
    76876 76877 76878
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum459 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum459 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum459 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum459 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum459 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76876, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum460 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum460 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum460 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum460 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum460 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76877, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum461 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum461 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum461 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum461 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum461 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76878, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146483) =
      [(76876, 2), (76877, 2), (76878, 2)])

/-- Fully split scalar CSR row 146484, above 978283. -/
theorem row_146484 : ordinaryPi (FullData.A.row (146484 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 978283) := ⟨Elkies28.K28Z029.datum464.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146484 : Fin 149155) 978283
    Elkies28.K28Z029.datum464.translatedRoot Elkies28.K28Z029.datum465.translatedRoot Elkies28.K28Z029.datum466.translatedRoot
    Elkies28.K28Z029.datum464.exponent Elkies28.K28Z029.datum465.exponent Elkies28.K28Z029.datum466.exponent
    Elkies28.K28Z029.datum464.root Elkies28.K28Z029.datum465.root Elkies28.K28Z029.datum466.root
    76881 76882 76883
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum464 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum464 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum464 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum464 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum464 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76881, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum465 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum465 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum465 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum465 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum465 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76882, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum466 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum466 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum466 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum466 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum466 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76883, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146484) =
      [(76881, 2), (76882, 2), (76883, 2)])

/-- Fully split scalar CSR row 146485, above 978349. -/
theorem row_146485 : ordinaryPi (FullData.A.row (146485 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 978349) := ⟨Elkies28.K28Z029.datum470.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146485 : Fin 149155) 978349
    Elkies28.K28Z029.datum470.translatedRoot Elkies28.K28Z029.datum471.translatedRoot Elkies28.K28Z029.datum472.translatedRoot
    Elkies28.K28Z029.datum470.exponent Elkies28.K28Z029.datum471.exponent Elkies28.K28Z029.datum472.exponent
    Elkies28.K28Z029.datum470.root Elkies28.K28Z029.datum471.root Elkies28.K28Z029.datum472.root
    76887 76888 76889
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum470 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum470 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum470 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum470 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum470 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76887, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum471 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum471 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum471 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum471 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum471 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76888, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum472 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum472 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum472 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum472 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum472 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76889, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146485) =
      [(76887, 2), (76888, 2), (76889, 2)])

/-- Fully split scalar CSR row 146486, above 978473. -/
theorem row_146486 : ordinaryPi (FullData.A.row (146486 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 978473) := ⟨Elkies28.K28Z029.datum480.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146486 : Fin 149155) 978473
    Elkies28.K28Z029.datum480.translatedRoot Elkies28.K28Z029.datum481.translatedRoot Elkies28.K28Z029.datum482.translatedRoot
    Elkies28.K28Z029.datum480.exponent Elkies28.K28Z029.datum481.exponent Elkies28.K28Z029.datum482.exponent
    Elkies28.K28Z029.datum480.root Elkies28.K28Z029.datum481.root Elkies28.K28Z029.datum482.root
    76897 76898 76899
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum480 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum480 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum480 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum480 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum480 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76897, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum481 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum481 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum481 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum481 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum481 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76898, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum482 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum482 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum482 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum482 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum482 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76899, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146486) =
      [(76897, 2), (76898, 2), (76899, 2)])

/-- Fully split scalar CSR row 146487, above 978541. -/
theorem row_146487 : ordinaryPi (FullData.A.row (146487 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 978541) := ⟨Elkies28.K28Z029.datum487.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146487 : Fin 149155) 978541
    Elkies28.K28Z029.datum487.translatedRoot Elkies28.K28Z029.datum488.translatedRoot Elkies28.K28Z029.datum489.translatedRoot
    Elkies28.K28Z029.datum487.exponent Elkies28.K28Z029.datum488.exponent Elkies28.K28Z029.datum489.exponent
    Elkies28.K28Z029.datum487.root Elkies28.K28Z029.datum488.root Elkies28.K28Z029.datum489.root
    76904 76905 76906
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum487 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum487 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum487 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum487 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum487 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76904, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum488 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum488 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum488 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum488 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum488 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76905, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum489 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum489 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum489 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum489 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum489 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76906, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146487) =
      [(76904, 2), (76905, 2), (76906, 2)])

/-- Fully split scalar CSR row 146488, above 978611. -/
theorem row_146488 : ordinaryPi (FullData.A.row (146488 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 978611) := ⟨Elkies28.K28Z029.datum491.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146488 : Fin 149155) 978611
    Elkies28.K28Z029.datum491.translatedRoot Elkies28.K28Z029.datum492.translatedRoot Elkies28.K28Z029.datum493.translatedRoot
    Elkies28.K28Z029.datum491.exponent Elkies28.K28Z029.datum492.exponent Elkies28.K28Z029.datum493.exponent
    Elkies28.K28Z029.datum491.root Elkies28.K28Z029.datum492.root Elkies28.K28Z029.datum493.root
    76908 76909 76910
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum491 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum491 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum491 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum491 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum491 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76908, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum492 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum492 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum492 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum492 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum492 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76909, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum493 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum493 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum493 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum493 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum493 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76910, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146488) =
      [(76908, 2), (76909, 2), (76910, 2)])

/-- Fully split scalar CSR row 146489, above 978821. -/
theorem row_146489 : ordinaryPi (FullData.A.row (146489 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 978821) := ⟨Elkies28.K28Z029.datum499.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146489 : Fin 149155) 978821
    Elkies28.K28Z029.datum499.translatedRoot Elkies28.K28Z029.datum500.translatedRoot Elkies28.K28Z029.datum501.translatedRoot
    Elkies28.K28Z029.datum499.exponent Elkies28.K28Z029.datum500.exponent Elkies28.K28Z029.datum501.exponent
    Elkies28.K28Z029.datum499.root Elkies28.K28Z029.datum500.root Elkies28.K28Z029.datum501.root
    76916 76917 76918
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum499 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum499 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum499 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum499 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum499 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76916, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum500 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum500 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum500 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum500 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum500 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76917, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum501 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum501 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum501 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum501 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum501 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76918, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146489) =
      [(76916, 2), (76917, 2), (76918, 2)])

/-- Fully split scalar CSR row 146490, above 978839. -/
theorem row_146490 : ordinaryPi (FullData.A.row (146490 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 978839) := ⟨Elkies28.K28Z029.datum502.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146490 : Fin 149155) 978839
    Elkies28.K28Z029.datum502.translatedRoot Elkies28.K28Z029.datum503.translatedRoot Elkies28.K28Z029.datum504.translatedRoot
    Elkies28.K28Z029.datum502.exponent Elkies28.K28Z029.datum503.exponent Elkies28.K28Z029.datum504.exponent
    Elkies28.K28Z029.datum502.root Elkies28.K28Z029.datum503.root Elkies28.K28Z029.datum504.root
    76919 76920 76921
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum502 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum502 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum502 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum502 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum502 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76919, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum503 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum503 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum503 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum503 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum503 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76920, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum504 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum504 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum504 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum504 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum504 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76921, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146490) =
      [(76919, 2), (76920, 2), (76921, 2)])

/-- Fully split scalar CSR row 146491, above 979093. -/
theorem row_146491 : ordinaryPi (FullData.A.row (146491 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 979093) := ⟨Elkies28.K28Z029.datum515.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146491 : Fin 149155) 979093
    Elkies28.K28Z029.datum515.translatedRoot Elkies28.K28Z029.datum516.translatedRoot Elkies28.K28Z029.datum517.translatedRoot
    Elkies28.K28Z029.datum515.exponent Elkies28.K28Z029.datum516.exponent Elkies28.K28Z029.datum517.exponent
    Elkies28.K28Z029.datum515.root Elkies28.K28Z029.datum516.root Elkies28.K28Z029.datum517.root
    76932 76933 76934
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum515 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum515 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum515 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum515 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum515 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76932, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum516 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum516 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum516 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum516 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum516 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76933, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum517 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum517 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum517 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum517 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum517 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76934, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146491) =
      [(76932, 2), (76933, 2), (76934, 2)])

/-- Fully split scalar CSR row 146492, above 979163. -/
theorem row_146492 : ordinaryPi (FullData.A.row (146492 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 979163) := ⟨Elkies28.K28Z029.datum520.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146492 : Fin 149155) 979163
    Elkies28.K28Z029.datum520.translatedRoot Elkies28.K28Z029.datum521.translatedRoot Elkies28.K28Z029.datum522.translatedRoot
    Elkies28.K28Z029.datum520.exponent Elkies28.K28Z029.datum521.exponent Elkies28.K28Z029.datum522.exponent
    Elkies28.K28Z029.datum520.root Elkies28.K28Z029.datum521.root Elkies28.K28Z029.datum522.root
    76937 76938 76939
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum520 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum520 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum520 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum520 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum520 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76937, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum521 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum521 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum521 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum521 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum521 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76938, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum522 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum522 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum522 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum522 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum522 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76939, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146492) =
      [(76937, 2), (76938, 2), (76939, 2)])

/-- Fully split scalar CSR row 146493, above 979211. -/
theorem row_146493 : ordinaryPi (FullData.A.row (146493 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 979211) := ⟨Elkies28.K28Z029.datum528.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146493 : Fin 149155) 979211
    Elkies28.K28Z029.datum528.translatedRoot Elkies28.K28Z029.datum529.translatedRoot Elkies28.K28Z029.datum530.translatedRoot
    Elkies28.K28Z029.datum528.exponent Elkies28.K28Z029.datum529.exponent Elkies28.K28Z029.datum530.exponent
    Elkies28.K28Z029.datum528.root Elkies28.K28Z029.datum529.root Elkies28.K28Z029.datum530.root
    76945 76946 76947
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum528 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum528 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum528 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum528 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum528 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76945, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum529 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum529 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum529 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum529 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum529 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76946, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum530 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum530 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum530 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum530 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum530 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76947, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146493) =
      [(76945, 2), (76946, 2), (76947, 2)])

/-- Fully split scalar CSR row 146494, above 979313. -/
theorem row_146494 : ordinaryPi (FullData.A.row (146494 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 979313) := ⟨Elkies28.K28Z029.datum535.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146494 : Fin 149155) 979313
    Elkies28.K28Z029.datum535.translatedRoot Elkies28.K28Z029.datum536.translatedRoot Elkies28.K28Z029.datum537.translatedRoot
    Elkies28.K28Z029.datum535.exponent Elkies28.K28Z029.datum536.exponent Elkies28.K28Z029.datum537.exponent
    Elkies28.K28Z029.datum535.root Elkies28.K28Z029.datum536.root Elkies28.K28Z029.datum537.root
    76952 76953 76954
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum535 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum535 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum535 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum535 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum535 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76952, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum536 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum536 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum536 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum536 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum536 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76953, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum537 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum537 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum537 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum537 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum537 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76954, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146494) =
      [(76952, 2), (76953, 2), (76954, 2)])

/-- Fully split scalar CSR row 146495, above 979327. -/
theorem row_146495 : ordinaryPi (FullData.A.row (146495 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 979327) := ⟨Elkies28.K28Z029.datum538.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146495 : Fin 149155) 979327
    Elkies28.K28Z029.datum538.translatedRoot Elkies28.K28Z029.datum539.translatedRoot Elkies28.K28Z029.datum540.translatedRoot
    Elkies28.K28Z029.datum538.exponent Elkies28.K28Z029.datum539.exponent Elkies28.K28Z029.datum540.exponent
    Elkies28.K28Z029.datum538.root Elkies28.K28Z029.datum539.root Elkies28.K28Z029.datum540.root
    76955 76956 76957
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum538 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum538 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum538 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum538 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum538 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76955, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum539 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum539 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum539 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum539 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum539 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76956, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum540 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum540 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum540 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum540 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum540 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76957, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146495) =
      [(76955, 2), (76956, 2), (76957, 2)])

/-- Fully split scalar CSR row 146496, above 979337. -/
theorem row_146496 : ordinaryPi (FullData.A.row (146496 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 979337) := ⟨Elkies28.K28Z029.datum542.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146496 : Fin 149155) 979337
    Elkies28.K28Z029.datum542.translatedRoot Elkies28.K28Z029.datum543.translatedRoot Elkies28.K28Z029.datum544.translatedRoot
    Elkies28.K28Z029.datum542.exponent Elkies28.K28Z029.datum543.exponent Elkies28.K28Z029.datum544.exponent
    Elkies28.K28Z029.datum542.root Elkies28.K28Z029.datum543.root Elkies28.K28Z029.datum544.root
    76959 76960 76961
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum542 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum542 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum542 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum542 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum542 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76959, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum543 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum543 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum543 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum543 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum543 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76960, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum544 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum544 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum544 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum544 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum544 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76961, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146496) =
      [(76959, 2), (76960, 2), (76961, 2)])

/-- Fully split scalar CSR row 146497, above 979379. -/
theorem row_146497 : ordinaryPi (FullData.A.row (146497 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 979379) := ⟨Elkies28.K28Z029.datum549.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146497 : Fin 149155) 979379
    Elkies28.K28Z029.datum549.translatedRoot Elkies28.K28Z029.datum550.translatedRoot Elkies28.K28Z029.datum551.translatedRoot
    Elkies28.K28Z029.datum549.exponent Elkies28.K28Z029.datum550.exponent Elkies28.K28Z029.datum551.exponent
    Elkies28.K28Z029.datum549.root Elkies28.K28Z029.datum550.root Elkies28.K28Z029.datum551.root
    76966 76967 76968
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum549 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum549 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum549 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum549 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum549 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76966, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum550 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum550 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum550 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum550 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum550 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76967, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum551 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum551 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum551 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum551 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum551 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76968, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146497) =
      [(76966, 2), (76967, 2), (76968, 2)])

/-- Fully split scalar CSR row 146498, above 979403. -/
theorem row_146498 : ordinaryPi (FullData.A.row (146498 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 979403) := ⟨Elkies28.K28Z029.datum552.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146498 : Fin 149155) 979403
    Elkies28.K28Z029.datum552.translatedRoot Elkies28.K28Z029.datum553.translatedRoot Elkies28.K28Z029.datum554.translatedRoot
    Elkies28.K28Z029.datum552.exponent Elkies28.K28Z029.datum553.exponent Elkies28.K28Z029.datum554.exponent
    Elkies28.K28Z029.datum552.root Elkies28.K28Z029.datum553.root Elkies28.K28Z029.datum554.root
    76969 76970 76971
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum552 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum552 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum552 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum552 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum552 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76969, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum553 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum553 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum553 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum553 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum553 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76970, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum554 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum554 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum554 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum554 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum554 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76971, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146498) =
      [(76969, 2), (76970, 2), (76971, 2)])

/-- Fully split scalar CSR row 146499, above 979457. -/
theorem row_146499 : ordinaryPi (FullData.A.row (146499 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 979457) := ⟨Elkies28.K28Z029.datum556.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146499 : Fin 149155) 979457
    Elkies28.K28Z029.datum556.translatedRoot Elkies28.K28Z029.datum557.translatedRoot Elkies28.K28Z029.datum558.translatedRoot
    Elkies28.K28Z029.datum556.exponent Elkies28.K28Z029.datum557.exponent Elkies28.K28Z029.datum558.exponent
    Elkies28.K28Z029.datum556.root Elkies28.K28Z029.datum557.root Elkies28.K28Z029.datum558.root
    76973 76974 76975
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum556 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum556 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum556 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum556 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum556 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76973, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum557 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum557 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum557 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum557 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum557 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76974, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum558 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum558 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum558 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum558 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum558 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76975, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146499) =
      [(76973, 2), (76974, 2), (76975, 2)])

/-- Fully split scalar CSR row 146500, above 979519. -/
theorem row_146500 : ordinaryPi (FullData.A.row (146500 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 979519) := ⟨Elkies28.K28Z029.datum561.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146500 : Fin 149155) 979519
    Elkies28.K28Z029.datum561.translatedRoot Elkies28.K28Z029.datum562.translatedRoot Elkies28.K28Z029.datum563.translatedRoot
    Elkies28.K28Z029.datum561.exponent Elkies28.K28Z029.datum562.exponent Elkies28.K28Z029.datum563.exponent
    Elkies28.K28Z029.datum561.root Elkies28.K28Z029.datum562.root Elkies28.K28Z029.datum563.root
    76978 76979 76980
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum561 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum561 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum561 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum561 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum561 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76978, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum562 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum562 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum562 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum562 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum562 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76979, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum563 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum563 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum563 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum563 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum563 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76980, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146500) =
      [(76978, 2), (76979, 2), (76980, 2)])

/-- Fully split scalar CSR row 146501, above 979709. -/
theorem row_146501 : ordinaryPi (FullData.A.row (146501 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 979709) := ⟨Elkies28.K28Z029.datum567.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146501 : Fin 149155) 979709
    Elkies28.K28Z029.datum567.translatedRoot Elkies28.K28Z029.datum568.translatedRoot Elkies28.K28Z029.datum569.translatedRoot
    Elkies28.K28Z029.datum567.exponent Elkies28.K28Z029.datum568.exponent Elkies28.K28Z029.datum569.exponent
    Elkies28.K28Z029.datum567.root Elkies28.K28Z029.datum568.root Elkies28.K28Z029.datum569.root
    76984 76985 76986
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum567 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum567 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum567 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum567 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum567 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76984, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum568 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum568 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum568 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum568 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum568 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76985, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum569 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum569 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum569 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum569 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum569 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76986, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146501) =
      [(76984, 2), (76985, 2), (76986, 2)])

/-- Fully split scalar CSR row 146502, above 979807. -/
theorem row_146502 : ordinaryPi (FullData.A.row (146502 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 979807) := ⟨Elkies28.K28Z029.datum574.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146502 : Fin 149155) 979807
    Elkies28.K28Z029.datum574.translatedRoot Elkies28.K28Z029.datum575.translatedRoot Elkies28.K28Z029.datum576.translatedRoot
    Elkies28.K28Z029.datum574.exponent Elkies28.K28Z029.datum575.exponent Elkies28.K28Z029.datum576.exponent
    Elkies28.K28Z029.datum574.root Elkies28.K28Z029.datum575.root Elkies28.K28Z029.datum576.root
    76991 76992 76993
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum574 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum574 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum574 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum574 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum574 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76991, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum575 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum575 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum575 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum575 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum575 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76992, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum576 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum576 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum576 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum576 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum576 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76993, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146502) =
      [(76991, 2), (76992, 2), (76993, 2)])

/-- Fully split scalar CSR row 146503, above 979889. -/
theorem row_146503 : ordinaryPi (FullData.A.row (146503 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 979889) := ⟨Elkies28.K28Z029.datum580.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146503 : Fin 149155) 979889
    Elkies28.K28Z029.datum580.translatedRoot Elkies28.K28Z029.datum581.translatedRoot Elkies28.K28Z029.datum582.translatedRoot
    Elkies28.K28Z029.datum580.exponent Elkies28.K28Z029.datum581.exponent Elkies28.K28Z029.datum582.exponent
    Elkies28.K28Z029.datum580.root Elkies28.K28Z029.datum581.root Elkies28.K28Z029.datum582.root
    76997 76998 76999
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum580 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum580 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum580 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum580 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum580 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76997, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum581 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum581 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum581 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum581 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum581 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76998, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum582 ∈ Elkies28.K28C384.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum582 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum582 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum582 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum582 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76999, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146503) =
      [(76997, 2), (76998, 2), (76999, 2)])

/-- Fully split scalar CSR row 146504, above 979969. -/
theorem row_146504 : ordinaryPi (FullData.A.row (146504 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 979969) := ⟨Elkies28.K28Z029.datum585.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146504 : Fin 149155) 979969
    Elkies28.K28Z029.datum585.translatedRoot Elkies28.K28Z029.datum586.translatedRoot Elkies28.K28Z029.datum587.translatedRoot
    Elkies28.K28Z029.datum585.exponent Elkies28.K28Z029.datum586.exponent Elkies28.K28Z029.datum587.exponent
    Elkies28.K28Z029.datum585.root Elkies28.K28Z029.datum586.root Elkies28.K28Z029.datum587.root
    77002 77003 77004
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum585 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum585 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum585 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum585 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum585 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77002, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum586 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum586 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum586 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum586 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum586 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77003, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum587 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum587 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum587 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum587 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum587 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77004, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146504) =
      [(77002, 2), (77003, 2), (77004, 2)])

/-- Fully split scalar CSR row 146505, above 980047. -/
theorem row_146505 : ordinaryPi (FullData.A.row (146505 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 980047) := ⟨Elkies28.K28Z029.datum589.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146505 : Fin 149155) 980047
    Elkies28.K28Z029.datum589.translatedRoot Elkies28.K28Z029.datum590.translatedRoot Elkies28.K28Z029.datum591.translatedRoot
    Elkies28.K28Z029.datum589.exponent Elkies28.K28Z029.datum590.exponent Elkies28.K28Z029.datum591.exponent
    Elkies28.K28Z029.datum589.root Elkies28.K28Z029.datum590.root Elkies28.K28Z029.datum591.root
    77006 77007 77008
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum589 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum589 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum589 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum589 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum589 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77006, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum590 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum590 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum590 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum590 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum590 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77007, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum591 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum591 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum591 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum591 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum591 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77008, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146505) =
      [(77006, 2), (77007, 2), (77008, 2)])

/-- Fully split scalar CSR row 146506, above 980069. -/
theorem row_146506 : ordinaryPi (FullData.A.row (146506 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 980069) := ⟨Elkies28.K28Z029.datum592.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146506 : Fin 149155) 980069
    Elkies28.K28Z029.datum592.translatedRoot Elkies28.K28Z029.datum593.translatedRoot Elkies28.K28Z029.datum594.translatedRoot
    Elkies28.K28Z029.datum592.exponent Elkies28.K28Z029.datum593.exponent Elkies28.K28Z029.datum594.exponent
    Elkies28.K28Z029.datum592.root Elkies28.K28Z029.datum593.root Elkies28.K28Z029.datum594.root
    77009 77010 77011
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum592 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum592 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum592 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum592 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum592 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77009, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum593 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum593 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum593 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum593 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum593 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77010, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum594 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum594 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum594 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum594 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum594 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77011, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146506) =
      [(77009, 2), (77010, 2), (77011, 2)])

/-- Fully split scalar CSR row 146507, above 980107. -/
theorem row_146507 : ordinaryPi (FullData.A.row (146507 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 980107) := ⟨Elkies28.K28Z029.datum596.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146507 : Fin 149155) 980107
    Elkies28.K28Z029.datum596.translatedRoot Elkies28.K28Z029.datum597.translatedRoot Elkies28.K28Z029.datum598.translatedRoot
    Elkies28.K28Z029.datum596.exponent Elkies28.K28Z029.datum597.exponent Elkies28.K28Z029.datum598.exponent
    Elkies28.K28Z029.datum596.root Elkies28.K28Z029.datum597.root Elkies28.K28Z029.datum598.root
    77013 77014 77015
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum596 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum596 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum596 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum596 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum596 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77013, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum597 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum597 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum597 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum597 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum597 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77014, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum598 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum598 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum598 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum598 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum598 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77015, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146507) =
      [(77013, 2), (77014, 2), (77015, 2)])

/-- Fully split scalar CSR row 146508, above 980137. -/
theorem row_146508 : ordinaryPi (FullData.A.row (146508 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 980137) := ⟨Elkies28.K28Z029.datum600.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146508 : Fin 149155) 980137
    Elkies28.K28Z029.datum600.translatedRoot Elkies28.K28Z029.datum601.translatedRoot Elkies28.K28Z029.datum602.translatedRoot
    Elkies28.K28Z029.datum600.exponent Elkies28.K28Z029.datum601.exponent Elkies28.K28Z029.datum602.exponent
    Elkies28.K28Z029.datum600.root Elkies28.K28Z029.datum601.root Elkies28.K28Z029.datum602.root
    77017 77018 77019
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum600 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum600 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum600 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum600 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum600 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77017, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum601 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum601 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum601 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum601 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum601 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77018, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum602 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum602 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum602 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum602 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum602 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77019, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146508) =
      [(77017, 2), (77018, 2), (77019, 2)])

/-- Fully split scalar CSR row 146509, above 980321. -/
theorem row_146509 : ordinaryPi (FullData.A.row (146509 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 980321) := ⟨Elkies28.K28Z029.datum610.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146509 : Fin 149155) 980321
    Elkies28.K28Z029.datum610.translatedRoot Elkies28.K28Z029.datum611.translatedRoot Elkies28.K28Z029.datum612.translatedRoot
    Elkies28.K28Z029.datum610.exponent Elkies28.K28Z029.datum611.exponent Elkies28.K28Z029.datum612.exponent
    Elkies28.K28Z029.datum610.root Elkies28.K28Z029.datum611.root Elkies28.K28Z029.datum612.root
    77027 77028 77029
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum610 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum610 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum610 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum610 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum610 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77027, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum611 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum611 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum611 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum611 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum611 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77028, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum612 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum612 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum612 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum612 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum612 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77029, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146509) =
      [(77027, 2), (77028, 2), (77029, 2)])

/-- Fully split scalar CSR row 146510, above 980327. -/
theorem row_146510 : ordinaryPi (FullData.A.row (146510 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 980327) := ⟨Elkies28.K28Z029.datum613.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146510 : Fin 149155) 980327
    Elkies28.K28Z029.datum613.translatedRoot Elkies28.K28Z029.datum614.translatedRoot Elkies28.K28Z029.datum615.translatedRoot
    Elkies28.K28Z029.datum613.exponent Elkies28.K28Z029.datum614.exponent Elkies28.K28Z029.datum615.exponent
    Elkies28.K28Z029.datum613.root Elkies28.K28Z029.datum614.root Elkies28.K28Z029.datum615.root
    77030 77031 77032
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum613 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum613 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum613 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum613 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum613 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77030, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum614 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum614 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum614 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum614 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum614 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77031, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum615 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum615 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum615 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum615 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum615 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77032, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146510) =
      [(77030, 2), (77031, 2), (77032, 2)])

/-- Fully split scalar CSR row 146511, above 980431. -/
theorem row_146511 : ordinaryPi (FullData.A.row (146511 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 980431) := ⟨Elkies28.K28Z029.datum621.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146511 : Fin 149155) 980431
    Elkies28.K28Z029.datum621.translatedRoot Elkies28.K28Z029.datum622.translatedRoot Elkies28.K28Z029.datum623.translatedRoot
    Elkies28.K28Z029.datum621.exponent Elkies28.K28Z029.datum622.exponent Elkies28.K28Z029.datum623.exponent
    Elkies28.K28Z029.datum621.root Elkies28.K28Z029.datum622.root Elkies28.K28Z029.datum623.root
    77038 77039 77040
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum621 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum621 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum621 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum621 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum621 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77038, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum622 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum622 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum622 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum622 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum622 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77039, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum623 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum623 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum623 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum623 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum623 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77040, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146511) =
      [(77038, 2), (77039, 2), (77040, 2)])

/-- Fully split scalar CSR row 146512, above 980459. -/
theorem row_146512 : ordinaryPi (FullData.A.row (146512 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 980459) := ⟨Elkies28.K28Z029.datum625.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146512 : Fin 149155) 980459
    Elkies28.K28Z029.datum625.translatedRoot Elkies28.K28Z029.datum626.translatedRoot Elkies28.K28Z029.datum627.translatedRoot
    Elkies28.K28Z029.datum625.exponent Elkies28.K28Z029.datum626.exponent Elkies28.K28Z029.datum627.exponent
    Elkies28.K28Z029.datum625.root Elkies28.K28Z029.datum626.root Elkies28.K28Z029.datum627.root
    77042 77043 77044
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum625 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum625 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum625 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum625 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum625 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77042, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum626 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum626 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum626 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum626 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum626 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77043, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum627 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum627 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum627 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum627 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum627 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77044, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146512) =
      [(77042, 2), (77043, 2), (77044, 2)])

/-- Fully split scalar CSR row 146513, above 980503. -/
theorem row_146513 : ordinaryPi (FullData.A.row (146513 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 980503) := ⟨Elkies28.K28Z029.datum630.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146513 : Fin 149155) 980503
    Elkies28.K28Z029.datum630.translatedRoot Elkies28.K28Z029.datum631.translatedRoot Elkies28.K28Z029.datum632.translatedRoot
    Elkies28.K28Z029.datum630.exponent Elkies28.K28Z029.datum631.exponent Elkies28.K28Z029.datum632.exponent
    Elkies28.K28Z029.datum630.root Elkies28.K28Z029.datum631.root Elkies28.K28Z029.datum632.root
    77047 77048 77049
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum630 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum630 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum630 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum630 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum630 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77047, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum631 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum631 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum631 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum631 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum631 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77048, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum632 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum632 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum632 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum632 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum632 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77049, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146513) =
      [(77047, 2), (77048, 2), (77049, 2)])

/-- Fully split scalar CSR row 146514, above 980549. -/
theorem row_146514 : ordinaryPi (FullData.A.row (146514 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 980549) := ⟨Elkies28.K28Z029.datum633.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146514 : Fin 149155) 980549
    Elkies28.K28Z029.datum633.translatedRoot Elkies28.K28Z029.datum634.translatedRoot Elkies28.K28Z029.datum635.translatedRoot
    Elkies28.K28Z029.datum633.exponent Elkies28.K28Z029.datum634.exponent Elkies28.K28Z029.datum635.exponent
    Elkies28.K28Z029.datum633.root Elkies28.K28Z029.datum634.root Elkies28.K28Z029.datum635.root
    77050 77051 77052
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum633 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum633 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum633 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum633 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum633 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77050, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum634 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum634 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum634 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum634 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum634 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77051, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum635 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum635 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum635 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum635 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum635 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77052, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146514) =
      [(77050, 2), (77051, 2), (77052, 2)])

/-- Fully split scalar CSR row 146515, above 980599. -/
theorem row_146515 : ordinaryPi (FullData.A.row (146515 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 980599) := ⟨Elkies28.K28Z029.datum641.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146515 : Fin 149155) 980599
    Elkies28.K28Z029.datum641.translatedRoot Elkies28.K28Z029.datum642.translatedRoot Elkies28.K28Z029.datum643.translatedRoot
    Elkies28.K28Z029.datum641.exponent Elkies28.K28Z029.datum642.exponent Elkies28.K28Z029.datum643.exponent
    Elkies28.K28Z029.datum641.root Elkies28.K28Z029.datum642.root Elkies28.K28Z029.datum643.root
    77058 77059 77060
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum641 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum641 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum641 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum641 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum641 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77058, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum642 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum642 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum642 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum642 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum642 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77059, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum643 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum643 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum643 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum643 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum643 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77060, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146515) =
      [(77058, 2), (77059, 2), (77060, 2)])

/-- Fully split scalar CSR row 146516, above 980641. -/
theorem row_146516 : ordinaryPi (FullData.A.row (146516 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 980641) := ⟨Elkies28.K28Z029.datum644.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146516 : Fin 149155) 980641
    Elkies28.K28Z029.datum644.translatedRoot Elkies28.K28Z029.datum645.translatedRoot Elkies28.K28Z029.datum646.translatedRoot
    Elkies28.K28Z029.datum644.exponent Elkies28.K28Z029.datum645.exponent Elkies28.K28Z029.datum646.exponent
    Elkies28.K28Z029.datum644.root Elkies28.K28Z029.datum645.root Elkies28.K28Z029.datum646.root
    77061 77062 77063
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum644 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum644 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum644 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum644 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum644 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77061, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum645 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum645 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum645 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum645 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum645 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77062, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum646 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum646 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum646 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum646 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum646 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77063, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146516) =
      [(77061, 2), (77062, 2), (77063, 2)])

/-- Fully split scalar CSR row 146517, above 980687. -/
theorem row_146517 : ordinaryPi (FullData.A.row (146517 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 980687) := ⟨Elkies28.K28Z029.datum647.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146517 : Fin 149155) 980687
    Elkies28.K28Z029.datum647.translatedRoot Elkies28.K28Z029.datum648.translatedRoot Elkies28.K28Z029.datum649.translatedRoot
    Elkies28.K28Z029.datum647.exponent Elkies28.K28Z029.datum648.exponent Elkies28.K28Z029.datum649.exponent
    Elkies28.K28Z029.datum647.root Elkies28.K28Z029.datum648.root Elkies28.K28Z029.datum649.root
    77064 77065 77066
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum647 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum647 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum647 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum647 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum647 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77064, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum648 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum648 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum648 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum648 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum648 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77065, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum649 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum649 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum649 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum649 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum649 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77066, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146517) =
      [(77064, 2), (77065, 2), (77066, 2)])

/-- Fully split scalar CSR row 146518, above 980689. -/
theorem row_146518 : ordinaryPi (FullData.A.row (146518 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 980689) := ⟨Elkies28.K28Z029.datum650.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146518 : Fin 149155) 980689
    Elkies28.K28Z029.datum650.translatedRoot Elkies28.K28Z029.datum651.translatedRoot Elkies28.K28Z029.datum652.translatedRoot
    Elkies28.K28Z029.datum650.exponent Elkies28.K28Z029.datum651.exponent Elkies28.K28Z029.datum652.exponent
    Elkies28.K28Z029.datum650.root Elkies28.K28Z029.datum651.root Elkies28.K28Z029.datum652.root
    77067 77068 77069
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum650 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum650 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum650 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum650 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum650 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77067, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum651 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum651 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum651 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum651 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum651 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77068, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum652 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum652 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum652 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum652 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum652 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77069, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146518) =
      [(77067, 2), (77068, 2), (77069, 2)])

/-- Fully split scalar CSR row 146519, above 980731. -/
theorem row_146519 : ordinaryPi (FullData.A.row (146519 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 980731) := ⟨Elkies28.K28Z029.datum656.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146519 : Fin 149155) 980731
    Elkies28.K28Z029.datum656.translatedRoot Elkies28.K28Z029.datum657.translatedRoot Elkies28.K28Z029.datum658.translatedRoot
    Elkies28.K28Z029.datum656.exponent Elkies28.K28Z029.datum657.exponent Elkies28.K28Z029.datum658.exponent
    Elkies28.K28Z029.datum656.root Elkies28.K28Z029.datum657.root Elkies28.K28Z029.datum658.root
    77073 77074 77075
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum656 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum656 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum656 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum656 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum656 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77073, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum657 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum657 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum657 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum657 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum657 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77074, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum658 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum658 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum658 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum658 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum658 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77075, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146519) =
      [(77073, 2), (77074, 2), (77075, 2)])

/-- Fully split scalar CSR row 146520, above 980803. -/
theorem row_146520 : ordinaryPi (FullData.A.row (146520 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 980803) := ⟨Elkies28.K28Z029.datum659.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146520 : Fin 149155) 980803
    Elkies28.K28Z029.datum659.translatedRoot Elkies28.K28Z029.datum660.translatedRoot Elkies28.K28Z029.datum661.translatedRoot
    Elkies28.K28Z029.datum659.exponent Elkies28.K28Z029.datum660.exponent Elkies28.K28Z029.datum661.exponent
    Elkies28.K28Z029.datum659.root Elkies28.K28Z029.datum660.root Elkies28.K28Z029.datum661.root
    77076 77077 77078
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum659 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum659 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum659 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum659 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum659 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77076, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum660 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum660 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum660 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum660 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum660 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77077, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum661 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum661 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum661 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum661 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum661 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77078, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146520) =
      [(77076, 2), (77077, 2), (77078, 2)])

/-- Fully split scalar CSR row 146521, above 980887. -/
theorem row_146521 : ordinaryPi (FullData.A.row (146521 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 980887) := ⟨Elkies28.K28Z029.datum665.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146521 : Fin 149155) 980887
    Elkies28.K28Z029.datum665.translatedRoot Elkies28.K28Z029.datum666.translatedRoot Elkies28.K28Z029.datum667.translatedRoot
    Elkies28.K28Z029.datum665.exponent Elkies28.K28Z029.datum666.exponent Elkies28.K28Z029.datum667.exponent
    Elkies28.K28Z029.datum665.root Elkies28.K28Z029.datum666.root Elkies28.K28Z029.datum667.root
    77082 77083 77084
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum665 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum665 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum665 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum665 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum665 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77082, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum666 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum666 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum666 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum666 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum666 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77083, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum667 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum667 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum667 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum667 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum667 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77084, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146521) =
      [(77082, 2), (77083, 2), (77084, 2)])

/-- Fully split scalar CSR row 146522, above 980999. -/
theorem row_146522 : ordinaryPi (FullData.A.row (146522 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 980999) := ⟨Elkies28.K28Z029.datum673.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146522 : Fin 149155) 980999
    Elkies28.K28Z029.datum673.translatedRoot Elkies28.K28Z029.datum674.translatedRoot Elkies28.K28Z029.datum675.translatedRoot
    Elkies28.K28Z029.datum673.exponent Elkies28.K28Z029.datum674.exponent Elkies28.K28Z029.datum675.exponent
    Elkies28.K28Z029.datum673.root Elkies28.K28Z029.datum674.root Elkies28.K28Z029.datum675.root
    77090 77091 77092
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum673 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum673 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum673 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum673 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum673 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77090, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum674 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum674 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum674 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum674 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum674 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77091, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum675 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum675 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum675 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum675 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum675 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77092, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146522) =
      [(77090, 2), (77091, 2), (77092, 2)])

/-- Fully split scalar CSR row 146523, above 981011. -/
theorem row_146523 : ordinaryPi (FullData.A.row (146523 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 981011) := ⟨Elkies28.K28Z029.datum676.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146523 : Fin 149155) 981011
    Elkies28.K28Z029.datum676.translatedRoot Elkies28.K28Z029.datum677.translatedRoot Elkies28.K28Z029.datum678.translatedRoot
    Elkies28.K28Z029.datum676.exponent Elkies28.K28Z029.datum677.exponent Elkies28.K28Z029.datum678.exponent
    Elkies28.K28Z029.datum676.root Elkies28.K28Z029.datum677.root Elkies28.K28Z029.datum678.root
    77093 77094 77095
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum676 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum676 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum676 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum676 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum676 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77093, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum677 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum677 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum677 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum677 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum677 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77094, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum678 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum678 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum678 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum678 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum678 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77095, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146523) =
      [(77093, 2), (77094, 2), (77095, 2)])

/-- Fully split scalar CSR row 146524, above 981017. -/
theorem row_146524 : ordinaryPi (FullData.A.row (146524 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 981017) := ⟨Elkies28.K28Z029.datum679.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146524 : Fin 149155) 981017
    Elkies28.K28Z029.datum679.translatedRoot Elkies28.K28Z029.datum680.translatedRoot Elkies28.K28Z029.datum681.translatedRoot
    Elkies28.K28Z029.datum679.exponent Elkies28.K28Z029.datum680.exponent Elkies28.K28Z029.datum681.exponent
    Elkies28.K28Z029.datum679.root Elkies28.K28Z029.datum680.root Elkies28.K28Z029.datum681.root
    77096 77097 77098
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum679 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum679 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum679 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum679 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum679 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77096, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum680 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum680 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum680 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum680 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum680 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77097, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum681 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum681 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum681 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum681 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum681 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77098, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146524) =
      [(77096, 2), (77097, 2), (77098, 2)])

/-- Fully split scalar CSR row 146525, above 981023. -/
theorem row_146525 : ordinaryPi (FullData.A.row (146525 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 981023) := ⟨Elkies28.K28Z029.datum682.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146525 : Fin 149155) 981023
    Elkies28.K28Z029.datum682.translatedRoot Elkies28.K28Z029.datum683.translatedRoot Elkies28.K28Z029.datum684.translatedRoot
    Elkies28.K28Z029.datum682.exponent Elkies28.K28Z029.datum683.exponent Elkies28.K28Z029.datum684.exponent
    Elkies28.K28Z029.datum682.root Elkies28.K28Z029.datum683.root Elkies28.K28Z029.datum684.root
    77099 77100 77101
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum682 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum682 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum682 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum682 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum682 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77099, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum683 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum683 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum683 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum683 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum683 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77100, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum684 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum684 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum684 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum684 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum684 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77101, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146525) =
      [(77099, 2), (77100, 2), (77101, 2)])

/-- Fully split scalar CSR row 146526, above 981037. -/
theorem row_146526 : ordinaryPi (FullData.A.row (146526 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 981037) := ⟨Elkies28.K28Z029.datum685.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146526 : Fin 149155) 981037
    Elkies28.K28Z029.datum685.translatedRoot Elkies28.K28Z029.datum686.translatedRoot Elkies28.K28Z029.datum687.translatedRoot
    Elkies28.K28Z029.datum685.exponent Elkies28.K28Z029.datum686.exponent Elkies28.K28Z029.datum687.exponent
    Elkies28.K28Z029.datum685.root Elkies28.K28Z029.datum686.root Elkies28.K28Z029.datum687.root
    77102 77103 77104
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum685 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum685 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum685 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum685 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum685 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77102, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum686 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum686 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum686 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum686 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum686 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77103, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum687 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum687 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum687 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum687 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum687 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77104, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146526) =
      [(77102, 2), (77103, 2), (77104, 2)])

/-- Fully split scalar CSR row 146527, above 981187. -/
theorem row_146527 : ordinaryPi (FullData.A.row (146527 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 981187) := ⟨Elkies28.K28Z029.datum693.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146527 : Fin 149155) 981187
    Elkies28.K28Z029.datum693.translatedRoot Elkies28.K28Z029.datum694.translatedRoot Elkies28.K28Z029.datum695.translatedRoot
    Elkies28.K28Z029.datum693.exponent Elkies28.K28Z029.datum694.exponent Elkies28.K28Z029.datum695.exponent
    Elkies28.K28Z029.datum693.root Elkies28.K28Z029.datum694.root Elkies28.K28Z029.datum695.root
    77110 77111 77112
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum693 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum693 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum693 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum693 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum693 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77110, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum694 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum694 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum694 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum694 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum694 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77111, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum695 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum695 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum695 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum695 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum695 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77112, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146527) =
      [(77110, 2), (77111, 2), (77112, 2)])

/-- Fully split scalar CSR row 146528, above 981199. -/
theorem row_146528 : ordinaryPi (FullData.A.row (146528 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 981199) := ⟨Elkies28.K28Z029.datum696.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146528 : Fin 149155) 981199
    Elkies28.K28Z029.datum696.translatedRoot Elkies28.K28Z029.datum697.translatedRoot Elkies28.K28Z029.datum698.translatedRoot
    Elkies28.K28Z029.datum696.exponent Elkies28.K28Z029.datum697.exponent Elkies28.K28Z029.datum698.exponent
    Elkies28.K28Z029.datum696.root Elkies28.K28Z029.datum697.root Elkies28.K28Z029.datum698.root
    77113 77114 77115
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum696 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum696 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum696 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum696 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum696 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77113, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum697 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum697 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum697 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum697 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum697 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77114, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum698 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum698 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum698 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum698 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum698 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77115, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146528) =
      [(77113, 2), (77114, 2), (77115, 2)])

/-- Fully split scalar CSR row 146529, above 981209. -/
theorem row_146529 : ordinaryPi (FullData.A.row (146529 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 981209) := ⟨Elkies28.K28Z029.datum699.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146529 : Fin 149155) 981209
    Elkies28.K28Z029.datum699.translatedRoot Elkies28.K28Z029.datum700.translatedRoot Elkies28.K28Z029.datum701.translatedRoot
    Elkies28.K28Z029.datum699.exponent Elkies28.K28Z029.datum700.exponent Elkies28.K28Z029.datum701.exponent
    Elkies28.K28Z029.datum699.root Elkies28.K28Z029.datum700.root Elkies28.K28Z029.datum701.root
    77116 77117 77118
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum699 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum699 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum699 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum699 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum699 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77116, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum700 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum700 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum700 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum700 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum700 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77117, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum701 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum701 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum701 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum701 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum701 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77118, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146529) =
      [(77116, 2), (77117, 2), (77118, 2)])

/-- Fully split scalar CSR row 146530, above 981283. -/
theorem row_146530 : ordinaryPi (FullData.A.row (146530 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 981283) := ⟨Elkies28.K28Z029.datum704.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146530 : Fin 149155) 981283
    Elkies28.K28Z029.datum704.translatedRoot Elkies28.K28Z029.datum705.translatedRoot Elkies28.K28Z029.datum706.translatedRoot
    Elkies28.K28Z029.datum704.exponent Elkies28.K28Z029.datum705.exponent Elkies28.K28Z029.datum706.exponent
    Elkies28.K28Z029.datum704.root Elkies28.K28Z029.datum705.root Elkies28.K28Z029.datum706.root
    77121 77122 77123
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum704 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum704 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum704 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum704 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum704 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77121, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum705 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum705 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum705 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum705 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum705 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77122, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum706 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum706 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum706 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum706 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum706 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77123, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146530) =
      [(77121, 2), (77122, 2), (77123, 2)])

/-- Fully split scalar CSR row 146531, above 981287. -/
theorem row_146531 : ordinaryPi (FullData.A.row (146531 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 981287) := ⟨Elkies28.K28Z029.datum707.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146531 : Fin 149155) 981287
    Elkies28.K28Z029.datum707.translatedRoot Elkies28.K28Z029.datum708.translatedRoot Elkies28.K28Z029.datum709.translatedRoot
    Elkies28.K28Z029.datum707.exponent Elkies28.K28Z029.datum708.exponent Elkies28.K28Z029.datum709.exponent
    Elkies28.K28Z029.datum707.root Elkies28.K28Z029.datum708.root Elkies28.K28Z029.datum709.root
    77124 77125 77126
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum707 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum707 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum707 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum707 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum707 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77124, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum708 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum708 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum708 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum708 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum708 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77125, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum709 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum709 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum709 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum709 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum709 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77126, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146531) =
      [(77124, 2), (77125, 2), (77126, 2)])

/-- Fully split scalar CSR row 146532, above 981289. -/
theorem row_146532 : ordinaryPi (FullData.A.row (146532 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 981289) := ⟨Elkies28.K28Z029.datum710.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146532 : Fin 149155) 981289
    Elkies28.K28Z029.datum710.translatedRoot Elkies28.K28Z029.datum711.translatedRoot Elkies28.K28Z029.datum712.translatedRoot
    Elkies28.K28Z029.datum710.exponent Elkies28.K28Z029.datum711.exponent Elkies28.K28Z029.datum712.exponent
    Elkies28.K28Z029.datum710.root Elkies28.K28Z029.datum711.root Elkies28.K28Z029.datum712.root
    77127 77128 77129
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum710 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum710 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum710 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum710 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum710 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77127, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum711 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum711 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum711 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum711 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum711 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77128, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum712 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum712 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum712 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum712 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum712 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77129, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146532) =
      [(77127, 2), (77128, 2), (77129, 2)])

/-- Fully split scalar CSR row 146533, above 981311. -/
theorem row_146533 : ordinaryPi (FullData.A.row (146533 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 981311) := ⟨Elkies28.K28Z029.datum714.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146533 : Fin 149155) 981311
    Elkies28.K28Z029.datum714.translatedRoot Elkies28.K28Z029.datum715.translatedRoot Elkies28.K28Z029.datum716.translatedRoot
    Elkies28.K28Z029.datum714.exponent Elkies28.K28Z029.datum715.exponent Elkies28.K28Z029.datum716.exponent
    Elkies28.K28Z029.datum714.root Elkies28.K28Z029.datum715.root Elkies28.K28Z029.datum716.root
    77131 77132 77133
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum714 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum714 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum714 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum714 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum714 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77131, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum715 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum715 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum715 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum715 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum715 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77132, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum716 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum716 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum716 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum716 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum716 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77133, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146533) =
      [(77131, 2), (77132, 2), (77133, 2)])

/-- Fully split scalar CSR row 146534, above 981373. -/
theorem row_146534 : ordinaryPi (FullData.A.row (146534 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 981373) := ⟨Elkies28.K28Z029.datum718.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146534 : Fin 149155) 981373
    Elkies28.K28Z029.datum718.translatedRoot Elkies28.K28Z029.datum719.translatedRoot Elkies28.K28Z029.datum720.translatedRoot
    Elkies28.K28Z029.datum718.exponent Elkies28.K28Z029.datum719.exponent Elkies28.K28Z029.datum720.exponent
    Elkies28.K28Z029.datum718.root Elkies28.K28Z029.datum719.root Elkies28.K28Z029.datum720.root
    77135 77136 77137
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum718 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum718 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum718 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum718 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum718 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77135, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum719 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum719 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum719 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum719 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum719 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77136, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum720 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum720 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum720 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum720 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum720 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77137, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146534) =
      [(77135, 2), (77136, 2), (77137, 2)])

/-- Fully split scalar CSR row 146535, above 981377. -/
theorem row_146535 : ordinaryPi (FullData.A.row (146535 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 981377) := ⟨Elkies28.K28Z029.datum721.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146535 : Fin 149155) 981377
    Elkies28.K28Z029.datum721.translatedRoot Elkies28.K28Z029.datum722.translatedRoot Elkies28.K28Z029.datum723.translatedRoot
    Elkies28.K28Z029.datum721.exponent Elkies28.K28Z029.datum722.exponent Elkies28.K28Z029.datum723.exponent
    Elkies28.K28Z029.datum721.root Elkies28.K28Z029.datum722.root Elkies28.K28Z029.datum723.root
    77138 77139 77140
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum721 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum721 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum721 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum721 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum721 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77138, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum722 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum722 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum722 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum722 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum722 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77139, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum723 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum723 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum723 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum723 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum723 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77140, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146535) =
      [(77138, 2), (77139, 2), (77140, 2)])

/-- Fully split scalar CSR row 146536, above 981391. -/
theorem row_146536 : ordinaryPi (FullData.A.row (146536 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 981391) := ⟨Elkies28.K28Z029.datum724.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146536 : Fin 149155) 981391
    Elkies28.K28Z029.datum724.translatedRoot Elkies28.K28Z029.datum725.translatedRoot Elkies28.K28Z029.datum726.translatedRoot
    Elkies28.K28Z029.datum724.exponent Elkies28.K28Z029.datum725.exponent Elkies28.K28Z029.datum726.exponent
    Elkies28.K28Z029.datum724.root Elkies28.K28Z029.datum725.root Elkies28.K28Z029.datum726.root
    77141 77142 77143
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum724 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum724 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum724 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum724 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum724 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77141, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum725 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum725 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum725 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum725 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum725 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77142, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum726 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum726 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum726 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum726 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum726 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77143, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146536) =
      [(77141, 2), (77142, 2), (77143, 2)])

/-- Fully split scalar CSR row 146537, above 981397. -/
theorem row_146537 : ordinaryPi (FullData.A.row (146537 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 981397) := ⟨Elkies28.K28Z029.datum727.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146537 : Fin 149155) 981397
    Elkies28.K28Z029.datum727.translatedRoot Elkies28.K28Z029.datum728.translatedRoot Elkies28.K28Z029.datum729.translatedRoot
    Elkies28.K28Z029.datum727.exponent Elkies28.K28Z029.datum728.exponent Elkies28.K28Z029.datum729.exponent
    Elkies28.K28Z029.datum727.root Elkies28.K28Z029.datum728.root Elkies28.K28Z029.datum729.root
    77144 77145 77146
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum727 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum727 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum727 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum727 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum727 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77144, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum728 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum728 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum728 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum728 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum728 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77145, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum729 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum729 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum729 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum729 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum729 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77146, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146537) =
      [(77144, 2), (77145, 2), (77146, 2)])

/-- Fully split scalar CSR row 146538, above 981437. -/
theorem row_146538 : ordinaryPi (FullData.A.row (146538 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 981437) := ⟨Elkies28.K28Z029.datum731.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146538 : Fin 149155) 981437
    Elkies28.K28Z029.datum731.translatedRoot Elkies28.K28Z029.datum732.translatedRoot Elkies28.K28Z029.datum733.translatedRoot
    Elkies28.K28Z029.datum731.exponent Elkies28.K28Z029.datum732.exponent Elkies28.K28Z029.datum733.exponent
    Elkies28.K28Z029.datum731.root Elkies28.K28Z029.datum732.root Elkies28.K28Z029.datum733.root
    77148 77149 77150
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum731 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum731 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum731 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum731 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum731 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77148, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum732 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum732 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum732 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum732 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum732 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77149, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum733 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum733 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum733 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum733 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum733 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77150, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146538) =
      [(77148, 2), (77149, 2), (77150, 2)])

/-- Fully split scalar CSR row 146539, above 981577. -/
theorem row_146539 : ordinaryPi (FullData.A.row (146539 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 981577) := ⟨Elkies28.K28Z029.datum741.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146539 : Fin 149155) 981577
    Elkies28.K28Z029.datum741.translatedRoot Elkies28.K28Z029.datum742.translatedRoot Elkies28.K28Z029.datum743.translatedRoot
    Elkies28.K28Z029.datum741.exponent Elkies28.K28Z029.datum742.exponent Elkies28.K28Z029.datum743.exponent
    Elkies28.K28Z029.datum741.root Elkies28.K28Z029.datum742.root Elkies28.K28Z029.datum743.root
    77158 77159 77160
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum741 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum741 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum741 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum741 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum741 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77158, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum742 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum742 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum742 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum742 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum742 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77159, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum743 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum743 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum743 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum743 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum743 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77160, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146539) =
      [(77158, 2), (77159, 2), (77160, 2)])

/-- Fully split scalar CSR row 146540, above 981587. -/
theorem row_146540 : ordinaryPi (FullData.A.row (146540 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 981587) := ⟨Elkies28.K28Z029.datum744.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146540 : Fin 149155) 981587
    Elkies28.K28Z029.datum744.translatedRoot Elkies28.K28Z029.datum745.translatedRoot Elkies28.K28Z029.datum746.translatedRoot
    Elkies28.K28Z029.datum744.exponent Elkies28.K28Z029.datum745.exponent Elkies28.K28Z029.datum746.exponent
    Elkies28.K28Z029.datum744.root Elkies28.K28Z029.datum745.root Elkies28.K28Z029.datum746.root
    77161 77162 77163
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum744 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum744 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum744 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum744 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum744 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77161, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum745 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum745 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum745 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum745 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum745 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77162, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum746 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum746 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum746 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum746 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum746 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77163, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146540) =
      [(77161, 2), (77162, 2), (77163, 2)])

/-- Fully split scalar CSR row 146541, above 981703. -/
theorem row_146541 : ordinaryPi (FullData.A.row (146541 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 981703) := ⟨Elkies28.K28Z029.datum751.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146541 : Fin 149155) 981703
    Elkies28.K28Z029.datum751.translatedRoot Elkies28.K28Z029.datum752.translatedRoot Elkies28.K28Z029.datum753.translatedRoot
    Elkies28.K28Z029.datum751.exponent Elkies28.K28Z029.datum752.exponent Elkies28.K28Z029.datum753.exponent
    Elkies28.K28Z029.datum751.root Elkies28.K28Z029.datum752.root Elkies28.K28Z029.datum753.root
    77168 77169 77170
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum751 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum751 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum751 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum751 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum751 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77168, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum752 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum752 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum752 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum752 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum752 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77169, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum753 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum753 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum753 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum753 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum753 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77170, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146541) =
      [(77168, 2), (77169, 2), (77170, 2)])

/-- Fully split scalar CSR row 146542, above 981713. -/
theorem row_146542 : ordinaryPi (FullData.A.row (146542 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 981713) := ⟨Elkies28.K28Z029.datum754.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146542 : Fin 149155) 981713
    Elkies28.K28Z029.datum754.translatedRoot Elkies28.K28Z029.datum755.translatedRoot Elkies28.K28Z029.datum756.translatedRoot
    Elkies28.K28Z029.datum754.exponent Elkies28.K28Z029.datum755.exponent Elkies28.K28Z029.datum756.exponent
    Elkies28.K28Z029.datum754.root Elkies28.K28Z029.datum755.root Elkies28.K28Z029.datum756.root
    77171 77172 77173
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum754 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum754 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum754 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum754 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum754 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77171, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum755 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum755 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum755 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum755 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum755 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77172, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum756 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum756 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum756 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum756 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum756 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77173, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146542) =
      [(77171, 2), (77172, 2), (77173, 2)])

/-- Fully split scalar CSR row 146543, above 981797. -/
theorem row_146543 : ordinaryPi (FullData.A.row (146543 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 981797) := ⟨Elkies28.K28Z029.datum758.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146543 : Fin 149155) 981797
    Elkies28.K28Z029.datum758.translatedRoot Elkies28.K28Z029.datum759.translatedRoot Elkies28.K28Z029.datum760.translatedRoot
    Elkies28.K28Z029.datum758.exponent Elkies28.K28Z029.datum759.exponent Elkies28.K28Z029.datum760.exponent
    Elkies28.K28Z029.datum758.root Elkies28.K28Z029.datum759.root Elkies28.K28Z029.datum760.root
    77175 77176 77177
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum758 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum758 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum758 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum758 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum758 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77175, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum759 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum759 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum759 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum759 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum759 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77176, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum760 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum760 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum760 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum760 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum760 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77177, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146543) =
      [(77175, 2), (77176, 2), (77177, 2)])

/-- Fully split scalar CSR row 146544, above 981811. -/
theorem row_146544 : ordinaryPi (FullData.A.row (146544 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 981811) := ⟨Elkies28.K28Z029.datum761.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146544 : Fin 149155) 981811
    Elkies28.K28Z029.datum761.translatedRoot Elkies28.K28Z029.datum762.translatedRoot Elkies28.K28Z029.datum763.translatedRoot
    Elkies28.K28Z029.datum761.exponent Elkies28.K28Z029.datum762.exponent Elkies28.K28Z029.datum763.exponent
    Elkies28.K28Z029.datum761.root Elkies28.K28Z029.datum762.root Elkies28.K28Z029.datum763.root
    77178 77179 77180
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum761 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum761 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum761 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum761 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum761 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77178, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum762 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum762 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum762 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum762 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum762 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77179, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum763 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum763 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum763 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum763 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum763 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77180, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146544) =
      [(77178, 2), (77179, 2), (77180, 2)])

/-- Fully split scalar CSR row 146545, above 981913. -/
theorem row_146545 : ordinaryPi (FullData.A.row (146545 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 981913) := ⟨Elkies28.K28Z029.datum766.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146545 : Fin 149155) 981913
    Elkies28.K28Z029.datum766.translatedRoot Elkies28.K28Z029.datum767.translatedRoot Elkies28.K28Z029.datum768.translatedRoot
    Elkies28.K28Z029.datum766.exponent Elkies28.K28Z029.datum767.exponent Elkies28.K28Z029.datum768.exponent
    Elkies28.K28Z029.datum766.root Elkies28.K28Z029.datum767.root Elkies28.K28Z029.datum768.root
    77183 77184 77185
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum766 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum766 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum766 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum766 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum766 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77183, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum767 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum767 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum767 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum767 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum767 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77184, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum768 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum768 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum768 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum768 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum768 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77185, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146545) =
      [(77183, 2), (77184, 2), (77185, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
